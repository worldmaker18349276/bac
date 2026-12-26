"""Computer checks for notes/incidence_category.md, Sections 8-12.

    python3 plain_category_test.py              all examples (about a minute)

1. `recursive(K, lab)` computes the reduced incidence category of a stratified
   complex: for every stratum the finite monodromy group Gamma_T, from the top
   down, and for every simplex rho below T the finite set H_T(rho) = Hom(rho, T),
   as components of the fibre pulled back to the Gamma_T-cover of T.
2. `realize(C)` builds the stratified complex of a finite directed category C:
   the nerve with at most one automorphism per object in a chain, subdivided.
   The test is that `recursive(realize(C))` gives back the sizes of C.
3. `coslice_test` compares Ex/ker Phi+ with the reduced category on the example
   with groups S_3 and A_3.
"""
import os
import sys
from collections import defaultdict
from itertools import combinations, permutations, product

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from chains_test import Sheets, UnionFind, cone_on, moebius_in_sphere  # noqa: E402


def mul(a, b):
    """Permutations as tuples: (a b)(i) = a[b[i]]."""
    return tuple(a[i] for i in b)


def generate(gens, n):
    one = tuple(range(n))
    group, todo = {one}, [one]
    while todo:
        x = todo.pop()
        for g in gens:
            y = mul(g, x)
            if y not in group:
                group.add(y)
                todo.append(y)
    return group


def recursive(simplices, lab):
    """Returns {'transport': bool, 'Gamma': {T: order}, 'Hom': {(S,T): set of sizes}}."""
    simplices = sorted(simplices, key=lambda s: (len(s), sorted(map(repr, s))))
    index = set(simplices)
    up = defaultdict(list)                         # all proper cofaces
    for t in simplices:
        for k in range(1, len(t)):
            for r in combinations(sorted(t, key=repr), k):
                up[frozenset(r)].append(t)
    members = defaultdict(list)
    for s in simplices:
        members[lab[s]].append(s)
    above = {T: {lab[t] for s in members[T] for t in up[s]} - {T} for T in members}
    order = sorted(members, key=lambda T: len(above[T]))   # maximal strata first
    Gamma, H, transport = {}, {}, True
    for T in order:
        # 1. the action of loops in T on E(mu) = all H_R(mu), R > T
        E = {m: sorted(((R, x) for R in above[T] for x in set(H[R][m].values())), key=repr)
             for m in members[T]}
        root = members[T][0]
        frame = {root: E[root]}                    # frame[mu] = E(mu) in the order of E(root)
        todo, edges = [root], []
        below = defaultdict(list)
        for m in members[T]:
            for m2 in up[m]:
                if lab[m2] == T:
                    below[m2].append(m)

        def pull(m, m2):                           # E(m2) -> E(m) for m < m2
            out = {}
            for R in above[T]:
                small = H[R][m]
                for key, x in H[R][m2].items():
                    out[R, x] = (R, small[key])
            return out
        pulls, bad = {}, set()
        for m2 in members[T]:
            for m in below[m2]:
                p = pull(m, m2)
                if len(set(p.values())) != len(p) or len(p) != len(E[m]):
                    transport = False
                    bad.add(m)
                pulls[m, m2] = p
        if not transport:
            return {'transport': False, 'failed at': T, 'bad': bad}
        while todo:
            m = todo.pop()
            for m2 in up[m]:
                if lab[m2] == T and m2 not in frame:
                    inv = {b: a for a, b in pulls[m, m2].items()}
                    frame[m2] = [inv[x] for x in frame[m]]
                    todo.append(m2)
            for m0 in below[m]:
                if m0 not in frame:
                    frame[m0] = [pulls[m0, m][x] for x in frame[m]]
                    todo.append(m0)
        assert len(frame) == len(members[T]), 'stratum not connected'
        pos = {m: {x: i for i, x in enumerate(frame[m])} for m in frame}
        cocycle = {}                               # step m < m2 as a permutation
        for (m, m2), p in pulls.items():
            cocycle[m, m2] = tuple(pos[m][p[x]] for x in frame[m2])
        G = generate(set(cocycle.values()), len(E[root]))
        Gamma[T] = len(G)
        # 2. H_T(rho): components of {(mu, h): mu >= rho, mu in T, h in Gamma_T}
        H[T] = {}
        for rho in simplices:
            if lab[rho] != T and T not in above[lab[rho]]:
                continue
            fibre = [m for m in [rho] + up[rho] if lab[m] == T]
            inside = set(fibre)
            uf = UnionFind([(m, h) for m in fibre for h in G])
            for m2 in fibre:
                for m in below[m2]:
                    if m in inside:
                        c = cocycle[m, m2]
                        for h in G:
                            uf.union((m2, h), (m, mul(c, h)))
            H[T][rho] = {k: uf.find(k) for k in uf.p}
    hom = defaultdict(set)
    for T in order:
        for rho in H[T]:
            if lab[rho] != T:
                hom[lab[rho], T].add(len(set(H[T][rho].values())))
            else:
                assert len(set(H[T][rho].values())) == Gamma[T]
    return {'transport': transport, 'Gamma': Gamma, 'Hom': dict(hom)}


class FiniteCategory:
    """hom[x, y] = list of morphisms, comp(g, f) = g after f, ident[x]."""

    def __init__(self, objects, hom, comp, ident):
        self.ob, self.hom, self.comp, self.ident = objects, hom, comp, ident
        for w, x, y, z in product(objects, repeat=4):
            for f in self.h(w, x):
                for g in self.h(x, y):
                    assert comp(g, f) in self.h(w, y)
                    for k in self.h(y, z):
                        assert comp(k, comp(g, f)) == comp(comp(k, g), f)

    def h(self, x, y):
        return self.hom.get((x, y), [])

    def is_faithful(self):
        """New axiom 4: only the identity of x fixes every morphism to objects above x."""
        for x in self.ob:
            for a in self.h(x, x):
                if a != self.ident[x] and all(self.comp(f, a) == f for y in self.ob
                                              if y != x for f in self.h(x, y)):
                    return False
        return True


def realize(C, m=1):
    """Order complex of the simplices of Sd of the truncated nerve, labelled by last object."""
    source = {f: x for (x, y), fs in C.hom.items() for f in fs}
    target = {f: y for (x, y), fs in C.hom.items() for f in fs}
    idents = set(C.ident.values())

    # nondegenerate simplices: (first object, tuple of nonidentity morphisms)
    simp, layer = [(x, ()) for x in C.ob], [(x, ()) for x in C.ob]

    def ok(c):
        run = 0
        for f in c[1]:
            run = run + 1 if source[f] == target[f] else 0
            if run > m:
                return False
        return True
    while layer:
        new = []
        for x, fs in layer:
            last = target[fs[-1]] if fs else x
            for y in C.ob:
                for f in C.h(last, y):
                    if f not in idents and ok((x, fs + (f,))):
                        new.append((x, fs + (f,)))
        simp += new
        layer = new

    def restrict(c, A):
        """Face of c on the vertices A, reduced to a nondegenerate simplex and the
        collapse of A onto its vertices."""
        x, fs = c
        obs = [x] + [target[f] for f in fs]
        A = sorted(A)
        steps, collapse = [], {A[0]: 0}
        for a, b in zip(A, A[1:]):
            f = fs[a]
            for i in range(a + 1, b):
                f = C.comp(fs[i], f)
            if f not in idents:
                steps.append(f)
            collapse[b] = len(steps)
        return (obs[A[0]], tuple(steps)), collapse

    # simplices of Sd: (c, flag of vertex sets of c ending with all vertices)
    def flags(n):
        full = frozenset(range(n + 1))
        out, todo = [], [(full,)]
        while todo:
            fl = todo.pop()
            out.append(fl)
            for k in range(1, len(fl[0])):
                for A in combinations(sorted(fl[0]), k):
                    todo.append((frozenset(A),) + fl)
        return out

    cells = [(c, fl) for c in simp for fl in flags(len(c[1]))]

    def face(cell, keep):
        c, fl = cell
        fl = [fl[i] for i in keep]
        c2, col = restrict(c, fl[-1])
        fl2 = []
        for A in fl:
            B = frozenset(col[a] for a in A)
            if not fl2 or fl2[-1] != B:
                fl2.append(B)
        return (c2, tuple(fl2))

    faces = {}
    ids = {cell: i for i, cell in enumerate(cells)}
    for cell in cells:
        n = len(cell[1])
        faces[ids[cell]] = {ids[face(cell, keep)] for k in range(1, n)
                            for keep in combinations(range(n), k)}
    label = {ids[c, fl]: (target[c[1][-1]] if c[1] else c[0]) for c, fl in cells}
    # order complex of the face poset
    K = {}
    chains = [((i,), None) for i in range(len(cells))]
    todo = [(i,) for i in range(len(cells))]
    while todo:
        ch = todo.pop()
        K[frozenset(ch)] = label[ch[0]]            # ch[0] is the largest cell
        for j in faces[ch[-1]]:
            todo.append(ch + (j,))
    return K


def coset_category(G, H, points):
    """s -> t -> r with Aut(t) = G (permutations), Hom(t, r) = points, Hom(s, t) = G/H,
    Hom(s, r) = points / H (right action x.g = g^-1 x)."""
    G, H = sorted(G), sorted(H)
    inv = {g: min(h for h in G if mul(g, h) == tuple(range(points))) for g in G}
    coset = {g: ('st', min(mul(g, h) for h in H)) for g in G}
    orbit = {x: ('sr', min(h[x] for h in H)) for x in range(points)}
    one = tuple(range(points))

    def comp(g, f):
        kg, kf = g[0], f[0]
        if kg == 'id':
            return f
        if kf == 'id':
            return g
        if (kg, kf) == ('tt', 'tt'):
            return ('tt', mul(g[1], f[1]))
        if (kg, kf) == ('tr', 'tt'):
            return ('tr', inv[f[1]][g[1]])
        if (kg, kf) == ('tt', 'st'):
            return coset[mul(g[1], f[1])]
        if (kg, kf) == ('tr', 'st'):
            return orbit[inv[f[1]][g[1]]]
        raise ValueError((g, f))
    hom = {('s', 's'): [('id', 's')], ('r', 'r'): [('id', 'r')],
           ('t', 't'): [('tt', g) for g in G],
           ('t', 'r'): [('tr', x) for x in range(points)],
           ('s', 't'): sorted(set(coset.values())), ('s', 'r'): sorted(set(orbit.values()))}
    return FiniteCategory(['s', 't', 'r'], hom, comp, {'s': ('id', 's'), 't': ('tt', one), 'r': ('id', 'r')})


def sizes(C):
    return ({x: len(C.h(x, x)) for x in C.ob},
            {(x, y): len(C.h(x, y)) for x in C.ob for y in C.ob if x != y and C.h(x, y)})


def main():
    K, lab = moebius_in_sphere()
    print('Moebius band in the 3-sphere:', recursive(K, lab))
    CK, clab = cone_on(K, lab)
    print('cone on it (branch transport only):', recursive(CK, clab))

    S3 = set(permutations(range(3)))
    A3 = {(0, 1, 2), (1, 2, 0), (2, 0, 1)}
    Z2 = {(0, 1), (1, 0)}
    for title, C in (('Z/2, trivial subgroup', coset_category(Z2, {(0, 1)}, 2)),
                     ('Z/2, full subgroup', coset_category(Z2, Z2, 2)),
                     ('S3, subgroup A3', coset_category(S3, A3, 3))):
        L = realize(C)
        out = recursive(L, L)
        aut, hom = sizes(C)
        good = out['transport'] and out['Gamma'] == aut and out['Hom'] == {k: {v} for k, v in hom.items()}
        print(f'{title}: Aut {aut} Hom {hom} axiom 4 {C.is_faithful()} |K| = {len(L)} recovered: {good}')
        if not good:
            print('   got', out)
    # S3 / A3: automorphisms of t fixing s -> t
    C = coset_category(S3, A3, 3)
    f = C.h('s', 't')[0]
    stab = [a for a in C.h('t', 't') if C.comp(a, f) == f]
    print('S3/A3: Hom(s,t) has', len(C.h('s', 't')), 'elements, stabilizer of one has order', len(stab),
          '; on the 3 sheets above t both S3 and A3 are transitive, so ker Phi+ identifies the two')


if __name__ == '__main__':
    main()
