"""Does local homology transport determine the loop image of a branch?

    python3 homology_vs_loops.py          the A_7 example (seconds)
    python3 homology_vs_loops.py small    all pairs H' < H found on 3 to 6 points
    python3 homology_vs_loops.py loops    the S_5 example as a complex: the loop condition fails
    python3 homology_vs_loops.py homology 1 4
                                          the same: homology transport holds (job 1 of 4)

Setting of notes/incidence_category.md, Section 13: H' < H are transitive permutation
groups on the points of L, h in H with H = <H', h>, and e = hH' - H' in Z[H/H'].
Attaching one loop (mapped to h) and one 2-cell to a complex X' with loop image H'
gives a complex X with loop image H and the same homology, also with coefficients
in Z[L], if some u in Z[H] satisfies u.e = 0 and acts on Z[L] as the identity.
Such a u exists iff (identity, 0) lies in the lattice spanned by the vectors
(matrix of g on Z[L], g.e), g in H.  This lattice membership is decided exactly.
"""
import os
import random
import sys


def mul(a, b):
    return tuple(a[i] for i in b)


def generate(gens, limit=10 ** 6):
    one = tuple(range(len(gens[0])))
    G, todo = {one}, [one]
    while todo:
        x = todo.pop()
        for g in gens:
            y = mul(g, x)
            if y not in G:
                G.add(y)
                todo.append(y)
    return G


class Lattice:
    """Integer row echelon basis, updated one vector at a time."""

    def __init__(self):
        self.rows = {}

    def add(self, v):
        v = list(v)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in self.rows:
                self.rows[j] = v if v[j] > 0 else [-x for x in v]
                self.tidy(j)
                return True
            r = self.rows[j]
            changed = False
            while v[j]:
                q = r[j] // v[j]
                r, v = v, [a - q * b for a, b in zip(r, v)]
                changed = True
            self.rows[j] = r if r[j] > 0 else [-x for x in r]
            if changed:
                self.tidy(j)
        return False

    def tidy(self, j):
        for k, r in list(self.rows.items()):       # keep entries small
            if k == j:
                continue
            q = r[j] // self.rows[j][j]
            if q and k < j:
                self.rows[k] = [a - q * b for a, b in zip(r, self.rows[j])]

    def contains(self, v):
        v = list(v)
        for j in range(len(v)):
            if v[j]:
                if j not in self.rows or v[j] % self.rows[j][j]:
                    return False
                q = v[j] // self.rows[j][j]
                v = [a - q * b for a, b in zip(v, self.rows[j])]
        return True


def test(H, H1, h):
    n = len(h)
    coset, reps = {}, []
    for g in sorted(H):
        if g not in coset:
            for k in H1:
                coset[mul(g, k)] = len(reps)
            reps.append(g)
    one = tuple(range(n))
    target = [int(i == j) for i in range(n) for j in range(n)] + [0] * len(reps)
    L = Lattice()
    elements = sorted(H)
    random.Random(0).shuffle(elements)
    for g in elements:                              # all of H: the answer is exact
        v = [0] * (n * n + len(reps))
        for i in range(n):
            v[g[i] * n + i] = 1
        v[n * n + coset[mul(g, h)]] += 1
        v[n * n + coset[g]] -= 1
        L.add(v)
    return L.contains(target)


def transitive(G, n):
    return len({g[0] for g in G}) == n


def a7():
    # PSL(2,7) = PSL(3,2) on the 7 points of the Fano plane, inside A_7
    a = tuple((i + 1) % 7 for i in range(7))
    m = tuple((2 * i) % 7 for i in range(7))
    lines = {frozenset(((i + 1) % 7, (i + 2) % 7, (i + 4) % 7)) for i in range(7)}
    from itertools import permutations
    H1 = {p for p in permutations(range(7)) if {frozenset(p[i] for i in l) for l in lines} == lines}
    assert a in H1 and m in H1 and len(H1) == 168
    h = (1, 2, 0, 3, 4, 5, 6)
    H = generate(list(H1)[:6] + [a, m, h])
    print('|H| =', len(H), ' |H\'| =', len(H1), ' transitive:', transitive(H1, 7),
          ' h in H\':', h in H1)
    print('X with the homology of X\' and larger loop image exists:', test(H, H1, h))


def small():
    rng = random.Random(1)
    for n in (3, 4, 5, 6):
        seen = {}
        for _ in range(4000):
            perms = [tuple(rng.sample(range(n), n)) for _ in range(rng.randint(1, 2))]
            H1 = generate(perms)
            if not transitive(H1, n):
                continue
            h = tuple(rng.sample(range(n), n))
            if h in H1:
                continue
            H = generate(perms + [h])
            key = (len(H), len(H1))
            if key in seen and seen[key][1] > 2:
                continue
            old, count = seen.get(key, (False, 0))
            seen[key] = (old or test(H, H1, h), count + 1)
        print(n, 'points: (|H|, |H\'|) -> example exists:',
              {k: v[0] for k, v in sorted(seen.items())}, flush=True)


def s5_complex(part):
    """K = v * (L u w * L'), L the mapping cylinder of the 5-sheeted cover X~ -> X.

    X is the presentation complex of <a, m, t | t m t^-1 a t>, X' the loops a, m;
    a and m generate the group F_20 of order 20, and a, m, t generate S_5.
    Strata: S = {v, w, vw}, T = simplices whose other vertices lie in X, R = the rest."""
    from itertools import combinations
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, here)
    from plain_category_test import recursive
    from stratify import Complex, Stratification, transport_ok

    def inv(g):
        return tuple(sorted(range(len(g)), key=g.__getitem__))

    one = tuple(range(5))
    # sheets are permuted by the inverses, so that lifting a path composes on the left
    perm = {'a': (1, 2, 3, 4, 0), 'm': (0, 2, 4, 1, 3), 't': (3, 4, 0, 2, 1)}
    print('|<a,m>| =', len(generate([perm['a'], perm['m']])), ' |<a,m,t>| =', len(generate(list(perm.values()))))
    volt, tri = {}, set()

    def setv(x, y, g):
        volt[x, y], volt[y, x] = g, inv(g)
    for g in 'amt':
        setv('p', g + '1', one)
        setv(g + '1', g + '2', one)
        setv(g + '2', 'p', inv(perm[g]))
    walk = ['p']
    for c in 'tmTat':
        g = c.lower()
        walk += [g + '1', g + '2', 'p'] if c == g else [g + '2', g + '1', 'p']
    assert walk[-1] == 'p'
    walk.pop()
    n, hol = len(walk), [one]
    for i in range(n):
        hol.append(mul(volt[walk[i], walk[(i + 1) % n]], hol[-1]))
    assert hol[n] == one, 'the relator does not lift'
    for i in range(n):
        j = (i + 1) % n
        qi, qj = f'q{i:02}', f'q{j:02}'
        setv(walk[i], qi, inv(hol[i]))
        setv(walk[j], qi, inv(hol[j] if j else one))
        setv(qi, qj, one)
        setv(qi, 'z', one)
        tri |= {(walk[i], walk[j], qi), (walk[j], qi, qj), ('z', qi, qj)}

    def close(top):
        return {frozenset(c) for s in top for k in range(1, len(s) + 1) for c in combinations(tuple(s), k)}
    X = close(tri)
    X1 = close({e for g in 'am' for e in (('p', g + '1'), (g + '1', g + '2'), (g + '2', 'p'))})
    assert X1 <= X

    def cylinder(Y):
        top = set()
        for s in Y:
            xs = sorted(s)
            for sheet in range(5):
                up = [(x, sheet if x == xs[0] else volt[xs[0], x][sheet]) for x in xs]
                for i in range(len(xs)):
                    top.add(frozenset(xs[:i + 1]) | frozenset(up[i:]))
        return close(top) | Y
    L, L1 = cylinder(X), cylinder(X1)
    V, W = 'zv', 'zw'
    J = L | close({s | {W} for s in L1})
    K = Complex([s | {V} for s in J])

    def label(s):
        core = s - {V, W}
        return 'S' if not core else 'T' if all(isinstance(x, str) for x in core) else 'R'
    lab = {s: label(s) for s in K}
    Y = Stratification(K, lab)
    print('|K| =', len(K), ' stratification:', Y.is_stratification())
    if part == 'loops':
        print('loop condition (incidence transport):', recursive(K, lab))
        return
    # one-vertex steps inside strata, split into `parts` jobs
    steps = [(s, t) for t in K for x in t for s in [t - {x}] if s and lab[s] == lab[t] != 'R']
    steps.sort(key=lambda p: (len(p[0]), sorted(map(repr, p[0])), sorted(map(repr, p[1]))))
    k, parts = part
    mine = steps[k::parts]
    ok = all(transport_ok(Y, a, b, 'homology') for a, b in mine)
    print(f'homology transport, job {k + 1} of {parts}: {len(mine)} of {len(steps)} steps, ok = {ok}')


if __name__ == '__main__':
    args = sys.argv[1:]
    if args[:1] == ['small']:
        small()
    elif args[:1] == ['loops']:
        s5_complex('loops')
    elif args[:1] == ['homology']:
        s5_complex((int(args[1]) - 1, int(args[2])))
    else:
        a7()
