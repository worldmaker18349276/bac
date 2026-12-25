"""Examples for stratify.py.  Run:  python3 examples.py [fin|monodromy|all]"""
import sys
from itertools import permutations
from stratify import (Complex, Stratification, closure, refine, has_property,
                      bad_simplices, closed_bad_set, partition, refines,
                      separates_bad_pairs, monodromy_report, LEVELS)

def show(lab):
    parts = sorted(partition(lab), key=lambda P: (min(len(s) for s in P), sorted(map(repr, P))))
    return '  |  '.join('{' + ','.join(sorted(''.join(map(str, sorted(s))) for s in P)) + '}' for P in parts)

# ---------------------------------------------------------------------------
def fin():
    """Example 'A fin on an edge of a triangle': tetrahedron 0146 with the
    triangles 124, 126; S = closed triangle 014, T = the rest."""
    K = Complex([(0, 1, 4, 6), (1, 2, 4), (1, 2, 6)])
    S = closure([(0, 1, 4)])
    lab = {s: ('S' if s in S else 'T') for s in K}
    X = Stratification(K, lab)
    print('fin: |K| =', len(K), ' stratification:', X.is_stratification())
    for level in LEVELS:
        print(f'  {level:9s} property: {has_property(X, level)}',
              ' B(S) =', sorted(''.join(map(str, sorted(b))) for b in bad_simplices(X, 'S', level)),
              ' Bbar(S) =', sorted(''.join(map(str, sorted(b))) for b in closed_bad_set(X, 'S', level)))
        out = refine(K, lab, level, 'connected')
        print('     output:', show(out))
        if level == 'weak-homology':
            print('     monodromy problems of the output over S:', len(monodromy_report(K, lab, out)))
    # the second maximal refinement at the frontier level
    Q = dict(lab)
    for s in closure([(0, 1), (1, 4)]):
        Q[s] = 'S1'
    print('  alternative {0,1,4,01,14} < {04,014}: frontier property',
          has_property(Stratification(K, Q), 'frontier'))

# ---------------------------------------------------------------------------
def monodromy_complex():
    """Example 'An acyclic fibre with monodromy'.  Returns K, lab_S, lab_Q."""
    def comp(a, b): return tuple(a[b[i]] for i in range(5))
    def inv(a):
        r = [0] * 5
        for i, x in enumerate(a): r[x] = i
        return tuple(r)
    ID = tuple(range(5))
    def power(a, n):
        r = ID
        for _ in range(n): r = comp(a, r)
        return r
    def transitive(g):
        orb, todo = {0}, [0]
        while todo:
            x = todo.pop()
            for h in g:
                for y in (h[x], inv(h)[x]):
                    if y not in orb: orb.add(y); todo.append(y)
        return len(orb) == 5
    gs = gt = None
    for a in permutations(range(5)):
        if a == ID or power(a, 3) != ID: continue
        for b in permutations(range(5)):
            if b != ID and power(b, 5) == ID and power(comp(a, b), 2) == ID and transitive([a, b]):
                gs, gt = a, b; break
        if gs: break
    V = {}
    def vert(n):
        V.setdefault(n, len(V)); return V[n]
    p = vert('p')
    loops = {g: [p, vert(g + '1'), vert(g + '2')] for g in 'st'}
    volt = {}
    def setv(x, y, a): volt[(x, y)] = a; volt[(y, x)] = inv(a)
    for g, h in (('s', gs), ('t', gt)):
        lp = loops[g]; setv(lp[0], lp[1], ID); setv(lp[1], lp[2], ID); setv(lp[2], lp[0], h)
    tris = set()
    for name, w in {'R1': 'sssTTTTT', 'R2': 'ststSSS'}.items():   # s^3 t^-5, (st)^2 s^-3
        bnd = []
        for ch in w:
            lp = loops[ch.lower()]
            seq = [lp[0], lp[1], lp[2], lp[0]] if ch.islower() else [lp[0], lp[2], lp[1], lp[0]]
            if not bnd: bnd.append(seq[0])
            bnd += seq[1:]
        bnd = bnd[:-1]; n = len(bnd)
        q = [vert(f'{name}q{i}') for i in range(n)]; c = vert(name + 'c')
        P = [ID]
        for i in range(n): P.append(comp(volt[(bnd[i], bnd[(i + 1) % n])], P[-1]))
        for i in range(n):
            j = (i + 1) % n
            setv(bnd[i], q[i], inv(P[i])); setv(bnd[j], q[i], inv(P[j] if j else ID))
            setv(q[i], q[j], ID); setv(q[i], c, ID)
            tris |= {frozenset((bnd[i], bnd[j], q[i])), frozenset((bnd[j], q[i], q[j])), frozenset((c, q[i], q[j]))}
    X = closure(tris)
    def lift(s, j):
        s = sorted(s); x0 = s[0]
        return sorted((x, j if x == x0 else volt[(x0, x)][j]) for x in s)
    top = set()
    for s in X:
        for j in range(5):
            lt = lift(s, j); xs = [x for x, _ in lt]
            for i in range(len(xs)):        # staircase prisms of the mapping cylinder
                top.add(frozenset(xs[:i + 1]) | frozenset(('t', x, jj) for x, jj in lt[i:]))
            top.add(frozenset(('t', x, jj) for x, jj in lt) | {'u'})   # cone on the cover
    L = closure(top)
    x0 = p
    Lp = closure([(x0, ('t', x0, j)) for j in range(5)] + [(('t', x0, j), 'u') for j in range(5)])
    J = L | {s | {'w'} for s in Lp} | {frozenset(['w'])}
    K = Complex({s | {'v'} for s in J})
    def labQ(s):
        core = s - {'v', 'w'}
        if not core: return 'R'
        return 'Tk' if all(isinstance(x, int) for x in core) else 'Tl'
    lab_Q = {s: labQ(s) for s in K}
    lab_S = {s: ('R' if l == 'R' else 'T') for s, l in lab_Q.items()}
    return K, lab_S, lab_Q

def monodromy():
    K, lab_S, lab_Q = monodromy_complex()
    print('monodromy example: |K| =', len(K), ' dim', K.dim())
    XQ = Stratification(K, lab_Q)
    print('  Q is a stratification:', XQ.is_stratification())
    probs = monodromy_report(K, lab_S, lab_Q)
    print('  monodromy problems:', len(probs))
    seen = set()
    for rho, Tk, U, kind, a, a2, d in probs:
        key = (rho, Tk, kind, d)
        if key in seen: continue
        seen.add(key)
        print(f'    rho={sorted(rho, key=repr)}  over F_rho({Tk}), U\'={set(U)}: {kind} in H_{d}')

if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if what in ('fin', 'all'): fin()
    if what in ('monodromy', 'all'): monodromy()
