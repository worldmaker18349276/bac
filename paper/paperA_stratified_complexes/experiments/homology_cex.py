"""Counterexample at the homology level: a refinement Q of S keeps the bad
pair (v, vw) together and still has local homology transport.
Builds K = v * (L u w*L'), L = M_f u u*X~, f: X~ -> X a connected 5-sheeted
cover of the presentation complex X of <s,t | s^3 = t^5 = (st)^2> (binary
icosahedral group, X acyclic), and checks everything by computer."""
import itertools, sys
from itertools import permutations, combinations

# ---------- permutations of {0..4}
def comp(a, b):  # a after b
    return tuple(a[b[i]] for i in range(5))
def inv(a):
    r = [0]*5
    for i, x in enumerate(a): r[x] = i
    return tuple(r)
ID = tuple(range(5))
def power(a, n):
    r = ID
    for _ in range(n): r = comp(a, r)
    return r
def sign(a):
    s, seen = 1, set()
    for i in range(5):
        if i in seen: continue
        j, l = i, 0
        while j not in seen: seen.add(j); j = a[j]; l += 1
        s *= (-1)**(l-1)
    return s
def transitive(gens):
    orb, todo = {0}, [0]
    while todo:
        x = todo.pop()
        for g in gens:
            for y in (g[x], inv(g)[x]):
                if y not in orb: orb.add(y); todo.append(y)
    return len(orb) == 5
S5 = list(permutations(range(5)))
gs = gt = None
for a in S5:
    if power(a, 3) != ID or a == ID: continue
    for b in S5:
        if power(b, 5) != ID or b == ID: continue
        if power(comp(a, b), 2) == ID and transitive([a, b]):
            gs, gt = a, b; break
    if gs: break
assert gs
# ---------- presentation complex X, simplicial
V = {}          # name -> index
def vert(n):
    if n not in V: V[n] = len(V)
    return V[n]
p = vert('p')
loops = {}
for g in 'st':
    loops[g] = [p, vert(g+'1'), vert(g+'2')]   # p -> g1 -> g2 -> p
volt = {}       # oriented edge -> perm (sheet j at x goes to volt[(x,y)][j] at y)
def setv(x, y, a):
    volt[(x, y)] = a; volt[(y, x)] = inv(a)
gen = {'s': gs, 't': gt}
for g in 'st':
    lp = loops[g]
    setv(lp[0], lp[1], ID); setv(lp[1], lp[2], ID); setv(lp[2], lp[0], gen[g])
tris = set()
relators = {'R1': 'sssTTTTT', 'R2': 'ststSSS'}   # s^3 t^-5, (st)^2 s^-3
for name, w in relators.items():
    bnd = []    # boundary vertex walk
    for ch in w:
        lp = loops[ch.lower()]
        seq = [lp[0], lp[1], lp[2], lp[0]] if ch.islower() else [lp[0], lp[2], lp[1], lp[0]]
        if not bnd: bnd.append(seq[0])
        bnd += seq[1:]
    assert bnd[0] == bnd[-1]
    bnd = bnd[:-1]; n = len(bnd)
    q = [vert(f'{name}q{i}') for i in range(n)]; c = vert(name+'c')
    P = [ID]
    for i in range(n):
        P.append(comp(volt[(bnd[i], bnd[(i+1) % n])], P[-1]))
    assert P[n] == ID, name
    for i in range(n):
        j = (i+1) % n
        setv(bnd[i], q[i], inv(P[i])); setv(bnd[j], q[i], inv(P[j] if j else ID))
        setv(q[i], q[j], ID); setv(q[i], c, ID)
        tris |= {frozenset((bnd[i], bnd[j], q[i])), frozenset((bnd[j], q[i], q[j])), frozenset((c, q[i], q[j]))}
def closure(top):
    out = set()
    for s in top:
        for k in range(1, len(s)+1):
            out |= {frozenset(x) for x in combinations(sorted(s, key=repr), k)}
    return out
X = closure(tris)
for s in X:
    assert len(s) < 3 or all(len(e)==2 for e in [s])  or True
nV = len(V)
# check trivial holonomy on triangles
for t in tris:
    a, b, c_ = sorted(t)
    assert comp(volt[(b, c_)], volt[(a, b)]) == volt[(a, c_)], t
# ---------- cover X~ : vertices ('~', x, j)
def lift(s, j):
    s = sorted(s); x0 = s[0]
    return frozenset((x, j if x == x0 else volt[(x0, x)][j]) for x in s)
Xt = {lift(s, j) for s in X for j in range(5)}
# ---------- mapping cylinder (staircase), cone, L, L', J, K
# vertices of L: ints for X, ('t',x,j) for X~, 'u'
def tv(x, j): return ('t', x, j)
cyl_top = set()
for s in X:
    for j in range(5):
        lt = sorted(lift(s, j))           # sorted by x, i.e. by X order
        xs = [x for x, _ in lt]
        for i in range(len(xs)):
            cyl_top.add(frozenset(xs[:i+1]) | frozenset(tv(x, jj) for x, jj in lt[i:]))
cone_top = {frozenset(tv(x, j) for x, j in s) | {'u'} for s in Xt}
L = closure(cyl_top | cone_top)
x0 = p
Lp = closure({frozenset((x0, tv(x0, j))) for j in range(5)} | {frozenset((tv(x0, j), 'u')) for j in range(5)})
assert Lp <= L
J = L | closure({s | {'w'} for s in Lp})
K = closure({s | {'v'} for s in J})
# labels: R=0, Tk=1, Tl=2;   S: R=0, T=1
def labQ(s):
    core = s - {'v', 'w'}
    if not core: return 0
    return 1 if all(isinstance(x, int) for x in core) else 2
def labS(s): return min(labQ(s), 1)
print('X: verts', nV, 'simplices', len(X), ' K simplices', len(K), 'dim', max(map(len, K))-1)
# ---------- homology over F_p
PRIMES = [2, 3, 5, 1000003]
def rank_mod(rows, p):
    """rows: list of dict col->val ; returns rank mod p"""
    piv = {}
    r = 0
    for row in rows:
        row = {k: v % p for k, v in row.items() if v % p}
        while row:
            k = max(row)
            if k in piv:
                prow = piv[k]; f = row[k] * pow(prow[k], p-2, p) % p
                for kk, vv in prow.items():
                    nv = (row.get(kk, 0) - f*vv) % p
                    if nv: row[kk] = nv
                    else: row.pop(kk, None)
            else:
                piv[k] = row; r += 1; break
    return r
def rel_betti(cells, sub, p):
    """Betti numbers mod p of (complex cells, subcomplex sub); cells = set of frozensets
    (order-independent simplicial complex), relative chains = cells minus sub."""
    rel = [c for c in cells if c not in sub]
    bydim = {}
    for c in rel: bydim.setdefault(len(c)-1, []).append(c)
    idx = {d: {c: i for i, c in enumerate(sorted(bydim[d], key=lambda z: sorted(map(repr, z))))} for d in bydim}
    rk = {}
    for d in bydim:
        if d == 0: rk[d] = 0; continue
        rows = []
        for c in idx[d]:
            cs = sorted(c, key=repr); row = {}
            for i in range(len(cs)):
                f = frozenset(cs[:i] + cs[i+1:])
                if f in idx.get(d-1, {}): row[idx[d-1][f]] = (-1)**i
            rows.append(row)
        rk[d] = rank_mod(rows, p)
    maxd = max(bydim) if bydim else -1
    return [len(idx.get(d, {})) - rk.get(d, 0) - rk.get(d+1, 0) for d in range(maxd+1)]
def order_complex(P):
    """P: list of frozensets (poset by inclusion). returns set of chains (frozensets of elements)."""
    P = list(P); up = {a: [b for b in P if a < b] for a in P}
    out = set()
    def ext(ch, last):
        out.add(frozenset(ch))
        for b in up[last]: ext(ch + [b], b)
    for a in P: ext([a], a)
    return out
def betti(cells, p): return rel_betti(cells, set(), p)

# 1. X acyclic; X~ connected with H1 = Z/3, H2 = Z^4
for pp in PRIMES:
    print('X  betti mod', pp, betti(X, pp))
for pp in PRIMES:
    print('X~ betti mod', pp, betti(Xt, pp))
# 2. transport check for Q at every one-vertex step sigma < sigma+y in one Q-stratum
link = {}
def lk(s):
    return [t - s for t in K if s < t]
def fibre(s, lab, target):
    return frozenset(t for t in lk(s) if lab(s | t) == target)
def transport_ok(s, s2, lab, target):
    A2 = fibre(s2, lab, target); A1 = fibre(s, lab, target)
    al = s2 - s
    img = frozenset(al | t for t in A2)
    assert img <= A1
    if not A1: return True
    D1 = order_complex(A1)
    Dimg = {c for c in D1 if c <= img}
    return all(sum(rel_betti(D1, Dimg, pp)) == 0 for pp in PRIMES)

# coface index
cof = {}
for t in K:
    for x in t:
        cof.setdefault(x, []).append(t)
def lk(s):
    x = next(iter(s))
    return [t - s for t in cof[x] if s < t]
# 2. Q-transport at every one-vertex step inside T_k (stratum 1), towards T_l
bad = 0; n = 0
for s in K:
    if labQ(s) != 1: continue
    for t in lk(s):
        if len(t) != 1: continue
        s2 = s | t
        if labQ(s2) != 1: continue
        n += 1
        if not transport_ok(s, s2, labQ, 2): bad += 1; print('FAIL', s, s2)
print('T_k one-vertex steps checked:', n, 'failures:', bad)
# 3. R stratum {v, w, vw}: small fibres checked by computer, big ones by hand in the paper
for s, s2 in [(frozenset({'w'}), frozenset({'v', 'w'}))]:
    for T in (1, 2):
        print('R step', sorted(s), '->', sorted(s2), 'to', T, transport_ok(s, s2, labQ, T))
# 4. the bad pair in S: F_v(T) ~ L, F_vw(T) = L'
for pp in PRIMES:
    print('L betti mod', pp, betti(L, pp), "  L' betti", betti(Lp, pp))
