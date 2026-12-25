import sys, random, itertools
sys.path.insert(0, '/mnt/project-files/paper_archive/paperA_stratified_complexes/stratify')
from stratify import *

def pairs(X):
    for s in X.Kc:
        for t in X.Kc.cofaces(s):
            if X.lab[t] == X.lab[s]:
                yield s, t

def check_sets(X, s, t, sets_of_labels):
    a = t - s
    for U in sets_of_labels:
        F1 = X.fibre(s, U); F2 = X.fibre(t, U)
        if not restriction_ok(F2, F1, a, 'homology'):
            return False
    return True

def stratum_strong(X):
    for s, t in pairs(X):
        ab = sorted(X.above(X.lab[s]), key=repr)
        Us = [set(c) for k in range(1, len(ab)+1) for c in itertools.combinations(ab, k)]
        if not check_sets(X, s, t, Us): return False
    return True

def branch_strong(X, cap=2**10):
    for s, t in pairs(X):
        a = t - s
        ab = X.above(X.lab[s])
        F1 = X.fibre(s, ab)
        lab1 = {x: X.lab[s | x] for x in F1}
        # branches at s: components of each single-stratum fibre
        br = []
        for T in ab:
            Ft = [x for x in F1 if lab1[x] == T]
            c = components(Ft)
            for r in set(c.values()):
                br.append(frozenset(x for x in Ft if c[x] == r))
        F2 = X.fibre(t, ab)
        n = len(br)
        subsets = itertools.chain.from_iterable(itertools.combinations(range(n), k) for k in range(1, n+1))
        for cnt, idx in enumerate(subsets):
            if cnt > cap: break
            B = set().union(*[br[i] for i in idx])
            pre = [y for y in F2 if (a | y) in B]
            if not restriction_ok(pre, list(B), a, 'homology'):
                return False
    return True

def link_strat(X, sigma):
    """pi_0 S_sigma on lk(sigma) (sigma=None: pi_0 S on K)."""
    if sigma is None:
        simp = list(X.Kc.K); labf = lambda x: X.lab[x]
    else:
        simp = X.Kc.link(sigma); labf = lambda x: X.lab[sigma | x]
    lab = {}
    byl = defaultdict(list)
    for x in simp: byl[labf(x)].append(x)
    for l, xs in byl.items():
        c = components(xs)
        for x in xs: lab[x] = (l, repr(sorted(map(repr, c[x]))))
    return Stratification(Complex(simp), lab)

def rand_example(rng):
    nv = rng.randint(5, 7)
    V = list(range(nv))
    d = rng.choice([2, 3])
    tops = [frozenset(rng.sample(V, d+1)) for _ in range(rng.randint(2, 6))]
    Kc = Complex(tops)
    nl = rng.randint(2, 4)
    lab = {s: rng.randrange(nl) for s in Kc.K}
    # bias: make labels monotone-ish by dimension
    lab = {s: min(len(s)-1 + rng.randrange(2), nl) for s in Kc.K} if rng.random() < .5 else lab
    if rng.random() < .6:
        A = set(rng.sample(V, rng.randint(2, nv-1))); Bv = set(rng.sample(V, rng.randint(1, 3)))
        def f(x):
            if x <= Bv and len(x) == 1: return 0
            if x <= A: return 1 if len(x) <= 2 else 2
            return 3
        lab = {x: f(x) for x in Kc.K}
    lab = connected_refinement(Kc, lab)
    return Stratification(Kc, lab)

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 200
stats = defaultdict(int)
for i in range(N):
    X = rand_example(rng)
    if not X.is_stratification(): stats['notstrat'] += 1; continue
    w = has_property(X, 'homology')
    if not w: stats['weak_fail'] += 1; continue
    ss = stratum_strong(X); bs = branch_strong(X)
    stats[f'weak ss={ss} bs={bs}'] += 1
    if not ss: print('weak but not strong', i)
    if ss != bs: print('EQUIV COUNTEREXAMPLE', i, X.lab); 
    if bs:
        ok = True
        for sig in [None] + list(X.Kc.K):
            L = link_strat(X, sig)
            if not L.is_stratification(): print('LINK NOT STRAT', i); ok = False; break
            if not branch_strong(L): print('HEREDITY FAIL', i, sig); ok = False; break
        stats[f'heredity ok={ok}'] += 1
        # nontrivial cases: more than 2 strata
        nt = sum(1 for a,b in pairs(X) if sum(1 for T in X.above(X.lab[a]) if X.fibre(b,T)) >= 2)
        if nt: stats['bs with pairs seeing >=2 strata'] += 1
print(dict(stats))
