"""Validation and benchmark of the homology-level transport test.

    python3 benchmark.py validate [N]   compare all methods on N random complexes
    python3 benchmark.py bench          timing table (old vs new)

Methods compared, at the 'homology' level:
  subsets  one complex per SET U of strata above S (the original code)
  chains   one complex per CHAIN U of strata (Mayer-Vietoris reduction)
  split    label-set pieces D_L of one relative complex, GF(p) prefilter
  split+sc the same, after the memoized fiber-lemma shortcut
"""
import sys, time, random
from itertools import combinations
import stratify as st
from stratify import Complex, Stratification, connected_refinement, closure, join

def pairs(X, one_vertex=True):
    for s in X.Kc:
        for t in X.Kc.cofaces(s):
            if X.lab[t] == X.lab[s] and (not one_vertex or len(t) == len(s) + 1):
                yield s, t

def ok_subsets(X, s, t):
    seen = sorted({X.lab[u] for u in X.Kc.cofaces(s)} & X.above(X.lab[s]), key=repr)
    for k in range(1, len(seen) + 1):
        for U in combinations(seen, k):
            st.STATS['complexes'] += 1
            if not st.restriction_ok(X.fibre(t, set(U)), X.fibre(s, set(U)), t - s, 'homology'):
                return False
    return True

def ok(X, s, t, method):
    if method == 'subsets':
        return ok_subsets(X, s, t)
    st.HOMOLOGY_METHOD = 'chains' if method == 'chains' else 'split'
    st.USE_SHORTCUT = (method == 'split+sc')
    return st.transport_ok(X, s, t, 'homology')

METHODS = ('subsets', 'chains', 'split', 'split+sc')

# ---------------------------------------------------------------- examples
def rand_example(rng):
    nv = rng.randint(5, 7)
    V = list(range(nv))
    d = rng.choice([2, 3])
    tops = [frozenset(rng.sample(V, d + 1)) for _ in range(rng.randint(2, 6))]
    Kc = Complex(tops)
    nl = rng.randint(2, 4)
    if rng.random() < .5:
        lab = {s: min(len(s) - 1 + rng.randrange(2), nl) for s in Kc.K}
    else:
        A = set(rng.sample(V, rng.randint(2, nv - 1)))
        B = set(rng.sample(V, rng.randint(1, 3)))
        def f(x):
            if x <= B and len(x) == 1: return 0
            if x <= A: return 1 if len(x) <= 2 else 2
            return 3
        lab = {x: f(x) for x in Kc.K}
    lab = connected_refinement(Kc, lab)
    return Stratification(Kc, lab)

def flag_example(n, m=4):
    """Delta^n * C_m, label = largest vertex of the Delta^n part (-1 if none):
    n+1 strata above the circle, totally ordered (worst case: every subset
    is a chain)."""
    D = [tuple(('d', i) for i in range(n + 1))]
    C = [(('c', i), ('c', (i + 1) % m)) for i in range(m)]
    K = Complex([tuple(s) for s in join(closure(D), closure(C)) if len(s) == n + 3])
    lab = {s: max([v[1] for v in s if v[0] == 'd'], default=-1) for s in K.K}
    return Stratification(K, lab)

def branching_example(k, n=2, m=4):
    """C_m * (k disjoint copies of Delta^n), labels (copy, largest vertex):
    k chains of n+1 strata, pairwise incomparable across copies."""
    D = [tuple(('d', j, i) for i in range(n + 1)) for j in range(k)]
    C = [(('c', i), ('c', (i + 1) % m)) for i in range(m)]
    maxs = [tuple(a | b) for a in map(frozenset, D) for b in map(frozenset, C)]
    K = Complex(maxs)
    def f(s):
        d = [v for v in s if v[0] == 'd']
        return (d[0][1], max(v[2] for v in d)) if d else 'c'
    lab = {s: f(s) for s in K.K}
    return Stratification(K, lab)

# ---------------------------------------------------------------- runs
def validate(N):
    rng = random.Random(1)
    n_pairs = disagree = 0
    for i in range(N):
        X = rand_example(rng)
        if not X.is_stratification():
            continue
        st.clear_memo()
        for s, t in pairs(X, one_vertex=False):
            res = {m: ok(X, s, t, m) for m in METHODS}
            n_pairs += 1
            if len(set(res.values())) != 1:
                disagree += 1
                print('DISAGREE', i, sorted(s), sorted(t), res)
    print(f'validated {n_pairs} restriction maps on {N} random complexes: {disagree} disagreements')

def time_all(X, method, reps=1):
    st.clear_memo()
    st.STATS.clear()
    t0 = time.perf_counter()
    res = [ok(X, s, t, method) for s, t in pairs(X)]
    dt = time.perf_counter() - t0
    return dt, all(res), dict(st.STATS)

def bench():
    cases = [(f'flag n={n}', flag_example(n)) for n in range(1, 6)]
    cases += [(f'branch k={k}', branching_example(k)) for k in (1, 2, 3, 4)]
    print(f'{"example":14s} {"|K|":>5s} {"pairs":>5s} ' + ' '.join(f'{m:>10s}' for m in METHODS) + '   result')
    for name, X in cases:
        assert X.is_stratification(), name
        row, results = [], set()
        for m in METHODS:
            dt, r, s = time_all(X, m)
            row.append(dt); results.add(r)
        print(f'{name:14s} {len(X.Kc.K):5d} {sum(1 for _ in pairs(X)):5d} '
              + ' '.join(f'{x:10.3f}' for x in row) + f'   {results}')
        sys.stdout.flush()

if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'bench'
    if what == 'validate':
        validate(int(sys.argv[2]) if len(sys.argv) > 2 else 100)
    else:
        bench()
