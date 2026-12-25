"""Validation and benchmark of the homology-level transport test.

    python3 benchmark.py validate [N]   compare all methods on N random complexes
    python3 benchmark.py broken [N]     the same on N complexes broken on purpose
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

# ---------------------------------------------------------------- breaking
def _new_label(X, lab, f, T):
    """Label of a new face f of the added simplex: the largest label of its
    codimension-one faces when these are comparable, else T."""
    ls = {lab[f - {v}] for v in f if len(f) > 1 and (f - {v}) in lab}
    if not ls:
        return T
    top = [l for l in ls if all(m == l or l in X.above(m) for m in ls)]
    return top[0] if top else T

def break_example(X, rng, tries=50):
    """Modify X so that one chosen one-vertex step sigma < sigma2 = sigma+{w}
    fails at the homology level.  Three moves, all inside the link of sigma
    and away from w, so F_{sigma2} is unchanged while F_sigma(T) changes:

      chord   add sigma+{a,b} for vertices a, b of F_sigma(T), a, b != w:
              a new edge ab in the fibre, which merges two components
              (H_0 drops) or closes a loop (H_1 grows);
      handle  if ab is already there: add sigma+{x,a} and sigma+{x,b} for a
              new vertex x, a path a-x-b in the fibre with the same effect;
      sprout  add sigma+{x} for a new vertex x: a new component of F_sigma(T)
              that sigma2 does not see (H_0 grows, frontier level fails).

    New simplices containing sigma get the label T, their other new faces
    the largest label of their facets.  Returns (Y, sigma, sigma2, move), with
    Y a Stratification, or None if no move keeps the frontier condition."""
    K, lab = set(X.Kc.K), dict(X.lab)
    steps = list(pairs(X))
    for _ in range(tries):
        if not steps:
            return None
        s, s2 = rng.choice(steps)
        (w,) = s2 - s
        Ts = sorted({lab[u] for u in X.Kc.cofaces(s)} & X.above(lab[s]), key=repr)
        if not Ts:
            continue
        T = rng.choice(Ts)
        verts = [v for v in {x for f in X.fibre(s, T) for x in f} if v != w and frozenset({v}) in X.fibre(s, T)]
        move = 'loop' if rng.random() < .8 else 'sprout'
        x = ('new', len(K))
        if move == 'loop':
            if len(verts) < 2:
                continue
            a, b = rng.sample(sorted(verts, key=repr), 2)
            move, tops = (('chord', [s | {a, b}]) if (s | {a, b}) not in K
                          else ('handle', [s | {x, a}, s | {x, b}]))
        else:
            tops = [s | {x}]
        K2, lab2 = set(K), dict(lab)
        for f in sorted((f for f in closure([tuple(n) for n in tops]) if f and f not in K), key=len):
            lab2[f] = T if f > s else _new_label(X, lab2, f, T)
            K2.add(f)
        Y = Stratification(Complex(K2), lab2)
        if Y.is_stratification():
            return Y, s, s2, move
    return None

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

def validate_broken(N):
    """Break N random complexes (and the two benchmark families) on purpose
    and compare all methods on every restriction map of the result.  The
    broken step itself must fail under every method."""
    rng = random.Random(2)
    bases = [flag_example(1), flag_example(2), branching_example(1), branching_example(2)]
    n_pairs = n_fail = n_hom_only = disagree = made = 0
    moves = {'chord': 0, 'handle': 0, 'sprout': 0}
    i = 0
    while made < N:
        i += 1
        X = bases[i % len(bases)] if i % 5 == 0 else rand_example(rng)
        if not X.is_stratification():
            continue
        b = break_example(X, rng)
        if b is None:
            continue
        Y, s, s2, move = b
        made += 1; moves[move] += 1
        st.clear_memo()
        for a, c in pairs(Y, one_vertex=False):
            res = {m: ok(Y, a, c, m) for m in METHODS}
            n_pairs += 1
            n_fail += not res['subsets']
            n_hom_only += (not res['subsets']) and st.transport_ok(Y, a, c, 'branch')
            if len(set(res.values())) != 1:
                disagree += 1
                print('DISAGREE', i, sorted(a, key=repr), sorted(c, key=repr), res)
        r = {m: ok(Y, s, s2, m) for m in METHODS}
        if any(r.values()):
            print('BROKEN STEP PASSED', i, move, sorted(s, key=repr), sorted(s2, key=repr), r)
    print(f'validated {n_pairs} restriction maps ({n_fail} failing, {n_hom_only} of them '
          f'only at the homology level) on {made} broken complexes '
          f'({moves["chord"]} chord, {moves["handle"]} handle, {moves["sprout"]} sprout): {disagree} disagreements')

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
    if what == 'broken':
        validate_broken(int(sys.argv[2]) if len(sys.argv) > 2 else 100)
    elif what == 'validate':
        validate(int(sys.argv[2]) if len(sys.argv) > 2 else 100)
    else:
        bench()
