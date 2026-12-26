"""Computer checks for notes/incidence_category.md, Sections 1-7.

    python3 chains_test.py            the two named examples (seconds)
    python3 chains_test.py random 400 random stratified complexes (about a minute)

For a stratified complex this computes
  * the sheets Lambda_rho(s) = components of the nested chains over s with foot rho,
  * the quotients of the exit-path category by the kernel of Phi (branches only)
    and of Phi+ (all sheets), by closing the generating steps,
  * the isomorphism classes, relative to the source, of chains of morphisms,
    to be compared with the sheets.
"""
import os
import random
import sys
from collections import defaultdict
from itertools import combinations

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..',
                                'paperA_stratified_complexes', 'stratify'))
from stratify import Complex, Stratification, connected_refinement, has_property  # noqa: E402


class UnionFind:
    def __init__(self, items):
        self.p = {x: x for x in items}

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        self.p[self.find(a)] = self.find(b)


class Sheets:
    """Lambda^s(rho): components of the nested chains mu over s with rho <= mu[0]."""

    def __init__(self, K, lab):
        self.lab = lab
        self.X = Stratification(K, lab)
        self.K = list(K)
        self.up = {r: [t for t in self.K if r < t] for r in self.K}
        self.memo = {}

    def lt(self, a, b):
        return a != b and b in self.X.above(a)

    def sequences(self, minimum):
        """Strictly increasing sequences of strata whose first entry is >= minimum."""
        out = []

        def extend(s):
            out.append(s)
            for t in self.X.strata:
                if self.lt(s[-1], t):
                    extend(s + (t,))
        for t in self.X.strata:
            if t == minimum or self.lt(minimum, t):
                extend((t,))
        return out

    def nested(self, s, rho):
        chains = [(m,) for m in [rho] + self.up[rho] if self.lab[m] == s[0]]
        for t in s[1:]:
            chains = [c + (m,) for c in chains for m in self.up[c[-1]] if self.lab[m] == t]
        return chains

    def classes(self, s, rho):
        """dict: nested chain -> representative of its component."""
        if (s, rho) not in self.memo:
            chains = self.nested(s, rho)
            uf = UnionFind(chains)
            known = set(chains)
            for c in chains:                       # change one entry at a time
                for i, m in enumerate(c):
                    for m2 in self.up[m]:
                        d = c[:i] + (m2,) + c[i + 1:]
                        if d in known:
                            uf.union(c, d)
            self.memo[s, rho] = {c: uf.find(c) for c in chains}
        return self.memo[s, rho]

    def count(self, s, rho):
        return len(set(self.classes(s, rho).values()))

    def sheets_bijective(self):
        """Is Lambda^s(rho') -> Lambda^s(rho) bijective for rho < rho' in one stratum?"""
        for r in self.K:
            for r2 in self.up[r]:
                if self.lab[r] != self.lab[r2]:
                    continue
                for s in self.sequences(self.lab[r]):
                    big, small = self.classes(s, r2), self.classes(s, r)
                    image = {big[c]: small[c] for c in big}
                    if len(set(image.values())) != len(image) or len(image) != self.count(s, r):
                        return False
        return True


class Quotient:
    """Ex / ker(Phi) for depth = 1, Ex / ker(Phi+) for depth = None.

    A morphism sigma -> tau is stored as (tau, map Phi(tau) -> Phi(sigma))."""

    def __init__(self, sheets, depth=None):
        self.Z, lab = sheets, sheets.lab
        self.seqs = {t: [s for s in sheets.sequences(t) if depth is None or len(s) <= depth]
                     for t in sheets.X.strata}
        self.elements = {r: sorted({(s, x) for s in self.seqs[lab[r]]
                                    for x in sheets.classes(s, r).values()}, key=repr)
                         for r in sheets.K}
        self.steps = defaultdict(list)             # r -> [(r2, pullback Phi(r2) -> Phi(r))]
        for r in sheets.K:
            for r2 in sheets.up[r]:
                pull = {(s, x): (s, sheets.classes(s, r)[x]) for s, x in self.elements[r2]}
                self.steps[r].append((r2, pull))
                if lab[r] == lab[r2]:
                    inverse = {b: a for a, b in pull.items()}
                    assert len(inverse) == len(pull) == len(self.elements[r]), 'not invertible'
                    self.steps[r2].append((r, inverse))
        self.memo = {}

    def morphisms(self, sigma):
        if sigma not in self.memo:
            start = (sigma, tuple(self.elements[sigma]))
            seen, todo = {start}, [start]
            while todo:
                tau, f = todo.pop()
                fmap = dict(zip(self.elements[tau], f))
                for tau2, pull in self.steps[tau]:
                    g = (tau2, tuple(fmap[pull[y]] for y in self.elements[tau2]))
                    if g not in seen:
                        seen.add(g)
                        todo.append(g)
            self.memo[sigma] = seen
        return self.memo[sigma]

    def compose(self, g, f):
        """g after f."""
        fmap = dict(zip(self.elements[f[0]], f[1]))
        return (g[0], tuple(fmap[y] for y in g[1]))

    def chain_classes(self, sigma, s):
        """Number of chains sigma -> s[1] -> ... -> s[-1] up to isomorphism fixing sigma."""
        lab = self.Z.lab
        base = {t: next(r for r in self.Z.K if lab[r] == t) for t in s[1:]}
        chains = [()]
        for t in s[1:]:
            new = []
            for c in chains:
                source = c[-1][0] if c else sigma
                new += [c + (f,) for f in self.morphisms(source) if f[0] == base[t]]
            chains = new
        uf = UnionFind(chains)
        for c in chains:
            for i, f in enumerate(c):
                target = f[0]
                for a in self.morphisms(target):
                    if a[0] != target:
                        continue
                    # (f, g) ~ (a f, g a^-1): compare (f, g' a) with (a f, g')
                    if i + 1 == len(c):
                        uf.union(c, c[:i] + (self.compose(a, f),))
                    else:
                        for g in self.morphisms(target):
                            if self.compose(g, a) == c[i + 1]:
                                uf.union(c, c[:i] + (self.compose(a, f), g) + c[i + 2:])
        return len({uf.find(c) for c in chains})


def name(s):
    return ''.join(map(str, sorted(s, key=str)))


def moebius_in_sphere():
    """K = boundary of the 4-simplex; M = the 5-vertex Moebius band {i,i+1,i+2} mod 5."""
    K = Complex([c for c in combinations(range(5), 4)])
    band = {frozenset((i, (i + 1) % 5, (i + 2) % 5)) for i in range(5)}
    core = {frozenset((i, (i + 1) % 5)) for i in range(5)}
    boundary = {frozenset((i, (i + 2) % 5)) for i in range(5)} | {frozenset((i,)) for i in range(5)}
    return K, {s: 'S0' if s in boundary else 'S1' if s in band | core else 'S2' for s in K}


def cone_on(K, lab):
    """Cone v*K; the cone strata are v*S, with v itself in v*S0."""
    CK = Complex([tuple(s) + ('v',) for s in K])
    out = {}
    for s in CK:
        t = s - {'v'}
        out[s] = ('b' + lab[s]) if 'v' not in s else (lab[t] if t else 'S0')
    return CK, out


def levels(K, lab):
    X = Stratification(K, lab)
    return {l: has_property(X, l) for l in ('branch', 'weak-homology', 'homology')}


def named_examples():
    K, lab = moebius_in_sphere()
    Z = Sheets(K, lab)
    s = ('S0', 'S1', 'S2')
    print('Moebius band in the 3-sphere: strat', Z.X.is_stratification(), levels(K, lab),
          'sheets bijective', Z.sheets_bijective())
    print('  sheets over S0<S1<S2 at each simplex of S0:',
          {name(r): Z.count(s, r) for r in K if lab[r] == 'S0'})
    r0 = frozenset((0,))
    r1 = next(r for r in K if lab[r] == 'S1')
    for title, depth in (('ker Phi ', 1), ('ker Phi+', None)):
        Q = Quotient(Z, depth)
        hom = lambda a, t: len([f for f in Q.morphisms(a) if f[0] == t])
        r2 = next(r for r in K if lab[r] == 'S2')
        print(f'  {title}: Aut(S0), Aut(S1), Aut(S2) =', hom(r0, r0), hom(r1, r1), hom(r2, r2),
              ' Hom(S0,S1), Hom(S1,S2), Hom(S0,S2) =', hom(r0, r1), hom(r1, r2), hom(r0, r2),
              ' chain classes over S0<S1<S2 =', Q.chain_classes(r0, s))

    CK, clab = cone_on(K, lab)
    Z = Sheets(CK, clab)
    v, vw = frozenset('v'), frozenset(('v', 0))
    print('cone on it, v in the lowest cone stratum: strat', Z.X.is_stratification(), levels(CK, clab),
          'sheets bijective', Z.sheets_bijective())
    print('  sheets over S0<S1<S2 at v and at v0:', Z.count(s, v), Z.count(s, vw))


def random_tests(n, seed=1):
    rng = random.Random(seed)
    tally = defaultdict(int)
    for _ in range(n):
        m = rng.randint(4, 6)
        K = Complex([rng.sample(range(m), rng.randint(2, 4)) for _ in range(rng.randint(2, 6))])
        marked = {s: 'A' if rng.random() < .35 else 'B' if rng.random() < .3 else 'C' for s in K}
        lab = connected_refinement(K, marked)
        X = Stratification(K, lab)
        lev = 'homology' if has_property(X, 'homology') else 'branch' if has_property(X, 'branch') else None
        if lev is None:
            tally['no branch transport'] += 1
            continue
        Z = Sheets(K, lab)
        ok = Z.sheets_bijective()
        tally[f'{lev}: sheets bijective {ok}'] += 1
        if lev == 'homology':
            assert ok
        if not ok or max(map(len, Z.sequences(min(X.strata, key=lambda t: len(X.above(t)))))) > 5:
            continue
        P, Q = Quotient(Z, 1), Quotient(Z, None)
        for t in X.strata:
            r = next(r for r in K if lab[r] == t)
            for s in Z.sequences(t):
                if s[0] == t and 2 <= len(s) <= 4:
                    assert Q.chain_classes(r, s) == Z.count(s, r), (K.simplices, lab, s)
                    tally['chain counts checked, Phi+'] += 1
                    tally['of these with several sheets'] += Z.count(s, r) > 1
                    tally['of these wrong for Phi'] += P.chain_classes(r, s) != Z.count(s, r)
    for k in sorted(tally):
        print(f'  {k}: {tally[k]}')


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'random':
        random_tests(int(sys.argv[2]) if len(sys.argv) > 2 else 400)
    else:
        named_examples()
