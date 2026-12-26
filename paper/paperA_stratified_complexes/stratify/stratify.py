"""
stratify.py -- combinatorial stratifications of finite simplicial complexes,
local E-transport, the refinement algorithm, and the monodromy test.

Companion code to Paper A ("Branch-, Homologically and Homotopically
Stratified Simplicial Complexes").  Notation follows the paper.

  complex       K: a finite set of frozensets (nonempty simplices), closed
                under nonempty faces.  Vertices are any hashable objects.
  labelling     lab: dict simplex -> label (any hashable).  A partition of K.
  strata        S_i = lab^{-1}(i); S_i <= S_j iff some simplex of S_i is a face
                of a simplex of S_j (frontier order).
  fibre         F_sigma(U) = { tau in lk(sigma) : lab(sigma u tau) in U },
                a poset under inclusion (U a set of labels; F_sigma(T) = F_sigma({T})).
  restriction   r_{sigma' sigma}: F_sigma'(U) -> F_sigma(U),
                tau -> (sigma' \\ sigma) u tau.
  levels        'frontier'  r surjective on components (pi_0)
                'branch'    r bijective on components
                'homology'  r induces an isomorphism on H_*( ; Z) of order complexes
                            on F(U) for every CHAIN U of strata above S (the local
                            homology transport property; by the proposition
                            "Reduction to whole strata", via Mayer-Vietoris, this
                            is equivalent to the branch-wise definition of the paper)
                'weak-homology'  the same, but only for single strata U = {T}
                (the homotopy level is not decidable in general and is omitted).
                At the frontier and branch levels single strata suffice, by the
                same proposition, so the weak and local versions coincide.
  bad simplex   sigma in S is bad if r_{sigma' sigma} fails the level for some
                proper coface sigma' of sigma in S (and some T > S, or some
                chain U of strata above S at the homology level).
  closed bad set  Bbar(S) = faces in S of bad simplices.

Main entry points
  Complex(maxsimplices)                      build K
  Stratification(K, lab)                     strata, order, fibres
  transport_ok(X, sigma, sigma2, level)      one restriction map at all T > S
  has_property(X, level)                     local E-transport property
  bad_simplices(X, S, level), closed_bad_set(X, S, level)
  refine(K, lab, level, method)              the algorithm: P^{Psi,E}
  monodromy_report(K, lab_S, lab_Q, ...)     diagnostic for the weak homology
                                             level (monodromy of local systems)
  separates_bad_pairs(K, lab_S, lab_Q, level)

Homology: exact over Z (Smith normal form of the relative chain complex of
the order complexes).  The monodromy test works over a prime field GF(p)
(default p = 2 and p = 1000003; trivial over Z implies trivial over every
GF(p), so a nontrivial GF(p)-monodromy is a certificate).
"""
from collections import defaultdict, deque
from itertools import combinations

# ----------------------------------------------------------------------------
# complexes
# ----------------------------------------------------------------------------

def _key(x):
    return repr(x)

def closure(maxsimplices):
    """All nonempty faces of the given simplices, as frozensets."""
    out = set()
    for s in maxsimplices:
        s = sorted(s, key=_key)
        for k in range(1, len(s) + 1):
            out.update(frozenset(c) for c in combinations(s, k))
    return out

class Complex:
    """A finite simplicial complex with a coface index."""
    def __init__(self, simplices):
        self.K = closure(simplices)
        self._by_vertex = defaultdict(list)
        for t in self.K:
            for x in t:
                self._by_vertex[x].append(t)

    def __iter__(self):
        return iter(self.K)

    def __len__(self):
        return len(self.K)

    def cofaces(self, s):
        """Proper cofaces of s."""
        x = next(iter(s))
        return [t for t in self._by_vertex[x] if s < t]

    def link(self, s):
        return [t - s for t in self.cofaces(s)]

    def dim(self):
        return max(len(s) for s in self.K) - 1

def join(A, B):
    """Join of two complexes (sets of frozensets) on disjoint vertex sets."""
    out = set(A) | set(B)
    for a in A:
        for b in B:
            out.add(a | b)
    return out

def cone(A, apex):
    return join(A, {frozenset([apex])})

# ----------------------------------------------------------------------------
# stratifications
# ----------------------------------------------------------------------------

class Stratification:
    """A labelling of a complex, with strata, frontier order and fibres."""
    def __init__(self, K, lab):
        self.Kc = K if isinstance(K, Complex) else Complex(K)
        self.lab = dict(lab)
        assert set(self.lab) == self.Kc.K, "labelling must cover K"
        self.strata = defaultdict(set)
        for s, l in self.lab.items():
            self.strata[l].add(s)
        self.up = defaultdict(set)       # covering-free relation: i < j
        for s, l in self.lab.items():
            for t in self.Kc.cofaces(s):
                if self.lab[t] != l:
                    self.up[l].add(self.lab[t])

    def is_stratification(self):
        """Frontier condition: if a simplex of S_i is a face of one of S_j,
        then every simplex of S_i is (the closure of S_j is a union of strata)."""
        for i, Si in self.strata.items():
            seen = defaultdict(set)
            for s in Si:
                for t in self.Kc.cofaces(s):
                    if self.lab[t] != i:
                        seen[self.lab[t]].add(s)
            if any(len(v) != len(Si) for v in seen.values()):
                return False
        return True

    def above(self, i):
        """Labels of strata strictly above S_i (transitive closure)."""
        out, todo = set(), list(self.up[i])
        while todo:
            j = todo.pop()
            if j not in out:
                out.add(j)
                todo.extend(self.up[j])
        return out

    def fibre(self, sigma, U):
        """F_sigma(U) as a list of frozensets (U: a label or a set of labels)."""
        if not isinstance(U, (set, frozenset)):
            U = {U}
        return [t - sigma for t in self.Kc.cofaces(sigma) if self.lab[t] in U]

# ----------------------------------------------------------------------------
# posets: components and integral homology of order complexes
# ----------------------------------------------------------------------------

def components(P):
    """Map element -> representative of its component (comparability graph)."""
    P = list(P)
    parent = {x: x for x in P}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for x in P:
        for y in P:
            if x < y:
                parent[find(x)] = find(y)
    return {x: find(x) for x in P}

def order_complex(P):
    """Chains of the poset P (frozensets ordered by inclusion), as tuples
    sorted increasingly."""
    P = list(P)
    up = {a: [b for b in P if a < b] for a in P}
    out = []
    def ext(ch):
        out.append(tuple(ch))
        for b in up[ch[-1]]:
            ext(ch + [b])
    for a in P:
        ext([a])
    return out

def _smith_rank_and_unit(rows, ncols):
    """Diagonalize an integer matrix (list of row dicts col->int) by
    unimodular row and column operations.  Returns (rank, unit), where unit
    says that all nonzero diagonal entries are +-1, i.e. the cokernel of the
    transposed map is torsion-free."""
    M = [dict(r) for r in rows if r]
    rank, unit = 0, True
    while M:
        # pick the entry of smallest absolute value
        best = None
        for i, r in enumerate(M):
            for j, v in r.items():
                if best is None or abs(v) < abs(best[2]):
                    best = (i, j, v)
                    if abs(v) == 1:
                        break
            if best and abs(best[2]) == 1:
                break
        i, j, v = best
        piv = M[i]
        changed = False
        # reduce the pivot column in the other rows
        for k, r in enumerate(M):
            if k == i or j not in r:
                continue
            q = r[j] // v
            for c, w in piv.items():
                nv = r.get(c, 0) - q * w
                if nv:
                    r[c] = nv
                else:
                    r.pop(c, None)
            if j in r:
                changed = True
        # reduce the pivot row (column operations)
        for c in list(piv):
            if c == j:
                continue
            q = piv[c] // v
            if q:
                # column c -= q * column j, applied to all rows
                for r in M:
                    if j in r:
                        nv = r.get(c, 0) - q * r[j]
                        if nv:
                            r[c] = nv
                        else:
                            r.pop(c, None)
            if piv.get(c):
                changed = True
        if changed:
            M = [r for r in M if r]
            continue
        # pivot is alone in its row and column.  Any diagonal form (not
        # necessarily Smith) computes the cokernel, so a non-unit pivot means
        # torsion.
        if abs(v) != 1:
            unit = False
        rank += 1
        M.pop(i)
        M = [r for r in M if r]
    return rank, unit

def relative_acyclic(P, Q):
    """Is H_*(Delta(P), Delta(Q); Z) = 0, for a subposet Q of P?"""
    Qs = set(Q)
    chains = [c for c in order_complex(P) if not all(x in Qs for x in c)]
    bydim = defaultdict(list)
    for c in chains:
        bydim[len(c) - 1].append(c)
    index = {d: {c: k for k, c in enumerate(v)} for d, v in bydim.items()}
    rk, unit = {}, {}
    for d, cs in bydim.items():
        if d == 0:
            rk[d], unit[d] = 0, True
            continue
        rows = []
        for c in cs:
            row = {}
            for k in range(len(c)):
                f = c[:k] + c[k + 1:]
                if f in index.get(d - 1, {}):
                    row[index[d - 1][f]] = (-1) ** k
            rows.append(row)
        rk[d], unit[d] = _smith_rank_and_unit(rows, len(index.get(d - 1, {})))
    for d, cs in bydim.items():
        if len(cs) != rk.get(d, 0) + rk.get(d + 1, 0):
            return False                     # free part
        if not unit.get(d + 1, True):
            return False                     # torsion in degree d
    return True

_P = 2147483647                              # prime for the GF(p) prefilter

def _rank_mod_p(rows, p=_P):
    """Rank over GF(p) of a sparse matrix (list of row dicts col->int)."""
    pivots = {}                              # col -> reduced row with leading col
    rank = 0
    for r in rows:
        r = {c: v % p for c, v in r.items() if v % p}
        while r:
            c = min(r)
            if c not in pivots:
                inv = pow(r[c], p - 2, p)
                pivots[c] = {k: v * inv % p for k, v in r.items()}
                rank += 1
                break
            piv, f = pivots[c], r[c]
            for k, v in piv.items():
                nv = (r.get(k, 0) - f * v) % p
                if nv:
                    r[k] = nv
                else:
                    r.pop(k, None)
    return rank

def chains_acyclic(chains, stats=None):
    """Is the chain complex spanned by the given chains (tuples), with the
    boundary restricted to faces that are again among them, acyclic over Z?
    The given set must be closed under the faces that the boundary keeps,
    which holds for a relative complex and for the label pieces D_L.
    A GF(p) rank computation rejects first; the integral Smith reduction is
    run only if the GF(p) test passes (acyclic over Z implies over GF(p))."""
    if not chains:
        return True
    bydim = defaultdict(list)
    for c in chains:
        bydim[len(c) - 1].append(c)
    index = {d: {c: k for k, c in enumerate(v)} for d, v in bydim.items()}
    rows = {}
    for d, cs in bydim.items():
        if d == 0:
            rows[d] = []
            continue
        rd = []
        for c in cs:
            row = {}
            for k in range(len(c)):
                f = c[:k] + c[k + 1:]
                if f in index.get(d - 1, {}):
                    row[index[d - 1][f]] = (-1) ** k
            rd.append(row)
        rows[d] = rd
    if stats is not None:
        stats['pieces'] = stats.get('pieces', 0) + 1
        stats['cells'] = stats.get('cells', 0) + len(chains)
        stats['max_piece'] = max(stats.get('max_piece', 0), len(chains))
    rkp = {d: _rank_mod_p(rows[d]) for d in bydim}
    for d, cs in bydim.items():
        if len(cs) != rkp.get(d, 0) + rkp.get(d + 1, 0):
            return False                     # not acyclic over GF(p), hence not over Z
    if stats is not None:
        stats['smith'] = stats.get('smith', 0) + 1
    for d in bydim:
        if d == 0:
            continue
        rk, unit = _smith_rank_and_unit(rows[d], len(index.get(d - 1, {})))
        if not unit:
            return False                     # torsion
    return True

def split_relative_acyclic(P, Q, label, stats=None):
    """Label-set splitting.  For a poset P with an order-preserving label map
    and a subposet Q, decide whether H_*(Delta(P_U), Delta(Q_U); Z) = 0 for
    EVERY chain U of labels, where P_U = label^{-1}(U).  By the lemma
    "Splitting by label sets" this holds iff every piece
        D_L = { chains c of P, not inside Q, with label set exactly L }
    is acyclic, with the boundary keeping only faces of the same label set.
    Each chain of P lies in exactly one piece."""
    Qs = set(Q)
    pieces = defaultdict(list)
    for c in order_complex(P):
        if all(x in Qs for x in c):
            continue
        pieces[frozenset(label(x) for x in c)].append(c)
    return all(chains_acyclic(cs, stats) for cs in pieces.values())

# ----------------------------------------------------------------------------
# transport
# ----------------------------------------------------------------------------

LEVELS = ('frontier', 'branch', 'homology', 'weak-homology')

def restriction_ok(F2, F1, alpha, level):
    """Is r: F2 -> F1, tau -> alpha u tau, in the class of the level?"""
    if level in ('frontier', 'branch'):
        c1, c2 = components(F1), components(F2)
        img = {}
        for x in F2:
            img.setdefault(c2[x], c1[alpha | x])
        n1 = len(set(c1.values()))
        if len(set(img.values())) != n1:
            return False                     # not surjective
        if level == 'branch' and len(img) != n1:
            return False                     # not injective
        return True
    if level in ('homology', 'weak-homology'):
        image = [alpha | x for x in F2]
        return relative_acyclic(F1, image)   # long exact sequence of the pair
    raise ValueError(level)

HOMOLOGY_METHOD = 'split'     # 'split' (label-set pieces) or 'chains' (one complex per chain U)
USE_SHORTCUT = True           # try the memoized fiber-lemma shortcut first ('split' only)
STATS = defaultdict(int)      # counters for benchmarks
_MEMO = {}                    # (simplex, frozenset U) -> is F_simplex(U) acyclic

def clear_memo():
    _MEMO.clear()

def _strata_chains(X, labels):
    """Nonempty chains (totally ordered subsets) of the given strata."""
    labels = sorted(labels, key=_key)
    up = {T: X.above(T) for T in labels}
    comparable = lambda a, b: b in up[a] or a in up[b]
    out = []
    def ext(ch, rest):
        for i, T in enumerate(rest):
            if all(comparable(T, S) for S in ch):
                out.append(ch + [T])
                ext(ch + [T], rest[i + 1:])
    ext([], labels)
    return [frozenset(c) for c in out]

def _fibre_acyclic(X, rho, U):
    """Is F_rho(U) nonempty with the homology of a point?  Memoized."""
    key = (rho, U)
    if key not in _MEMO:
        STATS['memo_miss'] += 1
        F = X.fibre(rho, set(U))
        _MEMO[key] = bool(F) and relative_acyclic(F, [F[0]])
    else:
        STATS['memo_hit'] += 1
    return _MEMO[key]

def shortcut_ok(X, sigma, sigma2, chains):
    """Homological Quillen fiber lemma for r: F_sigma2(U) -> F_sigma(U), for
    all chains U at once.  For eta in F_sigma(U), the fibre of r over eta is
    { x in F_sigma(U) : x >= eta u alpha }: it has a least element if
    eta u alpha lies in F_sigma(U), it is F_{sigma u eta u alpha}(U) if
    eta u alpha is a simplex of the link with label outside U, and it is
    empty otherwise.  Returns True if every fibre is acyclic (then r is a
    homology isomorphism for every U); False means 'undecided'."""
    alpha = sigma2 - sigma
    K = X.Kc.K
    labels = set().union(*chains) if chains else set()
    for t in X.Kc.cofaces(sigma):
        T = X.lab[t]
        if T not in labels:
            continue                         # not in any fibre F_sigma(U)
        full = t | alpha
        if full not in K:
            STATS['shortcut_fail'] += 1
            return False
        Tf = X.lab[full]
        for U in chains:
            if T in U and Tf not in U and not _fibre_acyclic(X, full, U):
                STATS['shortcut_fail'] += 1
                return False
    STATS['shortcut_ok'] += 1
    return True

def transport_ok(X, sigma, sigma2, level):
    """r_{sigma2 sigma} lies in the class for every stratum T > S; at the
    'homology' level, on F(U) for every chain U of strata above S (sets of
    strata totally ordered by <=; other sets follow by Mayer-Vietoris)."""
    S = X.lab[sigma]
    alpha = sigma2 - sigma
    # only strata meeting the link of sigma matter (other fibres are empty)
    seen = {X.lab[t] for t in X.Kc.cofaces(sigma)} & X.above(S)
    if level == 'homology':
        STATS['pairs'] += 1
        if HOMOLOGY_METHOD == 'split':
            chains = _strata_chains(X, seen)
            if USE_SHORTCUT and shortcut_ok(X, sigma, sigma2, chains):
                return True
            F1 = X.fibre(sigma, seen)
            image = [alpha | x for x in X.fibre(sigma2, seen)]
            return split_relative_acyclic(F1, image, lambda x: X.lab[sigma | x], STATS)
        sets = [set(U) for U in _strata_chains(X, seen)]
    else:
        sets = [{T} for T in sorted(seen, key=_key)]
    for U in sets:
        if level == 'homology':
            STATS['complexes'] += 1
        if not restriction_ok(X.fibre(sigma2, U), X.fibre(sigma, U), alpha, level):
            return False
    return True

def has_property(X, level):
    """Local E-transport property.  One-vertex steps suffice, since the
    classes are closed under composition."""
    for s in X.Kc:
        for t in X.Kc.cofaces(s):
            if len(t) == len(s) + 1 and X.lab[t] == X.lab[s]:
                if not transport_ok(X, s, t, level):
                    return False
    return True

def bad_simplices(X, S, level):
    """B(S): simplices sigma of S with a proper coface sigma' in S such that
    r_{sigma' sigma} fails for some T > S (all cofaces, not only one-vertex steps)."""
    B = set()
    for s in X.strata[S]:
        for t in X.Kc.cofaces(s):
            if X.lab[t] == S and not transport_ok(X, s, t, level):
                B.add(s)
                break
    return B

def closed_bad_set(X, S, level):
    """Bbar(S): faces in S of bad simplices."""
    B = bad_simplices(X, S, level)
    return {s for s in X.strata[S] if any(s <= b for b in B)}

# ----------------------------------------------------------------------------
# refinement methods Psi and the algorithm
# ----------------------------------------------------------------------------

def natural_refinement(Kc, lab):
    """Psi = natural: coarsest stratification refining the partition
    (repeatedly split a part along the faces of a higher part)."""
    lab = dict(lab)
    fresh = _fresh(lab)
    while True:
        parts = defaultdict(set)
        for s, l in lab.items():
            parts[l].add(s)
        split = False
        for i, Si in parts.items():
            seen = defaultdict(set)
            for s in Si:
                for t in Kc.cofaces(s):
                    if lab[t] != i:
                        seen[lab[t]].add(s)
            for j, faces in seen.items():
                if len(faces) != len(Si):
                    new = next(fresh)
                    for s in faces:
                        lab[s] = new
                    split = True
                    break
            if split:
                break
        if not split:
            return lab

def connected_refinement(Kc, lab):
    """Psi = c: coarsest stratification with connected strata refining the
    partition (natural refinement, then split strata into components)."""
    lab = dict(lab)
    while True:
        lab = natural_refinement(Kc, lab)
        fresh = _fresh(lab)         # after natural_refinement, which adds labels
        parts = defaultdict(set)
        for s, l in lab.items():
            parts[l].add(s)
        changed = False
        for i, Si in parts.items():
            comp = components(Si)
            roots = sorted(set(comp.values()), key=lambda r: sorted(map(_key, r)))
            for r in roots[1:]:
                new = next(fresh)
                for s in Si:
                    if comp[s] == r:
                        lab[s] = new
                changed = True
        if not changed:
            return lab

def _fresh(lab):
    n = 0
    while True:
        cand = ('new', n)
        n += 1
        if cand not in lab.values():
            yield cand

METHODS = {'natural': natural_refinement, 'connected': connected_refinement}

def refine(K, lab, level='branch', method='connected', verbose=False):
    """The algorithm of Section 4: returns the (Psi, E)-refinement P^{Psi,E}.

    Process strata top-down; an eligible stratum (unsettled, everything above
    it settled) is settled if it has no bad simplex, and otherwise its closed
    bad set is split off and Psi is applied.  The output is independent of the
    processing order (canonicity)."""
    Kc = K if isinstance(K, Complex) else Complex(K)
    psi = METHODS[method]
    lab = psi(Kc, lab)
    settled = set()
    while True:
        X = Stratification(Kc, lab)
        cand = [i for i in X.strata if i not in settled and X.up[i] <= settled]
        if not cand:
            return lab
        i = sorted(cand, key=_key)[0]
        Bbar = closed_bad_set(X, i, level)
        if verbose:
            print(f'stratum {i}: {len(X.strata[i])} simplices, closed bad set {len(Bbar)}')
        if not Bbar:
            settled.add(i)
            continue
        new = ('split', len(settled), len(lab))
        for s in Bbar:
            lab[s] = new
        lab = psi(Kc, lab)
        # settled strata are untouched: Psi is local below

def partition(lab):
    parts = defaultdict(set)
    for s, l in lab.items():
        parts[l].add(s)
    return {frozenset(v) for v in parts.values()}

def refines(lab_fine, lab_coarse):
    P = partition(lab_coarse)
    return all(any(q <= p for p in P) for q in partition(lab_fine))

# ----------------------------------------------------------------------------
# bad pairs and the monodromy test (homology level)
# ----------------------------------------------------------------------------

def separates_bad_pairs(K, lab_S, lab_Q, level, S=None):
    """Does Q separate the bad pairs of S (of every stratum, or of S)?
    Returns the list of bad pairs (sigma, sigma') of S lying in one Q-stratum."""
    Kc = K if isinstance(K, Complex) else Complex(K)
    XS = Stratification(Kc, lab_S)
    kept = []
    for s in Kc:
        if S is not None and lab_S[s] != S:
            continue
        for t in Kc.cofaces(s):
            if lab_S[t] == lab_S[s] and lab_Q[t] == lab_Q[s]:
                if not transport_ok(XS, s, t, level):
                    kept.append((s, t))
    return kept

def _modp_basis_homology(P, p):
    """Homology of Delta(P) over GF(p): returns (chains_by_dim, index, H)
    where H[d] = (basis matrix of H_d representatives as list of dict,
    a solver that writes a d-cycle in that basis modulo boundaries)."""
    chains = order_complex(P)
    bydim = defaultdict(list)
    for c in chains:
        bydim[len(c) - 1].append(c)
    index = {d: {c: k for k, c in enumerate(v)} for d, v in bydim.items()}
    def boundary(d):
        # columns = d-chains, rows = (d-1)-chains ; as list of column dicts
        cols = []
        for c in bydim[d]:
            col = {}
            for k in range(len(c)):
                f = c[:k] + c[k + 1:]
                if d > 0:
                    col[index[d - 1][f]] = (-1) ** k % p
            cols.append(col)
        return cols
    return bydim, index, boundary

def _rref_solve(vectors, p):
    """Gaussian elimination mod p on a list of vectors (dicts).  Returns a
    function reduce(v) -> (residual, coefficients over the input vectors)."""
    basis = []          # (pivot, vec, coeffs)
    for i, v in enumerate(vectors):
        v = {k: x % p for k, x in v.items() if x % p}
        co = {i: 1}
        for piv, b, bc in basis:
            if piv in v:
                f = v[piv]
                for k, x in b.items():
                    nv = (v.get(k, 0) - f * x) % p
                    if nv:
                        v[k] = nv
                    else:
                        v.pop(k, None)
                for k, x in bc.items():
                    co[k] = (co.get(k, 0) - f * x) % p
        if v:
            piv = min(v)
            inv = pow(v[piv], p - 2, p)
            v = {k: x * inv % p for k, x in v.items()}
            co = {k: x * inv % p for k, x in co.items()}
            basis.append((piv, v, co))
    def reduce(w):
        w = {k: x % p for k, x in w.items() if x % p}
        co = {}
        for piv, b, bc in basis:
            if piv in w:
                f = w[piv]
                for k, x in b.items():
                    nv = (w.get(k, 0) - f * x) % p
                    if nv:
                        w[k] = nv
                    else:
                        w.pop(k, None)
                for k, x in bc.items():
                    co[k] = (co.get(k, 0) + f * x) % p
        return w, co
    return reduce, len(basis)

class _Stalk:
    """H_*(Delta(P); GF(p)) with a chosen basis and coordinates."""
    def __init__(self, P, p):
        self.P = list(P)
        self.p = p
        self.bydim, self.index, bd = _modp_basis_homology(self.P, p)
        self.basis = {}       # d -> list of cycle dicts
        self.coord = {}       # d -> function cycle -> tuple of coordinates
        for d in self.bydim:
            # cycles: kernel of boundary_d ; boundaries: image of boundary_{d+1}
            Bd = bd(d + 1) if (d + 1) in self.bydim else []
            Z = self._kernel(bd(d), len(self.bydim[d]), d)
            # extend boundaries to cycles: pick cycles independent mod B
            reps, vecs = [], list(Bd)
            reduce_cur, _ = _rref_solve(vecs, p)
            for z in Z:
                res, _ = reduce_cur(z)
                if res:                       # independent modulo B + reps
                    vecs.append(z)
                    reps.append(z)
                    reduce_cur, _ = _rref_solve(vecs, p)
            self.basis[d] = reps
            reduce_all, _ = _rref_solve(Bd + reps, p)
            nB = len(Bd)
            def coord(z, reduce_all=reduce_all, nB=nB, n=len(reps)):
                res, co = reduce_all(z)
                assert not res, 'not a cycle modulo the basis'
                return tuple(co.get(nB + k, 0) for k in range(n))
            self.coord[d] = coord

    def _kernel(self, cols, n, d):
        if d == 0:
            return [{k: 1} for k in range(n)]
        p = self.p
        # kernel of the linear map given by columns (dicts row->val)
        kern = []
        pivots = []
        for j, c in enumerate(cols):
            v = dict(c)
            co = {j: 1}
            for piv, b, bc in pivots:
                if piv in v:
                    f = v[piv]
                    for k, x in b.items():
                        nv = (v.get(k, 0) - f * x) % p
                        if nv:
                            v[k] = nv
                        else:
                            v.pop(k, None)
                    for k, x in bc.items():
                        co[k] = (co.get(k, 0) - f * x) % p
            if v:
                piv = min(v)
                inv = pow(v[piv], p - 2, p)
                pivots.append((piv, {k: x * inv % p for k, x in v.items()},
                               {k: x * inv % p for k, x in co.items()}))
            else:
                kern.append({k: x for k, x in co.items() if x})
        return kern

    def dims(self):
        return {d: len(b) for d, b in self.basis.items() if b}

def _induced_matrix(src, dst, f, d):
    """Matrix of H_d(src) -> H_d(dst) induced by the order embedding f."""
    p = src.p
    cols = []
    for z in src.basis.get(d, []):
        w = {}
        for k, x in z.items():
            ch = src.bydim[d][k]
            img = tuple(f(y) for y in ch)
            j = dst.index[d][img]
            w[j] = (w.get(j, 0) + x) % p
        cols.append(dst.coord[d](w))
    n = len(dst.basis.get(d, []))
    return [[cols[c][r] for c in range(len(cols))] for r in range(n)]

def _matmul(A, B, p):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) % p
             for j in range(len(B[0]) if B else 0)] for i in range(len(A))]

def _matinv(A, p):
    n = len(A)
    M = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        r = next((r for r in range(c, n) if M[r][c] % p), None)
        if r is None:
            return None
        M[c], M[r] = M[r], M[c]
        inv = pow(M[c][c], p - 2, p)
        M[c] = [x * inv % p for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [(x - f * y) % p for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]

def local_system_monodromy(X, rho, Tk, Uprime, p=1000003):
    """Monodromy of the local system of U' over F_rho(Tk).

    Nodes a of A = F_rho(Tk) carry H_*(F_{rho u a}(U'); GF(p)); the covering
    relation a2 < a carries the map induced by tau -> (a \\ a2) u tau.  Returns
    a list of problems: ('not iso', a, a2, d) or ('monodromy', a, a2, d)."""
    A = X.fibre(rho, Tk)
    if not A or not Uprime:
        return []
    stalks = {a: _Stalk(X.fibre(rho | a, set(Uprime)), p) for a in A}
    degrees = set()
    for st in stalks.values():
        degrees |= set(st.dims())
    Aset = set(A)
    edges = [(a, a2) for a in A for a2 in A if len(a2) + 1 == len(a) and a2 < a]
    problems = []
    for d in sorted(degrees):
        M = {}
        for a, a2 in edges:
            alpha = a - a2
            mat = _induced_matrix(stalks[a], stalks[a2], lambda y, al=alpha: al | y, d)
            n1 = len(stalks[a].basis.get(d, []))
            n2 = len(stalks[a2].basis.get(d, []))
            if n1 != n2 or (n1 and _matinv(mat, p) is None):
                problems.append(('not iso', a, a2, d))
                continue
            M[(a, a2)] = mat
        if any(pr[0] == 'not iso' and pr[3] == d for pr in problems):
            continue
        # spanning forest of the Hasse diagram; frame T[a]: H(root) -> H(a)
        nbr = defaultdict(list)
        for (a, a2) in M:
            nbr[a].append(a2)
            nbr[a2].append(a)
        frame, tree = {}, set()
        for root in A:
            if root in frame:
                continue
            n = len(stalks[root].basis.get(d, []))
            frame[root] = [[int(i == j) for j in range(n)] for i in range(n)]
            q = deque([root])
            while q:
                x = q.popleft()
                for y in nbr[x]:
                    if y in frame:
                        continue
                    if (x, y) in M:                  # x = a, y = a2: go down
                        frame[y] = _matmul(M[(x, y)], frame[x], p)
                    else:                            # go up: invert
                        frame[y] = _matmul(_matinv(M[(y, x)], p), frame[x], p)
                    tree.add(frozenset((x, y)))
                    q.append(y)
        for (a, a2), mat in M.items():
            if frozenset((a, a2)) in tree:
                continue
            if _matmul(mat, frame[a], p) != frame[a2]:
                problems.append(('monodromy', a, a2, d))
    return problems

def _up_sets(labels, up):
    """All nonempty up-sets of the given labels w.r.t. the strict order 'up'."""
    labels = list(labels)
    res = []
    for k in range(1, len(labels) + 1):
        for U in combinations(labels, k):
            U = set(U)
            if all((up_j in U) for i in U for up_j in up[i] if up_j in labels):
                res.append(frozenset(U))
    return res

def monodromy_report(K, lab_S, lab_Q, p=1000003, verbose=False):
    """Diagnostic for the weak homology level.  For every stratum T of S:
    for every up-set U of the Q-strata T_1..T_m in T, every minimal T_k in U,
    U' = U - {T_k}, and every simplex rho of S u T below T_k, test whether the
    local system of U' over F_rho(T_k) is trivial.  Returns the list of
    problems.  An empty list means that a Q with the WEAK local homology
    transport property still separates the homology-bad pairs of S (the
    homotopy argument goes through); a Q with the local homology transport
    property separates them anyway (Proposition "Bad pairs must be separated")."""
    Kc = K if isinstance(K, Complex) else Complex(K)
    XQ = Stratification(Kc, lab_Q)
    XS = Stratification(Kc, lab_S)
    problems = []
    for T, simplices in XS.strata.items():
        Ts = sorted({lab_Q[s] for s in simplices}, key=_key)
        if len(Ts) < 2:
            continue
        below = [s for s in Kc if lab_S[s] == T or T in XS.above(lab_S[s])]
        for U in _up_sets(Ts, XQ.up):
            mins = [k for k in U if not any(j in U for j in Ts if k in XQ.up[j])]
            for Tk in mins:
                Uprime = U - {Tk}
                if not Uprime:
                    continue
                for rho in below:
                    if lab_Q[rho] == Tk or not X_fibre_nonempty(XQ, rho, Tk):
                        continue
                    pr = local_system_monodromy(XQ, rho, Tk, Uprime, p)
                    if pr and verbose:
                        print('rho', sorted(rho, key=_key), 'Tk', Tk, "U'", set(Uprime), pr[:3])
                    problems += [(rho, Tk, Uprime) + x for x in pr]
    return problems

def X_fibre_nonempty(X, rho, T):
    return any(X.lab[t] == T for t in X.Kc.cofaces(rho))
