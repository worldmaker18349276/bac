# stratify — the refinement algorithm of Paper A, with the monodromy test

Pure Python 3, no dependencies. Notation follows Paper A (`paperA.md`).

```
python3 tests.py              # sanity checks of the homology code
python3 examples.py fin       # Example "A fin on an edge of a triangle"      (< 1 s)
python3 examples.py monodromy # Example "An acyclic fibre with monodromy"     (~ 20 s)
python3 benchmark.py validate # the four homology-test variants agree on random complexes
python3 benchmark.py broken   # the same on complexes broken on purpose (many failing maps)
python3 benchmark.py bench    # timing table of §4 "Complexity of the homology test" (slow: the old variants take minutes at the largest sizes)
```

## Data

* **Complex**: `Complex(maximal_simplices)` closes the given simplices under nonempty faces. Simplices are `frozenset`s of arbitrary hashable vertices. `K.cofaces(s)`, `K.link(s)`, `K.dim()`.
* **Labelling**: a `dict` simplex → label covering every simplex. Labels are arbitrary hashables. The partition into label classes is the partition 𝒫 of the paper.
* **Stratification**: `Stratification(K, lab)` gives the strata (`X.strata[i]`), the frontier order (`X.up[i]` = labels directly above, `X.above(i)` = all labels above), the frontier condition (`X.is_stratification()`), and the fibres `X.fibre(sigma, U)` = F_σ(U) (U a label or a set of labels), as lists of link simplices.

## Levels

`level` is one of `'frontier'`, `'branch'`, `'homology'`, `'weak-homology'`:

| level | the restriction r_{σ'σ} must be |
|---|---|
| frontier | surjective on components (π₀), on F(T) for each T > S |
| branch | bijective on components, on F(T) for each T > S |
| homology | an isomorphism on H_*(;ℤ) of order complexes, on F(U) = ⋃_{T∈U} F(T) for **every chain U** of strata above S (other sets follow by Mayer–Vietoris) |
| weak-homology | the same, but only on F(T) for single strata T > S |

The paper defines the local 𝓔-transport property branch-wise: the restriction over the union of any set of branches must lie in 𝓔. By Proposition "Reduction to whole strata", single strata suffice at the frontier and branch levels, and unions of whole strata suffice at the homology level, which is what the code tests. Only strata meeting the link of σ are enumerated; the homology test runs on the pieces D_L of Lemma "Splitting by label sets" (each chain of the order complex is processed once), with a GF(p) rank prefilter before the exact ℤ reduction and a memoized fiber-lemma shortcut.

Switches in `stratify.py`: `HOMOLOGY_METHOD = 'split'` (default) or `'chains'` (one complex per chain U, the direct test); `USE_SHORTCUT = True/False`; `STATS` counts pieces, cells, Smith reductions and shortcut outcomes; `clear_memo()` empties the shortcut memo between complexes. The weak homology level is the per-stratum condition, which does not force bad pairs to be separated (Example "An acyclic fibre with monodromy").

The homotopy level is left out: it is undecidable in general (see the paper).

Homology is **exact over ℤ**. r is a homology isomorphism iff the pair (Δ F_σ(T), Δ r(F_σ'(T))) is acyclic. That is tested by diagonalizing the relative boundary matrices over ℤ: the ranks must match, and every pivot must be ±1, since a non-unit pivot means torsion.

## Functions

| function | paper |
|---|---|
| `transport_ok(X, sigma, sigma2, level)` | r_{σ2 σ} lies in the class, for every T > S |
| `has_property(X, level)` | local 𝓔-transport property (one-vertex steps suffice, by composition) |
| `bad_simplices(X, S, level)` | B(S): σ has *some* proper coface σ' in S with a failing r_{σ'σ} |
| `closed_bad_set(X, S, level)` | B̄(S): faces in S of bad simplices (the splitting rule) |
| `natural_refinement(K, lab)` | Ψ = ♮: coarsest stratification refining a partition |
| `connected_refinement(K, lab)` | Ψ = c: coarsest stratification with connected strata |
| `refine(K, lab, level, method)` | the algorithm: returns 𝒫^{Ψ,𝓔}, with `method` in `'natural'`, `'connected'` |
| `separates_bad_pairs(K, lab_S, lab_Q, level)` | lists the bad pairs of 𝒮 that 𝒬 keeps in one stratum |
| `local_system_monodromy(XQ, rho, Tk, U')` | monodromy of the local system of U′ over F_ρ(T_k) |
| `monodromy_report(K, lab_S, lab_Q)` | diagnostic for the weak homology level (not a result of the current paper) |

### The algorithm (`refine`)

1. Apply Ψ to the input partition.
2. Repeatedly pick an *eligible* stratum, meaning one that is unsettled and has every stratum above it settled.
   - If its closed bad set is empty, settle it.
   - Otherwise split the closed bad set off and apply Ψ again. Settled strata are never touched.
3. When no stratum is eligible, return the labelling.

The output does not depend on the order in which strata are processed. With `method='connected'`, at the branch and homology levels the output is the coarsest connected refinement with the property (Theorem "Coarsest connected refinements"). At the weak homology level it need not be; it is the coarsest among those refinements 𝒬 with the weak property that pass the monodromy test below.

### The monodromy test (`monodromy_report`)

Given 𝒮 and a refinement 𝒬, take each stratum T of 𝒮 and let T₁…T_m be the 𝒬-strata in T. The test then runs over:
- every up-set U of the T_i,
- every minimal T_k in U, with U′ = U ∖ {T_k},
- every simplex ρ of S ∪ T below T_k.

For each such choice it builds the local system on A = F_ρ(T_k):
- each a ∈ A carries H_*(F_{ρ∪a}(U′); GF(p));
- each Hasse edge a₂ ⋖ a carries the matrix induced by τ ↦ (a∖a₂) ∪ τ.

The check itself:
1. Choose a spanning forest of the Hasse diagram of A.
2. Identify all stalks of a component with the root's stalk along the forest.
3. Require every non-forest edge to commute with this identification.

A failure is reported as `('monodromy', a, a2, d)`, or as `('not iso', a, a2, d)` if a transition map is not even an isomorphism.

* An empty report means that a 𝒬 with the weak homology property still separates the homology-bad pairs of 𝒮: the homotopy argument goes through with trivial local systems. (This was a proposition in an earlier draft; with the local homology transport property the separation holds unconditionally.)
* Over a field, trivial ℤ-monodromy implies trivial GF(p)-monodromy, so a reported problem is a genuine twist. The default is p = 1000003, which agrees with ℚ unless p divides some torsion; pass `p=2` etc. to test other primes.
* Monodromy on H₀ is a permutation of branches. This is what the monodromy example shows: the report flags exactly ρ = v, over F_v(T_k) = X, with U′ = {T_l}, in H₀.

The test enumerates up-sets of the 𝒬-strata in each 𝒮-stratum, which is exponential in their number. That number is small in practice.

## Files

* `stratify.py`: the library.
* `examples.py`: the fin example (outputs at all levels, and the second maximal refinement at the frontier level), and the monodromy example (it builds the 21,095-simplex complex and runs the monodromy test).
* `tests.py`: homology sanity checks: RP² torsion, a disk, a circle.

The earlier search scripts are in `../experiments/`. They use an older, less documented copy of the same ideas.
