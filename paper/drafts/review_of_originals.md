# Summary

**[paper1.md](https://github.com/worldmaker18349276/polytope/blob/HEAD/paper1.md), the original (2023).** It starts informally, using parameterized surfaces ("facets"), embed functions, orientation signs, vertex figures, and examples like the crescent, Riemann surface and torus. It then defines an *abstract orientable incidence structure* as a graded bounded acyclic category with a semi-diamond property. On top of that it builds upper and lower categories (vertex and face figures), section categories, local-embedding functors, morphism chains and a nerve, generalized diamond, strong-unsplittability and strong-decomposability conditions, and finally semi-regular normal CW complexes and barycentric subdivision. The ideas are good; the rigor is informal.

**[rewrite_simplicial.md](rewrite_simplicial.md) (last modified Nov 21).** It replaces the parameterized surfaces with an abstract simplicial complex plus a combinatorial stratification, using the poset (Alexandrov) topology. It proves:
- the frontier order is a partial order;
- strata are locally closed;
- connected implies path-connected;
- standard facts about links and barycentric subdivision.

It then defines combinatorial paths, homotopy, exit paths and "local transport", and adds an *incidence interchange property*, illustrated with a mapping-cylinder counterexample. From these it builds a stratum-level exit-path category, proves it is acyclic, and defines an abstract incidence structure as a bounded acyclic category. Everything after that (upper categories, nerve, diamond, orientation) is missing.

**[rewrite_conical.md](rewrite_conical.md) (last modified Nov 29, so actually the newer file).** This is a fragment with no title or introduction. It works with topological conically stratified spaces and tries three different routes to a stratum-level exit-path category:
1. holink transport;
2. a section headed `## old` with local exit-path germs, conical shrinking, and transport-equivalence classes;
3. an orbit quotient of the point-level exit-path category.

The three routes are never reconciled, and nothing connects back to the original paper.

# The central problem, shared by both rewrites

Everything hinges on how to handle **monodromy**, meaning that carrying a local incidence around a loop in a stratum can bring it back as a different local incidence. Each document handles it differently, and the choice changes what the theory means:

| | Riemann surface / mapping cylinder of z ↦ z² |
|---|---|
| paper1.md | Says there are **two** incidence relations, which are not continuous ([paper1.md:64-67](https://github.com/worldmaker18349276/polytope/blob/HEAD/paper1.md#L64-L67)). |
| rewrite | Takes the quotient by monodromy, giving **one** morphism ([rewrite_conical.md:712-724](rewrite_conical.md#L712-L724)). |
| rewrite2 | Assumes the interchange property, which **excludes** this space entirely ([rewrite_simplicial.md:751-839](rewrite_simplicial.md#L751-L839)). |

Your 2023 Riemann-surface example *is* rewrite2's mapping-cylinder counterexample. Its boundary is one connected circle covering C twice, not two separate embeddings. That contradicts paper1's own principle that "local connectedness can be propagated via connectivity". You need to make this decision explicitly. Neither ChatGPT version flags that it overturns your earlier example.

The interchange property also rules out ℝP² built as a circle plus a disk glued by a degree-2 map. That is a valid semi-regular normal CW complex under paper1's definition. It is fine again once a vertex is added, which suggests the real condition is about how fine the stratification is.

# Problems in rewrite2

1. **"Strict exit path" is never defined**, yet the whole transport section is built on it ([:663-668](rewrite_simplicial.md#L663-L668)).
2. **The transport relation is too fine.** It allows only *exchange* and *end extension*, with no face insertion or deletion. Example: S = vertex v, T = an open disk stratum containing triangles t₁ and t₂ that share an interior edge e ∋ v. Then (v,t₁), (v,t₂) and (v,e,…) fall into three classes, although there should be one morphism. Fix: add the insertion move, or restrict to saturated (codimension-1 step) chains.
3. **The composition is ill-typed.** `[q]∘[p] = [p*c*q]` ([:746](rewrite_simplicial.md#L746), [:851](rewrite_simplicial.md#L851)), but p*c*q goes down inside T, so it is not a strictly increasing path and has no class under ~. A straightening lemma is needed.
4. **Two incompatible definitions of ~.** Step 2 of the category proof ([:866](rewrite_simplicial.md#L866)) uses "∃ a,b with p*b ≃ a*p′", but ~ was defined through elementary moves. No lemma shows the two agree.
5. **The uniqueness-of-transport proof is broken** ([:699-732](rewrite_simplicial.md#L699-L732)). It mentions "shrink" operations that were never defined, contains garbled sentences, and handles only downward steps.
6. **Strata are not assumed homogeneous.** The paper allows branches and singularities inside strata ([:95](rewrite_simplicial.md#L95)), so the link can change along a stratum. Taking the quotient by transport then merges local incidences that should stay distinct. paper1 explicitly required "all points on V give the same vertex figure"; the commented-out locally-conical section was meant to fix this.
7. **Path homotopy has gaps** ([:270-322](rewrite_simplicial.md#L270-L322)):
   - It is unclear whether `⊂` means ⊊. If it does, the backtrack (σ,τ,σ) can never reduce to (σ), so paths have no inverses.
   - Homotopies are not required to pass through exit paths.
   - Nothing proves that combinatorial homotopy matches topological homotopy, yet the mapping-cylinder argument depends on it.
8. **Wrong order in the mapping-cylinder example** ([:795](rewrite_simplicial.md#L795)). It claims S < R, but the bottom circle is not in the closure of the top circle; they are incomparable.
9. **Crescent example** ([:893-934](rewrite_simplicial.md#L893-L934)):
   - It never proves that p_r ≠ p_l, which is the whole point of the example.
   - It uses "homotopy groups" where it means classes.
   - q_l is missing its brackets.
   - It mixes the labels {n} and {0}.
   - The description of C₂ ("…0 … excluding 0") contradicts itself.
10. **The text on boundedness is muddled** ([:1013](rewrite_simplicial.md#L1013)). Uniqueness of initial and terminal morphisms is automatic by definition, so it is not an extra requirement. The point it is reaching for works only if the empty simplex ∅ is in K and forms its own stratum: then Hom(∅,T) ≅ π₀(T), and uniqueness becomes a *theorem* equivalent to connected strata. The file is inconsistent about this anyway: the link proof puts ∅ ∈ lk, while sd uses only nonempty simplices.
11. **Structure:**
    - The link and sd machinery ([:409-660](rewrite_simplicial.md#L409-L660)) is never used.
    - The sections "Stratum-Level Exit-Path Category" and "Local Incidence Structure" are empty headings.
    - The abstract and title still describe the old paper (parameterized surfaces, CW complexes, "orientable").

# Problems in rewrite

1. **The germ colimit is ill-defined** ([:355-379](rewrite_conical.md#L355-L379)). The maps go Exit_V → Exit_U for V ⊆ U, which is the wrong direction for a colimit over shrinking neighbourhoods. The corollary rescues this by working in one fixed conical neighbourhood; use that as the definition instead.
2. **Holink transport claims strict functoriality**, (q₂*q₁)_* = (q₂)_*∘(q₁)_*. But the construction depends on choices of charts and subdivisions, so it holds only up to homotopy. The "straightening" lemma ([:246-332](rewrite_conical.md#L246-L332)) is hand-waving, not a proof.
3. **The composition definition is ill-typed** ([:748-756](rewrite_conical.md#L748-L756)). "q*r_z ≃ r" concatenates a path ending at y with one starting at z.
4. **Both well-definedness proofs are wrong, at the same step:**
   - At [:782-788](rewrite_conical.md#L782-L788), the monodromy ambiguity lands in Hom(S,R), not in Hom(T,R), so the T-equivalence cannot absorb it.
   - At [:952-965](rewrite_conical.md#L952-L965), the loop h′h⁻¹ sits in the *middle* of g∘h′∘f, but ~_G lets you absorb loops only at the endpoints.

   This is exactly the gap that rewrite2's interchange property was invented to fill.
5. **Unproven claims:**
   - The promised result "Exit_str is a quotient of Exit_pt" is never proved.
   - The exit-path theorem is stated without a citation, and its homotopies are not required to go through exit paths.
   - "Lemma 8" is a hard-coded reference that will not match amsthm's numbering.
   - Antisymmetry of the frontier order is used without proof; the argument is easy using local closedness.

# Problems in the original paper1.md

1. **Orientation is missing from the abstract definition.** "Orientable" is in the name and the diamond property uses sign(φ), but sign data is not part of the abstract definition at [:97](https://github.com/worldmaker18349276/polytope/blob/HEAD/paper1.md#L97).
2. **Inconsistent terminology:**
   - The definition says "semi-diamond" ([:97](https://github.com/worldmaker18349276/polytope/blob/HEAD/paper1.md#L97)) but the later section says "weak-diamond" ([:194](https://github.com/worldmaker18349276/polytope/blob/HEAD/paper1.md#L194)).
   - "Strongly unsplittable" means *all* sections at [:136](https://github.com/worldmaker18349276/polytope/blob/HEAD/paper1.md#L136), which would wrongly make every diamond splittable, but sections of "rank > 2" at [:199](https://github.com/worldmaker18349276/polytope/blob/HEAD/paper1.md#L199).
3. **A compact, connected *open* subset** ([:24](https://github.com/worldmaker18349276/polytope/blob/HEAD/paper1.md#L24)) is impossible in ℝⁿ unless empty, and your own example (0,π/4)² is not compact. You probably mean "relatively compact".
4. **The weak-diamond examples look mismatched.** Excluding initial morphisms is what admits a *ray* (one endpoint); a bi-infinite line already passes through the decomposability clause. The rank-2 example for the decomposability clause should be a *circle*, not a sphere.
5. **Nerve section** ([:155-156](https://github.com/worldmaker18349276/polytope/blob/HEAD/paper1.md#L155-L156)):
   - "Only one 0-chain" holds only for chains of ∅→𝕌.
   - Applying the inverse of d₁ repeatedly with d′ᵢ = dᵢ is off by one, since d′₁ would delete F itself.
   - Depending on the direction of the chain, the construction gives the lower category instead of the upper one.
6. **The acyclicity claim is false** ([:159](https://github.com/worldmaker18349276/polytope/blob/HEAD/paper1.md#L159)). "Non-recursive + finite ⇒ acyclic" fails for the two-object groupoid A ≅ B, which is non-recursive and finite but has non-identity morphisms both ways.
7. **Terminology clash.** "Facet" conventionally means a codimension-1 face; you use it for every face.
8. Typos: abtract, fregment, definiton, dimentional, "Their are", inifinite, decomposible, splitted.

# Overall assessment

- rewrite2 has the better *foundation*: combinatorial, provable, and the interchange counterexample is a real insight. Its *proofs* around transport and composition are not correct yet.
- rewrite is mostly a dead end. Its conical-shrinking proposition is the only solid piece worth keeping.
- Neither rewrite has reached what paper1 is actually about: upper categories as vertex figures, diamonds, the nerve, and orientation.

My suggestion for rewrite2:
1. Define strict exit paths as saturated chains.
2. Add a homogeneity (constant-link) condition on strata.
3. Put ∅ in K.
4. Make the monodromy decision explicitly, and reword the Riemann-surface example in paper1 to match.
5. Only then rebuild the composition through a straightening lemma.
