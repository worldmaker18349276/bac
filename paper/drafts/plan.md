# Plan for rewrite_master.md

Paper B now has its own plan, `../paperB_incidence_categories/notes/plan.md` (extracted 2026-12-26). This file is kept as the historical log.

Source: copy of `rewrite_simplicial.md`. Background notes: `../notes/simplicial_vs_conical.md`, `../notes/terminology_map.md`.

## Ground rules (from yw)

- The definition of combinatorial stratification stays as it is.
- Prove everything combinatorially first, then link back to the topological/geometric view.
- The empty simplex is not a stratum.
- Drop the incidence interchange property, because monodromy is kept (as automorphisms).

## Stages

1. **Foundations** (done, see below). Standing conventions; monotonicity of strata along faces; paths with ascending/descending/stationary steps; path homotopy by stutter removal and face insertion; the path groupoid; a correspondence with the realization (closure, connectedness, frontier condition, edge-path groupoid = fundamental groupoid); exit paths descend only inside strata.
2. **Local structure.** Labelled link $\tau\mapsto S(\sigma\cup\tau)$ on $\operatorname{lk}\sigma$, hereditary by the lk-composition proposition; local separation as the splitting of its fibres into components; chains from $\sigma$ correspond to $\operatorname{sd}(\operatorname{lk}\sigma)$; homogeneity at a cell. Geometric link-back: open star $\cong\operatorname{int}\sigma\times C(\operatorname{lk}\sigma)$, axial/transverse split via $\operatorname{sd}(\partial\sigma)*\operatorname{sd}(\operatorname{lk}\sigma)$.
3. **Exit-path category.** Exit homotopy through exit paths; the category $F(K)[W^{-1}]$ ($W$ = inclusions inside a stratum); a straightening lemma (each class has a chain representative after moves inside strata); skeleton with $\operatorname{Aut}(S)=\pi_1(S)$. Replaces the transport section; fixes the example errors.
4. **Monodromy.** The recursion for $K_S$, $\Gamma_S=\pi_1(S)/K_S$, the EI quotient; crescent and mapping-cylinder examples; interchange property removed. Unproved claims marked as such.
5. **Abstract incidence structure.** Bounded acyclic / EI categories, coslice/slice/interval with polytope terminology; title and abstract.
6. **Bridge to topology** (later). Conically stratified realization, exit-path theorem, citations.

Suggested stop: after stage 3.

## Stage 1 log

- Added standing conventions (finite $K$, nonempty simplices, Alexandrov topology, notation $S(\sigma)$) and the lemma *Strata are monotone along faces*.
- Path: steps may be stationary (⊆), named ascending/descending/stationary; added concatenation and reverse.
- Path homotopy: two moves (stutter removal, face insertion), so backtracks $(\sigma,\tau,\sigma)\simeq(\sigma)$ cancel; new proposition *Path groupoid*.
- New subsection *Relation to the geometric realization*: closure and connectedness correspond in $|K|$, so a combinatorial stratification is a stratification of $|K|$ by connected unions of open simplices; theorem identifying $\Pi(A)$ with the edge-path groupoid of $\operatorname{sd}A$ and hence the fundamental groupoid (Spanier §3.6).
- New lemma *Exit paths descend only inside strata*.
- Open: the deformation retraction $|S|^\circ\simeq|\operatorname{sd}S|$ is stated with a TODO.
- Unrevised text after the marker comment before the link material.

## Stage 1 revision (yw: locally finite K, exit paths in own section, PDF every stage)

- $K$ locally finite (every vertex in finitely many simplices, equivalently every $U_\sigma$ finite); consequences listed in the conventions.
- $\dim S$ is now a supremum; the dimension lemma assumes $\dim S_\beta<\infty$.
- Antisymmetry of the frontier order reproved without dimension: alternating cofaces would give an infinite strictly increasing chain.
- Closure in $|K|$: uses that closed simplices form a locally finite family.
- New section 3 *Exit Paths* (definition, descent lemma, strictly increasing paths, existence).
- PDF: `rewrite_master.pdf`, 19 pages. Built without `pandoc-fignos`, which fails with pandoc 3.1 ("Cannot understand pandocversion"); rewrite3 has no figures.

## Section order going forward

2 Combinatorial stratification (+ paths, realization) · 3 Exit paths · 4 Local structure (stage 2) · 5 Exit-path category (stage 3) · 6 Monodromy · 7 Abstract incidence structure.

## Stage 2 log (local structure, Section 4)

- Section 4 *Local Structure*: kept links, lk-composition, sd, link decomposition, chain corollary.
- New: labelled link $\ell_\sigma(\tau)=S(\sigma\cup\tau)$; monotone; axial part $A_\sigma$ is a subcomplex; hereditary $(\ell_\sigma)_\tau=\ell_{\sigma\cup\tau}$.
- Local incidences $\Lambda_\sigma(T)$ = components of fibres; local separation; link partition with a partial order.
- Finding: the frontier condition does **not** pass to links in general (Example 4.12, needs non-homogeneous strata). Named the condition *link-regular*. Open: assume globally? implied by homogeneity?
- Proposition: chains from $\sigma$ to $T$ modulo moves correspond to $\Lambda_\sigma(T)$.
- Homogeneity at a simplex (axial sphere $A_\sigma$, transverse link $L_\sigma$, join condition).
- Geometric interpretation: conical chart $\operatorname{st}^\circ\sigma\cong\operatorname{int}\sigma\times C^\circ|\operatorname{lk}\sigma|$; axial/transverse remark; homogeneous case gives $\mathbb R^d\times C^\circ(L_\sigma)$.
- TODOs in file: link-regularity decision; transverse link independent of $\sigma$; stratum-preservation of last homeomorphism.
- PDF: 23 pages.

## Restructure (yw)

- Removed the separate *Exit Paths* section; its content now opens the subsection *Chains and local incidences*.
- Axial part (definition + subcomplex lemma, stated with $S(\sigma\cup\tau)$ instead of $\ell_\sigma$) and homogeneity now follow the link decomposition theorem in *Links and barycentric subdivision*.
- Current order: 2 Combinatorial stratification (2.1 realization) · 3 Local structure (links and sd [axial part, homogeneity] · labelled links · chains and local incidences [exit paths] · geometric interpretation) · then unrevised material.

## Local transport (yw: transport toward higher strata only; replaces homogeneity)

- Removed the homogeneity definition (sphere + join condition): it excluded branching and was not invariant under subdivision.
- New subsection 3.4 *Local transport*: restriction maps $r_{\sigma'\sigma}:\Lambda_{\sigma'}(T)\to\Lambda_\sigma(T)$, functoriality, image lemma; transport = restriction inside one stratum; local transport property (bijective, $T>S$ only), with the subdivided-line remark for $T=S$; example *segment ending inside a disk*; Example 3.14 fails transport along $va\subseteq vab$.
- Theorem 3.24: surjective transport implies link-regularity everywhere.
- Remark: transport along paths in $S$ gives bijections of local incidences; loops give monodromy permutations.
- Geometric remark now treats manifold + join splitting as optional assumptions.
- TODOs: transport passes to links; path-homotopy invariance of composite transport; relate $L$ to $\Lambda_\sigma(T)$.
- PDF: 24 pages.

## Homotopy transport (yw: transport must see homotopy, e.g. pinched tunnel)

- Fibres $F_\sigma(T)=\ell_\sigma^{-1}(T)$ as posets; restriction $\rho_{\sigma'\sigma}$ is an injective poset map onto $F_\sigma(T)_{>\alpha}$, $\alpha=\sigma'\setminus\sigma$.
- Local transport property now: $\rho$ is a homotopy equivalence (T > S only). Enough to check one-vertex steps. Quillen fiber lemma as a finite test.
- Examples: ball (passes), ball with pinched tunnel (fails: point vs $S^1$), segment in disk, Example 3.14.
- Corollary 3.26: axial decomposition up to homotopy, $F_\sigma(T)\simeq F_{\sigma_{\max}}(T)$.
- Theorem 3.28 (new, closes a TODO): local transport is hereditary to link stratifications, so deeper incidences need no extra condition.
- Remaining TODO here: homotopy invariance of composite transport along paths (monodromy).
- PDF: 26 pages.

## Geometric interpretation rewritten (yw: star chart is axial–transverse, not conical; R^d = local trivialization)

- 3.5.1 star = axial–transverse decomposition at a cell; corollary: conical chart iff sigma maximal in S (disk-vertex example).
- 3.5.2 definition of conically stratified (Lurie, Z arbitrary; classical Z = R^d); proposition: |K| is conically stratified via join splitting of sd K chains by label (proof sketch, TODO); manifold + join case gives R^d chart.
- 3.5.3 cone bundle: conical chart = local trivialization; tubular neighbourhood / normal bundle as vector-bundle case; Thom–Mather; transport = parallel transport, monodromy = holonomy; homotopy transport = fibration up to homotopy, cf. Quinn's homotopically stratified sets.
- TODOs: full gluing proof and identification of Y with transverse fibres; verify Lurie numbering.
- PDF: 27 pages.

## 3.5 restructured again (yw: axial–transverse decomposition is st = R^d x C(L))

- 3.5.1 open star as a cone (int sigma x C(lk sigma)), a simplex-level splitting; corollary: S fills only the vertex iff sigma maximal.
- 3.5.2 Definition: axial–transverse decomposition st(sigma) = Z_sigma x C(L_sigma), Z_sigma = S ∩ st(sigma) = int sigma x C(|A_sigma|) (= R^d for d-manifold strata), L_sigma stratified by strata > S; equivalent to |lk| = |A| * |L|. Proposition: T-stratum of L_sigma ≃ F_sigma(T); so Cor. 3.26 is its homotopy shadow.
- 3.5.3 existence via conical structure (Lurie sketch); TODO whether it holds on the whole open star.
- 3.5.4 cone bundle remark.
- PDF: 28 pages.

## Terminology (yw)

- Axial part A_sigma → **tangential link** lk^∥(σ) := lk_{closure S}(σ); new lemma: it equals {τ : S(σ∪τ)=S} (frontier + monotonicity), so the link in the closure stays in the stratum.
- Transverse link L_σ → **normal link** lk^⊥(σ); "transverse fibre" → normal fibre; Cor. "Axial decomposition up to homotopy" → "Normal fibres up to homotopy".
- "Axial–transverse decomposition" → **conical structure at a simplex** (described as a tangential–normal decomposition): |lk_K σ| ≅ |lk^∥ σ| * |lk^⊥ σ|.

## Improper stratum (yw: reverted the link-only ∅ change; ∅ ∈ K as improper stratum)

- K now includes ∅ (least element); {∅} is always a stratum, the **improper stratum** (dim −1), least in the frontier order. Nonempty simplices are called proper.
- Local finiteness: U_σ finite for proper σ. Realization: int ∅ = ∅; connectedness ↔ realization only for sets of proper simplices; path theorem for proper simplices (Π(K) itself is trivial through ∅; exit paths unaffected).
- sd K uses proper simplices. ℓ_σ defined on all of lk σ, ℓ_σ(∅)=S(σ), lk σ ≅ U_σ. Tangential link = {τ : S(σ∪τ)=S}.
- Link partition = improper stratum {∅} + components of fibres minus ∅: the link is stratified exactly like K. Local incidences only for T > S(σ). Λ_∅(T) is a single point (future initial object).
- PDF 28 pages.
- Paths consist of proper simplices only (yw); Π(K) ≅ fundamental groupoid of |K| again; exit paths only between proper strata; chains-prop needs σ proper.
- Notation (yw): 𝓢 partitions K∖{∅} (conventional); augmented 𝓢₊ = 𝓢 ⊔ {∅} (improper stratum), ℓ_σ takes values in 𝓢₊; link partition 𝓛_σ on lk σ∖{∅}, augmentation (𝓛_σ)₊; stage 5 will use 𝓢̂ = 𝓢 ⊔ {∅, 𝕌}.
- Closures contain ∅ (yw): conventions note that closure of a stratum is a union of pieces of 𝓢₊; monotone lemma, dimension lemma, locally-closed prop stated in 𝓢₊.
- yw: removed 'hypothesis in (2) is needed' remark; new Prop 'Stratifications as labellings' (order-preserving labelling with lifting property + connected fibres ⇔ stratification), notation S for stratified complex, labelled complex (L,f) and f_τ; ℓ_σ renamed S_σ (S_∅ = S); Labels-in-link lemma gains lifting property.
- yw: Connectedness is now a bullet of the stratification definition; Prop 'Stratifications as labellings' rewritten: S_f = components of fibres; (1) S_f stratification iff constant incidence along fibres; (2) connected fibres + lifting ⇒ stratification ≅ image; (3) every stratification arises.
- yw (2026-12-16): connectedness DROPPED from the stratification definition. Changes: labellings prop = (1) lifting ⇒ fibre partition is a stratification ≅ image, every stratification = S_S; (2) connected refinement π0 S_f stratification ⇔ constant incidence along fibres. New Cor "Labelled links are stratifications" (S_σ = link stratification). Λ_∅(T) = π0(T), L_∅ = π0 S; link-regular at ∅ ⇔ π0 S stratification; transport (surjective) ⇒ π0 S stratification. Realization prop: no connectedness; components of S ↔ components of |S|°. Stage 3/4 (π1(S), Γ_S, ∅ initial) should run on the connected refinement π0 S.
- yw: removed dimension definition + lemma; 'lifting property' → open labelling (up-set preserving onto image = open map in Alexandrov topology); 'constant incidence along fibres' replaced by Prop 'Coarsest stratified refinement' (joins of stratifications refining P are stratifications ⇒ coarsest P^♮ and connected P^c, universal property; link-regular ⇔ L_σ = S_σ^c; S^c = π0 S under transport). Note: unrevised part still uses dim S (lines ~1570).
- yw: label function is now 𝓢 (𝓢(σ) = stratum of σ), augmented 𝓢^+ (superscript), labelled link 𝓢_σ: lk σ → 𝓢^+, (𝓢_σ)_τ = 𝓢_{σ∪τ}, (𝓛_σ)^+. Also fixed 'path in S' to 'same component of S' in monodromy remark.
- yw: conventions define labellings 𝓢: K∖{∅}→𝓢^+ and 𝓢^+: K→𝓢^+ (𝓢^+(∅)=∅) by abuse of notation, with forward reference that they induce 𝓢 and 𝓢^+ (proved in 'Stratifications as labellings'); 𝓢^+(σ) used wherever σ∈K may be ∅ (monotone lemma, tangential link, labelled link 𝓢_σ(τ)=𝓢^+(σ∪τ), local incidences, restriction).
- yw: labelled link renamed 𝓢^+_σ (was 𝓢_σ); inverse/refinement written (𝓢^+_σ)^{-1}, (𝓢^+_σ)^c; 𝓢^+_∅ = 𝓢^+.
- yw: augmented labelling f^+: K → P^+ = P ⊔ {∅} (new least element), f^+(∅)=∅; augmented fibre partition 𝓢_f^+; 𝓢^+ = 𝓢_𝓢^+.
- yw: augmented labelling = order-preserving map on all of K (f^+(∅) automatically least in image); free augmentation adjoins new ∅; 𝓢^+ free, 𝓢^+_σ augmented but not free (∅ shares label with tangential link).
- yw: removed 'free augmentation' discussion; just augmented labelling (order-preserving on K) and augmentation f^+ of f.
- yw: labelled link back to 𝓢_σ, now defined only on proper link simplices: 𝓢_σ: lk σ∖{∅} → 𝓢^+, τ ↦ 𝓢(σ∪τ) (not an augmented labelling); 𝓢_∅ = 𝓢; labelled complex (L,f) uses f on L∖{∅}; fibres exclude ∅; transport remark for T=S reworded.
- yw: 'Chains realize local incidences' move (2) = insert/delete last simplex (equivalent to old replacement move).
- yw: 'realization is conically stratified' was false in general. Replaced by Lemma 'Cone on a join' + Theorem 'Conical structures give a conically stratified realization' (hyp: |lk σ| ≅ |lk^∥σ| * N_σ at every proper σ; charts = whole open stars; full proof) + Example (half-plane + tetrahedron fin at boundary vertex: homotopy transport holds, not conically stratified). TODO: PL criterion for h_σ; conical ⇒ transport.
- yw: conical structure now COMBINATORIAL (new §3.5 after Local transport): labelled PL iso lk σ ≅ lk^∥σ * N_σ (subdivisions, carriers, identity on lk^∥), N_σ = normal link; fin example moved there with PL proof; §3.6 geometric: Lemma cone on join, Prop realization st°σ ≅ Z_σ × C°(|N_σ|), normal links & fibres, Theorem conical structures ⇒ conically stratified.

# Revised plan (2026-12-17), replaces stages 3–6 above

## Status of the revised part

Section 2 (stratification, labellings, paths, realization) and Section 3 (links, labelled links, chains and local incidences, local transport, conical structure, geometry) are revised. Everything after "# Old" is unrevised.

## What the exit-path category is for

The target is a 1-category of incidences: objects are strata, a morphism S → T is "one way in which S lies at the boundary of T", automorphisms of S are allowed (monodromy), and there are no other cycles. The exit-path category is the *unreduced* version of this. It packages the local data of Section 3 into one object:

- **Local incidences become morphisms.** A chain from σ up to T is a morphism σ → τ; by "chains realize local incidences", chains from σ to T modulo moves = Λ_σ(T).
- **Transport becomes composition with isomorphisms.** Inclusions σ ⊆ σ' inside one stratum are inverted, so moving along S is an isomorphism, and composing an incidence at σ' with it gives the transported incidence at σ.
- **Monodromy becomes an action of automorphisms.** Aut(S) = π₁(S), and it acts on Hom(S,T) by precomposition; its action on the index set Λ is the monodromy permutation.
- **Holes are still in it.** Hom(S,T) is, for each local incidence, a π₁(T)-torsor (paths inside T to a base point), and Aut(S) contains all of π₁(S). Stage 4 removes exactly this.

We only need the homotopy 1-category. The ∞-categorical localization would also record the homotopy types of the fibres F_σ(T); transport already controls those, and the incidence structure uses only π₀.

## Stages

3. **Exit-path category (combinatorial).**
   - Ex(𝓢) := P[W⁻¹], the 1-categorical (Gabriel–Zisman) localization of the face poset P = K∖{∅} at W = {σ ⊆ σ' with 𝓢(σ) = 𝓢(σ')}.
   - Theorem: morphisms σ → τ are exit paths modulo exit homotopy (stutter removal, face insertion, and inverting W-steps).
   - Straightening lemma: every exit path ≃ (path inside 𝓢(σ)) · (strictly increasing chain) · (path inside 𝓢(τ)).
   - Properties: Hom(σ,τ) ≠ ∅ ⇒ 𝓢(σ) ≤ 𝓢(τ); every endomorphism is an automorphism (EI); Aut(σ) ≅ π₁(S,σ) (via Π(S) = fundamental groupoid).
   - Under local transport: Hom(S,T) ≅ ⨿_{X ∈ Λ_σ(T)} (π₁(T)-torsor), well defined because composite transport depends only on the homotopy class of the path (TODO from Sec. 3.4, prove first).
   - Skeleton on 𝓢^c (connected strata), base simplex per stratum; the improper stratum as initial object (Λ_∅(T) = one point for connected T).
4. **Incidence category (remove holes, keep separation).**
   - K_T ⊆ π₁(T): elements acting trivially on all incidences into and out of T (recursive definition from notes/simplicial_vs_conical.md §6); Γ_T = π₁(T)/K_T.
   - I(𝓢) := quotient of Ex(𝓢) by the K_T; Hom(S,T) collapses to Λ_σ(T) modulo the Γ-actions; EI, acyclic apart from automorphisms.
   - Examples: crescent (two incidences, trivial Γ), Möbius band / mapping cylinder (monodromy swaps incidences, Γ = ℤ/2), a stratum with a hole that does not affect incidences (K = π₁).
   - Old interchange property stays dropped.
5. **Abstract incidence structure.** Bound I(𝓢) by ∅ and 𝕌 (𝓢̂); intervals, coslice/slice; comparison with abstract polytopes (rank, diamond, flags) and Björner/Tamaki; title and abstract.
6. **Bridge to topology.** For conical structures: Ex(𝓢) ≃ homotopy category of Exit(|K|) (literature: localization of the face poset computes exit paths; cite after verifying); prove conical structure ⇒ homotopy transport (TODO in 3.5).

Suggested stop: after stage 3.

## Stage 3 log (2026-12-17): new Section 4 "Exit-Path Category"

- 4.1 Exit homotopy (moves through exit paths); Ex(𝓢) = P[W⁻¹] (Gabriel–Zisman); Thm: exit-homotopy classes compute the localization. Basic properties: Hom ≠ ∅ ⇒ ≤; inside a stratum Ex = Π(S), Aut = π₁(S); EI; down-sets localize.
- 4.2 Incidence functor Λ^T on P_{≤T}^op; under π₀-bijective transport it factors through Ex_{≤T}^op: transport along paths depends only on the class in Π(S) (closes the 3.4 TODO), monodromy = π₁(S)-action, inc(f) ∈ Λ_σ(T).
- 4.3 Lemmas: incidence moves; pushing a path into a higher stratum (needs π₀-surjective transport). Thm Straightening: f = ⟨(σ,τ')*β⟩. Cor: H_σ(T) = Hom(σ,T)/motion in T ≅ Λ_σ(T). Remark: π₁(T) acts transitively on fibres of inc; loops from a local incidence act trivially; exact stabilizer TODO (NOT a free torsor, corrected from the plan).
- 4.4 Skeleton on connected strata (𝓢^c = π₀𝓢 under transport); ∅ as initial object (Ex^+); Möbius band example (monodromy swaps the two sides of the core).
- PDF 37 pages.
- yw: §3.5 Lemma 'Join of labelled complexes' (order-preserving, links in joins, openness ⇒ stratification, tangential link = lk_A); Prop 'Conical structure is hereditary' (for link stratification 𝓢_σ: conical at σ∪τ ⇔ conical of 𝓢_σ at τ).

## Stage 4 log (2026-12-18): new Section 5 "Incidence Category"

- Assumes local transport and connected strata. Incidence set Φ(σ) = {*_S} ⊔ ⨿_{T>S} Λ_σ(T); Φ: Ex^op → FinSet functor (via Λ^T).
- I(𝓢) = Ex/≈ with f ≈ f' iff Φ(f) = Φ(f') (kernel of a functor ⇒ congruence, no open problem). Monodromy group Γ_σ = image of π₁(S,σ) in Sym Φ(σ) = π₁/K_σ.
- Thm: Hom ≠ ∅ iff ≤; EI; Aut_I(σ) = Γ_σ finite, base-point independent; Hom_I(σ,τ)/Aut(τ) ≅ Λ_σ(T) with monodromy action. Prop: skeleton is the frontier poset iff no local separation.
- Lemma: composition is restriction. Thm "Incidences out of a simplex": morphisms out of σ ↔ (𝓛_σ, ≼) over strata > S (coslice = incidence structure of the link).
- Examples: Möbius vs cylinder-with-tube (Γ_C = Z/2 vs 1), crescent (two morphisms p → Q, Γ = 1), collar (hole forgotten).
- Remark: notes' recursive kernel is finer; kept as alternative, TODO to decide.
- PDF 41 pages.

## Stage 5 log (2026-12-18)
- New Section 6 "Abstract Incidence Structure" before the not-yet-revised marker.
- 6.1 bounded incidence category Î(𝓢) (∅ initial, 𝕌 terminal, 𝓢̂ = 𝓢^+ ⊔ {𝕌}); cone stratification C𝓢 on CK = K*u; Prop "The universe is a cone point" (finite K): C𝓢 has transport, I(𝓢) full in I(C𝓢), unique morphism to 𝕌.
- 6.2 directed categories, underlying poset ⌊C⌋; ⌊Î⌋ = 𝓢̂.
- 6.3 Theorem "Coslices are links": ⌊σ/Î⌋ = Φ(σ) ⊔ {𝕌} with ≼ (pieces of lk_{>S}σ); Cor connected links.
- 6.4 Slices: Hom(σ_S,τ)/Γ_S, onto Λ/Γ_S, bijective if Γ_T = 1; examples sphere with meridian (digon), Möbius vs cylinder with tube.
- 6.5 Intervals = Fact(φ); to 𝕌 = coslice, from ∅ = slice; surjects onto down-set of coslice.
- 6.6 Comparison with polytopes (bounds, no grading, diamond via factorizations: cell attached to itself; subthin at boundary; strong connectedness not imposed); Prop regular PL cell complexes ⇒ face poset / face lattice; Cor trivial monodromy ⇒ bounded acyclic category; remark Kozlov, Tamaki (agreement expected, TODO).
- Title subtitle now "I. Incidence Categories of Stratified Simplicial Complexes" (series name kept); abstract rewritten; outline paragraph added at end of intro.
- PDF 47 pages.

## Stage 5 revision (2026-12-18, yw: "merge into previous, make a true abstract incidence category")
- Former Section 6 content (bounded Î, cone point, underlying poset, coslices, slices, intervals, regular cell complexes, trivial monodromy) merged into Section 5; Examples moved to the end of Section 5. "Directed" now = both-way morphisms are all isos (so EI).
- New Section 6 "Abstract Incidence Category": axioms (1) bounded, (2) directed, (3) locally finite coslices for proper objects, (4) separated by incidences (f determined by f^*: ⌊y/C⌋→⌊x/C⌋); Aut faithful on ⌊x/C⌋ hence finite. Theorem: Î(𝓢) satisfies them (f^* = Φ(f)). Realization theorem for finite acyclic case via nerve + sd, stratified by last object (proof sketch, TODO: details on sd). Every finite abstract polytope realized by its order complex. Conjecture: all finite abstract incidence categories realizable (wedge of circles carrying Aut). Comparison with polytopes (grading, diamond via Fact, strong connectedness as optional axioms), Related structures remark.
- conjecture environment added (header + definition.lua). PDF 50 pages.

## Old cleanup (2026-12-18)
- Deleted the whole "# Old" part and the two empty old top-level sections (backup /tmp/w/r3_backup34.md; full old text also in rewrite_simplicial.md).
- Superseded: strict-exit-path transport (by Ex = localization), interchange property + stratum-level exit-path category (dropped by yw; replaced by skeleton of Ex / I), mapping-cylinder example (= Möbius band, which is the mapping cylinder of the double cover), acyclicity prop (Ex basic properties), old "abstract incidence structure" def + poset comparison (Sec 6), commented-out locally conical defs (Sec 3.6).
- Salvaged: the triangulated crescent (strip {i,i+1,i+2}, crescent.py) as Example "A triangulated crescent" in Sec 5.
- PDF 43 pages.

## Transport levels (2026-12-18, yw)
- Local transport property is now HOMOLOGY (ρ iso on H_*(;Z)); variants π0-transport (r bijective) and homotopy transport (ρ homotopy eq). homotopy ⇒ local ⇒ π0.
- Sections 4–6 assume only π0-transport; Quinn comparison, cone bundle, homotopy conical structure stay homotopy. Names: homotopically stratified complex (homotopy), homologically stratified complex (homology); π0-level name pending yw.
- New example "Homology does not see homotopy" (cone on acyclic Poincaré spine + edge). Hereditary theorem holds at all three levels. PDF 45 pages.

# Plan (2026-12-19): algorithm + decorated incidence category (yw: "plan first ... no higher monodromy")

## Stage 7: Constructing branch- and homology-stratified complexes (new Section 4, after Local Structure)
1. Problem. Input: finite K and an initial labelling f (marked subcomplexes etc.). Output: a refinement with the π0- or homology transport property. Trivial solutions (one stratum; singletons) show existence; the goal is a coarse one.
2. Local tests. Only one-vertex steps σ ⊂ σ' need checking (two-out-of-three). π0 test: components of fibres in a finite link (union-find). Homology test: ρ_* over Z by Smith normal form, or the homological Quillen test (acyclic subposets). Cost per simplex bounded by the size of its link.
3. Refinement operator. Split each stratum by the equivalence generated by passing steps, then take the coarsest stratified refinement (♮, already proved). Iterate until stable. Theorem: terminates for finite K; output has the required transport property; refines f.
4. Canonicity. Which splits are forced? Try to prove that a coarsest branch-stratified refinement exists (π0 level); for homology give a proof or a counterexample (order dependence when a higher stratum is split). State what is proved, conjecture the rest.
5. Decidability remark. Homotopy level undecidable in general (fibres can be arbitrary 2-complexes once dim K ≥ 3); homology is exact by linear algebra; for dim K ≤ 2 homology and homotopy agree on fibres (graphs).
6. Examples worked through the loop: segment ending in a disk (π0 splits the endpoints), pinched ball (π0 passes, homology splits p), 2D and 3D crescent, Möbius. Pseudocode.

## Stage 8: Decorated (orientable) incidence category (new section after Abstract Incidence Category)
1. Branch homology. Under homology transport, each local incidence X carries H_*(X; Z); restriction maps give a functor D on morphisms with precomposition. Decorated incidence set Φ^H(σ) = branches with their homology; I^H = Ex / ker Φ^H; comparison functor I^H → I; Γ^H ⊇ Γ.
2. Cellular axiom: every branch is a homology ball or homology sphere (ball = boundary-type, sphere = interior-type, with dimension). Then D reduces to type, dimension and an orientation character ±1, and Γ^H stays finite. Every stratification can be refined to a cellular one (singletons are cellular); pinched ball and torus cone are not cellular until refined.
3. Examples: interior vs boundary point (now distinguished); pinched ball / 3D crescent (non-cellular; repaired by one extra stratum); circle stratum with twisted normal circle (orientation character -1 while plain Γ is trivial); Möbius core.
4. Abstract decorated incidence category: axioms = plain axioms + decoration functor + separation including the decoration; theorem that I^H satisfies them; realization conjecture updated. Polytopes / regular CW: all branches balls, trivial characters.
5. Grading and diamond from branch dimensions: try to define rank and prove a diamond statement in the cellular, manifold-like case; otherwise conjecture.
6. Remark: no higher monodromy. Decoration is π1-level; global twisting (Euler class, e.g. CP^1 in CP^2 vs S^2 x D^2) is invisible and deliberately excluded; it lives in spectral-sequence differentials. Coefficients: Z with cellular axiom (finite Γ) vs F_2 (loses orientation).
7. Title: this section is where "Orientable" in the series title gets its meaning.

## Stage 9 (unchanged): bridge to topology (homotopy level, Quinn, conically stratified).

# Split plan (2026-12-19, yw: "plan the split"; replaces the old series framing)

## Paper A: branch- and homology-stratified simplicial complexes (~30 pp)
1. Introduction: per-pair-of-strata conditions at the π0 / homology / homotopy levels; position against Rourke–Sanderson h-stratifications, Nanda and Asai–Shah canonical stratifications (whole-link local homology, dimension-graded), Quinn/Friedman holinks (per pair, homotopy).
2. Combinatorial stratification = current Sec 2 (definition, labellings, refinements ♮/c, paths, realization).
3. Links and branches = current 3.1–3.2 plus the first part of 3.3 (fibres, local incidences = branches, link partition, link-regularity).
4. Transport = current 3.4: three levels, examples (segment, pinched ball, homology ≠ homotopy, fin), link-regularity, hereditary; homotopy/homology conical structure; names branch-/homologically/homotopically stratified complex.
5. Conical structures and the realization = current 3.5–3.6 (bridge to conically stratified spaces, Quinn).
6. Construction (new, stage 7): local tests, refinement loop with termination, canonicity (coarsest branch-stratified refinement; compare Asai–Shah Rem 4.3), comparison with R–S intrinsic stratification (pinched ball test), decidability, worked examples, pseudocode.

## Paper B: incidence categories of stratified complexes (~40 pp)
1. Introduction (incidence structure beyond posets; abstract polytopes).
2. Preliminaries from Paper A, stated without proofs.
3. Exit paths and the exit-path category = second part of current 3.3 (exit paths, chains realize local incidences, descent lemma) + current Sec 4 (localization, transport as functor, monodromy, straightening, skeleton).
4. Incidence category = current Sec 5 (incl. bounded, coslices, slices, intervals, regular cell complexes, examples).
5. Abstract incidence category = current Sec 6.
6. Decorated (orientable) incidence category (new, stage 8; no higher monodromy).
7. Outlook: comparison with topological exit paths, general realization.

## Steps
1. Create paperA.md and paperB.md in paper_archive/split/ by cutting rewrite_master.md (kept unchanged as the master copy until both build).
2. Fix cross-references ("the section on ...") and the moved monodromy remark / chains material.
3. Write Paper A intro + Section 6 (algorithm). 4. Write Paper B intro + preliminaries + Section 6 (decorated). 5. Build both PDFs after each step.
Open: titles; author block unchanged.

## Split done (2026-12-19)
- paperA.md / paperA.pdf (26 pp): "Branch- and Homology-Stratified Simplicial Complexes": new abstract + intro (positioning vs Rourke–Sanderson, Nanda, Asai–Shah, Quinn), master Sec 2, Sec 3 without 3.3, placeholder Sec 4 "Construction" (stage 7 TODO).
- paperB.md / paperB.pdf (22 pp): "Incidence Categories of Stratified Simplicial Complexes": new abstract, master intro (abstract polytopes) with new outline, new Sec 2 Preliminaries (recalls A results by the names B cites), Sec 3 Exit-Path Category with master 3.3 as "Exit paths and chains", Sec 4 Incidence Category, Sec 5 Abstract, placeholder Sec 6 Decorated (stage 8 TODO), Sec 7 Further directions.
- Cross-references to the other paper say "the companion paper" / [A]. rewrite_master.md left unchanged as master copy.

# Remaining stages, reorganized (2026-12-19)
Older stage numbers (5-9) are superseded by this list.

## Paper A (paperA.md)
- A1. Construction section (was stage 7): problem, local tests, refinement loop + termination, decidability, examples, pseudocode.
- A2. Canonicity: existence/uniqueness of the coarsest branch-stratified (and homology-stratified) refinement; comparison with Asai–Shah Rem. 4.3 and the Rourke–Sanderson intrinsic stratification (pinched ball test). Needs a close reading of those papers first.
- A3. Conical structure => homotopy transport (TODO in Sec 3.5), and a PL criterion for conical structures.
- A4. Proof hygiene: the two deformation-retraction citations (Sec 2.4, Sec 3.6); verify Lurie A.5 numbering; add a proper bibliography (paperA.bib) instead of inline citations.
- A5. Final pass: intro/abstract after A1-A2, examples figure list.

## Paper B (paperB.md)
- B1. Decorated incidence category section (was stage 8): branch homology functor, I^H, cellular axiom, orientation characters, examples, abstract decorated axioms, no higher monodromy remark.
- B2. Incidence-category loose ends: stabilizer of the pi_1 action on Ex(sigma,tau); exact Hom_I; Phi-kernel vs recursive kernel (decide, then delete the remark or keep it); concrete Möbius triangulation.
- B3. Realization: write the acyclic proof on K = sd N (or prove subdivision invariance of local incidences and transport); attempt the nontrivial-automorphism case or keep the conjecture.
- B4. Structure questions: Tamaki face-category comparison; is Fact(phi) determined by the incidence category of a link; flags vs top simplices.
- B5. Bridge to topology (was stage 6/9): combinatorial Ex vs Lurie's exit-path category under conical structures; possibly a separate short paper.
- B6. Proof hygiene and bibliography (paperB.bib), final pass of intro/abstract.

## Suggested order
A1 -> A2 (A is a prerequisite for B) -> B1 -> B2 -> B3 -> A3/A4/B4/B6 -> B5 last.

## A1 done (2026-12-19)
- Sec 4 Construction written for a general transport class E: bad simplices B(S); local tests (pi0 union-find, homology SNF / Quillen; homotopy undecidable via K=u*(A u {v,vw}) and contractibility); Lemma "Splitting is local below" (P'^natural keeps strata not <= S; proof via singletons in closure of S); top-down algorithm with settled strata, pseudocode; Theorem: terminates in <= 2|K| passes, output refines P with local E-transport (hence link-regular, hereditary). Splitting rule B(S) vs rest is a choice; canonicity left to A2. Examples: segment in disk (continued), pinched tunnel (continued). PDF 25 pp.

## A2 done (2026-12-19)
- Sec 4.5 Canonicity: Lemma (X^nat ∧ Y)^nat = (X ∧ Y)^nat; Theorem: algorithm output independent of processing order (Newman's lemma; eligible strata incomparable, splitting local below), defines the E-refinement P^E; P^E = P if already E-stratified. Forced splits (relative to fixed upper strata) discussed; grouping is a choice. Remark (open question): existence of a coarsest E-stratified refinement and whether it equals P^E.
- Sec 4.6 Comparison with intrinsic stratifications: construction is relative (trivial partition is fixed); combine with local-homology initial partition; pinched ball: canonical stratification separates p (H_2(X,X-p)=Z), agrees with homology level, not branch level.
- A2 addendum (2026-12-19): Prop "Bad pairs must be separated": at frontier (surjective) and branch (bijective) levels, every refinement with the property separates every bad pair (upper splitting never repairs). Example "A segment ending inside a ball": at homology/homotopy levels a half-disk membrane W repairs the endpoint failure while keeping S whole, so no coarsest homology/homotopy refinement exists. Open question now only: grouping at frontier/branch levels.
- 2026-12-19 (yw): Sec 4.1 generalized: Prop "Cracks are closed" (right cancellation => B(S) down-closed in S, {B(S), S\B(S)} frontier with B<S\B; fails for surjections); Def "Strata types" Theta (singletons, closed under joins, local) with P^Theta; examples natural / connected; algorithm, lemmas, theorems now parametrized by Theta; Remark "Homology-manifold strata" (not a strata type; alternate with a separate top-down local-homology refinement).
- 2026-12-19 (yw): "strata type" replaced by "refinement method" Psi (refining, stable, local below; absorbing for canonicity); Prop: natural and c are absorbing refinement methods (absorbs old splitting lemma + iterated refinement lemma). Construction thm needs 1-3; canonicity needs absorbing.

## A2 addendum 2 (2026-12-19)
- Psi = natural: coarsest frontier/branch refinement fails (Example "Regrouping a vertex": triangles uab, ucd at u + edge bc, S = {u,a,ua}; also arc in disk). Mechanism: a vertex alone in a stratum carries no transport condition.
- Psi = c: Conjecture "Coarsest connected refinements" (P^{c,E} coarsest at frontier/branch levels); 1200 random trials, no counterexample. Code in experiments/.
- 2026-12-19 (yw comment): Example "A segment ending inside a ball" removed as wrong. Rays of L in T' break the frontier condition (they are faces of W triangles); in W the membrane's free edge is bad (two sides of W merge). Any one-sided membrane at u needs such a free edge. Homology/homotopy level: forcing of bad pairs and existence of coarsest refinements now OPEN.

## A2 addendum (2026-12-20, later)
- Homotopy-level "bad pairs must be separated": rigorous proof (induction C(U), double mapping cylinder, Quillen A, Theorem B).
- Homology level resolved negatively: Example "An acyclic fibre with monodromy" (Figure 1), checked by computer; no coarsest refinement there in general.
- Lemma "Badness rises" merged, hypothesis "Q separates the bad pairs of S".
- Prop "Bad pairs without monodromy, homology level" + detection by spanning-forest monodromy test.
- Code: stratify/ (documented library: refine(), exact Z homology, monodromy_report()).
- A5 done: abstract (3 sentences, claims only), intro paragraphs on Section 4.
- A3 done: Theorem "Conical structures give local homotopy transport" in Sec 3.6 (Lemma "Small stars"; conical structure at sigma alone suffices). Optional TODO kept: criterion for conical structures via restriction maps.
