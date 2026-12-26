# Plan for paperB.md

*Incidence Categories of Stratified Simplicial Complexes.* Extracted on 2026-12-26 from `../../drafts/plan.md`, which stays as the historical log of the joint rewrite. Items marked **[new]** are not in the old plan; they come from comparing `paperB.md` with the finished Paper A.

Background: `simplicial_vs_conical.md` (§6: a plain category that keeps separation and forgets holes) and `terminology_map.md`, both in the project's `notes/` folder, not in this repository.

## Goal

A 1-category of incidences for a stratified complex. Objects are strata, and a morphism $S\to T$ is one way in which $S$ lies at the boundary of $T$. Automorphisms of $S$ are allowed (monodromy); there are no other cycles. It is built in steps:

1. **Exit-path category** $\operatorname{Ex}(\mathcal S)=P[W^{-1}]$, the unreduced version. Local incidences become morphisms, transport becomes composition with isomorphisms, and monodromy becomes an action of $\operatorname{Aut}(S)=\pi_1(S)$. The holes of the strata are still in it.
2. **Incidence category** $\mathcal I(\mathcal S)$: forget the holes, keep the separation and the monodromy that acts on it.
3. **Abstract incidence category**: axioms only, in the way abstract polytopes are defined.
4. **Decorated incidence category**: also record the homology of each local incidence.

The homotopy 1-category is enough. The ∞-category would also record the homotopy types of the fibres, which transport already controls.

## Decisions already made (yw)

- Paper A = stratified complexes, local transport and the construction algorithm. Paper B = incidence categories (plain, abstract, decorated). The framing as a series with the 2023 papers is dropped.
- Prove everything combinatorially first, then link back to topology.
- The incidence interchange property is dropped, because monodromy is kept as automorphisms.
- No higher monodromy.
- $\varnothing\in K$, and $\{\varnothing\}$ is the improper stratum. $\mathcal S$ partitions the proper simplices, $\mathcal S^+=\mathcal S\sqcup\{\varnothing\}$, $\widehat{\mathcal S}=\mathcal S\sqcup\{\varnothing,\mathbb U\}$.
- Strata need not be connected in the definition; under local branch transport one passes to $\pi_0\mathcal S$.
- "Abstract" means axioms only. The bounded category, coslices, slices and intervals therefore belong to the incidence category section, not to the abstract one.
- Paper B keeps "local incidence" and $\Lambda_\sigma(T)=\pi_0F_\sigma(T)$ (Paper A says "branch"), and writes $r$ for the induced map on components. The link partition is $\pi_0\mathcal S_\sigma$ in both papers.
- Only local branch transport is assumed, except in the decorated section, which needs homology transport.

## Sections and status

| Section of paperB.md | Content | Status |
|---|---|---|
| 1 Introduction | abstract polytopes, incidence beyond posets, outline | drafted; final pass in B6 |
| 2 Preliminaries | results of Paper A, stated without proofs | updated to the finished Paper A (B0) |
| 3 Exit-Path Category | exit paths and chains, localization, incidence functor $\Lambda^T$, straightening, skeleton, Möbius band | written; one gap (B2.1) |
| 4 Incidence Category | $\mathcal I=\operatorname{Ex}/\ker\Phi$, monodromy groups $\Gamma_\sigma$, composition and links, bounded category, coslices, slices, intervals, regular cell complexes, examples | written; loose ends in B2 |
| 5 Abstract Incidence Category | axioms, $\widehat{\mathcal I}(\mathcal S)$ satisfies them, acyclic realization, comparison with polytopes | written; realization proof is a sketch (B3) |
| 6 Decorated Incidence Category | | **not written** (B1) |
| 7 Further Directions | topological exit paths, general realization | short; depends on B3 and B5 |

Main results so far: exit-homotopy classes compute the localization; monodromy is a well-defined $\pi_1(S)$-action; straightening; structure of the incidence category; coslices are links; regular cell complexes give the face poset; every $\widehat{\mathcal I}(\mathcal S)$ satisfies the axioms; every finite abstract polytope is realized by its order complex.

## Remaining stages

### B0. Bring the draft in line with the finished Paper A [new] (done 2026-12-26)

- Paper A's title and the names of the cited results are current.
- Section 2 recalls all four levels (frontier, branch, homology, homotopy) in the forms of A's "Reduction to whole strata". Only the homology level is tested on chains of strata; the others are tested one stratum at a time.
- "The universe is a cone point", item 2: the homology level is now proved, by contracting the fibre over any chain of strata containing $\mathbb U$ to $\{u\}$.
- Section 7 no longer cites A for conical structures; it uses A's "Local homotopy links are fibres" instead.
- "Composition is restriction": the proof named the wrong target stratum ($T$ instead of $R$).
- Wording: duplication removal, neighborhood, no mention of "the earlier draft".

### B1. Decorated incidence category (Section 6; was stage 8)

1. **Branch homology.** Under homology transport each local incidence $X$ carries $H_*(X;\mathbb Z)$, and restriction makes this a functor $D$ on morphisms by precomposition. The decorated incidence set $\Phi^H(\sigma)$ is the set of local incidences with their homology. Put $\mathcal I^H=\operatorname{Ex}/\ker\Phi^H$, with a comparison functor $\mathcal I^H\to\mathcal I$; the group $\Gamma^H$ maps onto $\Gamma$.
2. **Cellular axiom.** Every local incidence is a homology ball (boundary type) or a homology sphere (interior type), with a dimension. Then $D$ reduces to type, dimension and an orientation character $\pm1$, and $\Gamma^H$ stays finite. Every stratification can be refined to a cellular one, since singletons are cellular. The pinched ball and the cone on a torus are not cellular until refined.
3. **Examples.** Interior against boundary point (now distinguished); pinched ball and 3D crescent (not cellular, repaired by one extra stratum); a circle stratum with twisted normal circle (orientation character $-1$ although $\Gamma$ is trivial); the Möbius core.
4. **Abstract version.** The plain axioms, a decoration functor, and separation including the decoration. Prove that $\mathcal I^H$ satisfies them; update the realization conjecture.
5. **Grading and diamond.** Try to define rank from the dimensions of local incidences and prove a diamond statement in the cellular, manifold-like case; otherwise state a conjecture.
6. **Remark on what is left out.** The decoration is $\pi_1$-level. Global twisting (Euler class, such as $\mathbb{CP}^1\subset\mathbb{CP}^2$ against $S^2\times D^2$) is invisible and deliberately excluded. Coefficients: $\mathbb Z$ with the cellular axiom keeps $\Gamma^H$ finite; $\mathbb F_2$ loses orientation.

Related question from yw: cusps such as the pinched ball or the 3D crescent should be invalid even abstractly. The cellular axiom is the current candidate for expressing this.

### B2. Loose ends in the incidence category (Sections 3 and 4)

1. Determine the stabilizer of the $\pi_1(T)$-action on $\operatorname{Ex}(\sigma,\tau)$. The action is transitive on each fibre of $\operatorname{inc}$, but not free. Expected stabilizer: the image of $\pi_1$ of the local incidence.
2. Describe $\operatorname{Hom}_{\mathcal I}(\sigma,\tau)$ exactly, through the stabilizers of $\operatorname{Aut}(\tau)$.
3. **Decision for yw:** the kernel of $\Phi$ (current text: canonical, finite) or the finer recursive kernel of the notes (remark "A finer quotient"). Then drop or keep the remark. **[new]** Recommended: the recursive quotient, assuming homology transport and the loop condition. `incidence_category.md` shows that the kernel of $\Phi$ loses the correspondence between chains of morphisms and nested chains of simplices, and that the recursive quotient is a finite category, keeps that correspondence, and makes the part above $\sigma$ the incidence category of its link. Homology transport alone is not enough; both conditions are computable, and Paper A's algorithm still gives the coarsest connected refinement.
4. Write the Möbius example with a concrete triangulation, as was done for the crescent.

### B3. Realization (Section 5)

1. Complete the acyclic proof: write it on the simplices of $K=\operatorname{sd}N$, or prove that local incidences and transport are invariant under barycentric subdivision.
2. Nontrivial automorphisms: attempt a construction by induction from the maximal objects downwards, attaching to each stratum a bundle of its normal links over a wedge of circles. Axiom 4 should be what makes the monodromy equal to $\operatorname{Aut}(x)$. Decide whether more axioms are needed; otherwise keep the conjecture. **[new]** `incidence_category.md`, Theorem 13, gives a direct construction for finite categories; only the subdivision step is left.

### B4. Structure questions (Section 5)

1. Verify the expected agreement with Tamaki's face category.
2. Is $\operatorname{Fact}(\varphi)$ determined by the incidence category of a link (a coslice of a coslice is a coslice, as $(\mathcal S_\sigma)_\tau=\mathcal S_{\sigma\cup\tau}$)?
3. Flags as maximal chains of nondegenerate composable morphisms, and their relation to the top simplices of $\operatorname{sd}K$.

### B5. Bridge to topology (Section 7; was stage 6, later 9)

Compare $\operatorname{Ex}(\mathcal S)$ with the homotopy category of Lurie's exit-path category under conical structures. Possibly a separate short paper. **[new]** The conical material is no longer in Paper A, so B5 has to bring its own or restrict to a statement of expectation.

### B6. Proof hygiene and final pass

1. Create `paperB.bib` and replace the inline citations.
2. **[new]** Use numbered cross-references (`\ref` labels, as in Paper A) instead of "the theorem on ...".
3. Resolve or delete the remaining TODO comments. All of them are covered by B1–B4.
4. Final pass over introduction and abstract; settle the title.

## Order

B0 → B1 → B2 → B3 → B4 and B6 → B5 last. The old plan had B1 → B2 → B3 → B4/B6 → B5, after Paper A. B0 went first because B1 builds on homology transport, whose definition changed. Next: B1.

## Where the old plan's parts went

| `../../drafts/plan.md` | here |
|---|---|
| "What the exit-path category is for", stages 3–5 (2026-12-17) | Goal; Sections and status |
| Logs of stages 3, 4, 5 and the stage 5 revision | Sections and status; open points in B2–B4 |
| Stage 8, decorated incidence category | B1 |
| Stages 6 and 9, bridge to topology | B5 |
| Split plan, Paper B | Sections and status |
| Remaining stages, B1–B6 | B1–B6, same numbers |
| Stages 1, 2, 7 and A1–A5 | Paper A, not carried over |

Section numbers in the old logs refer to `rewrite_master.md`: its Sections 4, 5, 6 are Sections 3, 4, 5 of `paperB.md`.
