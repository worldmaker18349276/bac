# Paper A: coherence and structure review (2026-12-20)

Graph: [paperA_dependency_graph.png](paperA_dependency_graph.png) (also .pdf, .dot). Arrow A → B means B uses A. Grey marks items that no later proof uses. Yellow marks items that are misplaced, have the wrong environment type, or are defined inline.

**Status: all items applied to paperA.md on 2026-12-20 (backup /tmp/w/A_backup74_preapply.md, not persistent).**

Severity: **[bug]** is a wrong or stale statement or reference. **[type]** means the choice of theorem, proposition, lemma or corollary is off. **[orphan]** means nothing uses the item. **[order]** means something is used before it is defined, or sits in the wrong place. **[flow]** means redundancy or wording. Nothing has been changed in paperA.md yet.

## Global

- **[bug] Stale reference.** The proof of Prop "Normal links and fibres" (§3.5) cites "the theorem on combinatorial and topological path classes" for the deformation retraction. The retraction is now in Prop "Locally closed sets in the realization".
- **[bug] Typo.** The proof of Prop "Bad pairs must be separated, frontier level" says "the image of $\rho$". It should say $r$.
- **[flow] Mixed spelling.** The paper mixes neighborhood (11) with neighbourhood (8), barycenter (5) with barycentre (3), and fibre with fiber (2, both in "Quillen's fiber lemma"). Pick one spelling of each.
- **[flow] "Strata may be anything" repeated.** The point that no condition is placed on the strata themselves, and that connectedness is not required, appears five times: the §2 intro, the paragraph after Def 2.1, the paragraph after Prop "Coarsest stratified refinement", the paragraph after Thm link-regularity, and the start of §4.3. Keep one full statement in §2.1 and shorter pointers elsewhere.
- **[flow] Geometric picture repeated.** "Homotopy transport = bundle of normal fibres up to homotopy / Quinn's holink fibration" appears three times: after Prop "Normal fibres", after Prop hconical, and in §3.5.3. Merge them into one place.
- **[flow] Section and subsection.** Some cross-references say "section" when they mean a subsection: "the next section" in §2.3, "the example of the previous section" in §3.5, and "the examples of the last section" in the Conclusions.

## §1 Introduction

- This section is fine after the rewrite. One point: the organisation paragraph says that Section 3 "interprets them in the realization". That matches §3.5, so no change is needed.

## §2 intro and §2.1 Definition and conventions

- **[order] Definition before conventions.** Def 2.1 uses $\overline{S_j}$ and $K\setminus\{\varnothing\}$ before the conventions paragraph defines the Alexandrov topology, closure and the empty simplex. Move the "Throughout, $K$ is locally finite…" paragraph and the local-finiteness paragraph before Def 2.1.
- **[flow] Frontier order not spelled out.** Def 2.1 says "The induced relation $S_i\le S_j$" without saying what it is. Write "$S_i\le S_j$ if $S_i\subseteq\overline{S_j}$".
- **[flow] Stray phrase.** The conventions say "equivalently, for $A\subseteq K$, $U_\sigma=\ldots$". Here "for $A\subseteq K$" belongs to the closure formula.
- **[order] Preview paragraph.** The paragraph after Def 2.1 uses $\pi_0\mathcal S$, $\mathcal S^c$ and "the local frontier property" before any of them is defined. Shorten it to the idea and leave the details to the place where each is defined.
- **[type] Prop "Locally closed".** The title should be "Strata are locally closed". The type is fine, since it is used in §2.4 and in Prop "♮ and c are refinement methods".
- Rem "Infinite chains" is fine as an aside.

## §2.2 Stratifications as labellings

- **[order] Notation before the term.** Def "Label functions" uses the word "labellings" before the paragraph that defines a labelling. It is also notation rather than a definition.
  - Suggested order: Lemma monotone, then the definition of labelling and fibre partition, then Def open labelling, then Prop "Stratifications as labellings", then one sentence saying that $\mathcal S$ also denotes its own label map.
  - This removes the two "as announced / so the abuse of notation loses nothing" paragraphs.
- **[flow] "Augmented labelling".** The general augmented labelling $f^+:K\to P$ (with any least value) is defined but never used. Only the augmentation of $f$ is used, so drop the general notion.
- **[flow] Unused notation.** $f^\natural$ and $f^c$ are defined in the paragraph after Prop "Coarsest stratified refinement" but never used. Drop them.
- **[order] Labelled complex defined twice.** "Labelled complex / labelled link" is defined in running text at the end of §2.2 and again as Def "Labelled link" in §3.2. Keep one, preferably in §3.2 with the general $(L,f)$ form.
- **[flow] Claim to check.** The paragraph after the monotone lemma says "This is the only way in which the frontier condition will be used in the local constructions later." That is not quite true, because the openness of $\mathcal S_\sigma$ (Lemma "Labels in the link"(3)) also uses it. Drop the sentence.
- **[type] Prop "Coarsest stratified refinement".** The type is fine. Item (3) is used nowhere, so drop it.

## §2.3 Paths and path homotopy

- **[flow] Undefined symbol.** The proof of Prop "Connected ⇒ path-connected" uses $\sigma$ without introducing it. Write "for $\sigma\in S$, every $\tau\in U_\sigma\cap S$…".
- **[order] Misplaced sentence.** "Paths avoid $\varnothing$ by definition; otherwise … Π(K) would be trivial" sits at the end of §2.4. It belongs right after Def "Path".
- Everything else here is fine now.

## §2.4 Relation to the geometric realization

- **[type] Theorem should be a proposition.** "Combinatorial and topological path classes" is a restatement of Spanier's edge-path theorem with a two-line proof, and no later proof uses it. Make it a Proposition.
- **[bug] Dangling reference.** The closing sentence "This theorem is what justifies…" now follows Prop "Locally closed sets in the realization", so "this theorem" points to the wrong item. Move the sentence or delete it.
- **[bug] Proved but not stated.** The proof of Prop "Locally closed sets in the realization" ends with "$|\operatorname{sd}A'|\subseteq|\operatorname{sd}A|$ is a homotopy equivalence iff $|A'|^\circ\subseteq|A|^\circ$ is". §3.5 uses this, but the statement does not contain it. Add it to the statement.

## §3.1 Links and barycentric subdivision

- **[type] Prop "Link is a simplicial complex".** It is trivial and nothing cites it. Fold it into one sentence after the definition.
- **[type] / [orphan] Thm "Link decomposition in sd".** This is a standard fact (Kozlov). It is used only by Cor "Strictly increasing paths" and by one comment in §3.5. Make it a Proposition, or a remark with a citation.
- **[orphan] Cor "Strictly increasing paths in the link".** Nothing uses it. It also sits after the tangential-link material, which interrupts the flow. Delete it, or move it next to the link decomposition.
- **[order] Tangential link in the wrong subsection.** Def "Tangential link" and its lemma involve strata, so they belong in §3.2 "Labelled links", after Def "Labelled link". That would leave §3.1 purely about simplicial links.
- **[flow] Repeated paragraphs.** The two paragraphs after the tangential lemma repeat each other. The fact that $\operatorname{lk}^\parallel=\{\varnothing\}$ at a maximal simplex is said again in §3.4 (twice) and in Cor "Open star of a maximal simplex".

## §3.2 Labelled links

- **[flow] Typo.** In "the strata of $S$ are connected", the $S$ should be $\mathcal S$.
- **[order] Forward references.** The paragraph after Def "Labelled link" uses "link partition" and $\mathcal S_\sigma^c$ before they are defined.
- **[flow] Awkward wording.** Def "Branches and local separation" says "The fibre of T at σ is the set F_σ(T) below, and a branch … of the fibre F_σ(T)=…". Define the fibre first and the branch second. "Locally separated" is never used again, so drop it. $(\pi_0\mathcal S_\sigma)^+$ is also unused.
- **[type] Link-regular defined inline.** "Link-regular" is a key notion, used in a main theorem and in Prop bp-branch, but it is defined in running text after the example. Make it a Definition.
- The four items Lemma "Labels in the link", Cor "Labelled links are stratifications", Prop "Labelled links are hereditary" and Ex "The frontier condition does not pass to links" are well chosen and typed correctly. Prop "hereditary" could be a Lemma, since its proof is one line.

## §3.3 Local transport

- **[flow] Paper B language.** The opening says "Local incidences can be compared…". Replace it with "branches" or "fibres".
- **[flow] Four levels described twice.** The opening paragraph describes the four levels, and so does the paragraph after Def "Transport classes". The comment "homology is the computable level" also appears twice. Cut the opening down to motivation.
- **[type] Main notions defined inline.** The four named properties are introduced as a list in running text. So are "$\mathcal E$-stratified", "branch-stratified complex" and "homologically/homotopically stratified complex". These are the paper's main notions, so put them in Def "Transport classes" or a definition right after it.
- **[bug] Names defined twice.** "Homologically / homotopically stratified complex" is defined both in §3.3 (with "see the section on conical structures") and in §3.4 after Prop hconical. Keep one.
- **[flow] Imprecise "cone".** The paragraph "The condition concerns only strata strictly above S…" says that the tangential link "is a cone and hence contractible". It is the poset with least element $\varnothing$ that is contractible, not the complex.
- **[flow] Unnecessary sentence.** "Together, $\pi_0r$ and the restricted maps carry the same information as $r$" in Def "Restriction" can go.
- **[bug] Proof of Thm link-regularity.**
  - $\sigma$ is never introduced, so add "Let $\sigma\in K$".
  - "By the lemma" should say which item: Lemma "Properties of restriction"(3).
- **[orphan] Rem "Transport along a stratum and monodromy".** No proof uses it. It is fine as motivation for §4.2, but say that there.
- The two main theorems (link-regularity, hereditary) are correctly typed as Theorems.

## §3.4 Conical structure

- **[order] / [type] Prop "Normal fibres".**
  - It is about transport, not conical structures, and its proof is "apply the definition".
  - Move it to the end of §3.3 as a Corollary of Def "Transport classes", or make it a remark.
  - Its only uses are two commentary paragraphs.
- **[orphan] Lemma "Join of labelled complexes".** Its four parts are used by no proof. Thm "Conical structures give local homotopy transport" uses the join's labelling and links implicitly, which is the only real use.
  - Either cite the lemma in that proof, or cut it down to what is used: the labelling convention, plus part (2) with $\beta=\varnothing$.
  - Part (3), openness, is unused.
- **[orphan] Def "Homotopy conical structure" and Prop hconical.** The proposition is a near-tautology: take $N_\sigma(T)=|F_\sigma(T)|$. Only the Conclusions cite it. Turn the pair into a remark ("the local homotopy transport property is exactly a homotopy conical structure").
- **[flow] Repeated forward pointers.** The two paragraphs before and after Ex "No conical structure" both point to §3.5 for the same two results.
- Prop "Conical structure is hereditary" is typed correctly. The example is good.

## §3.5 Geometric interpretation

- **[orphan] Cor "Open star of a maximal simplex".** Nothing uses it, and its last sentence repeats §3.4. Drop it, or fold it into a remark after Prop "Open star".
- **[orphan] Prop "Normal links and fibres".** It is used only in commentary. It is a sensible result, but if it stays, cite it in the proof of Thm conical-transport or in the Conclusions. Also fix the stale reference noted under Global.
- **[bug] Wrong environment named.** "By the remark before the lemma" in the proof of Thm conical-transport refers to a plain paragraph, not a Remark. Either make that paragraph a Remark, or cite Prop "Locally closed sets in the realization" directly. Its first sentence ("A conical structure at σ alone already…") belongs before the theorem, not in the notation paragraph.
- **[order] Late definition.** Def "Conically stratified space" comes after the theorem that motivates it. Move it to the start of §3.5 or just before Thm conical-realization.
- **[flow] Duplicate paragraph.** The paragraph on PL manifold strata after Prop "Realization" repeats the one in §3.4.
- **[flow] Paragraph to drop.** "Combined with the proposition on normal fibres, … under local homotopy transport and conical structures" is redundant, because conical structures already imply homotopy transport.
- **[flow] §3.5.3 "Cone bundle".** This is purely expository and overlaps §3.4. Shorten it to one paragraph, or move it to the Conclusions.
- The main theorems are correctly typed. Lemma "Cone on a join" and Lemma "Small stars" are correctly typed as lemmas.

## §4.1 The algorithm

- **[type] Closed bad set defined inline.** $\overline B(S)$ is the central object of the algorithm but is defined in running text. Put it in Def "Bad simplices".
- **[order] Forward reference.** "Right cancellation (see below)" points to Prop "Badness falls", whose statement is where the term is defined. Define left and right cancellation once, next to Def "Transport classes".
- **[flow] Long paragraph.** The paragraph after Def "Bad simplices" mixes three things: the one-vertex reduction, the "bad vertex with good edges" warning, and the right-cancellation converse. Split it.
- Def "Refinement methods", Prop "♮ and c are refinement methods" and Thm "Construction" are well typed.
- **[orphan] Rem "Homology-manifold strata".** This is a side remark and fine as is. It could move to the Conclusions as an open question.

## §4.2 Canonicity

- **[order] Late definition of bad pair.** "Bad pair" and "separates the bad pairs" are defined after the three propositions titled "Bad pairs must be separated". Move the definition into §4.1, right after Def "Bad simplices".
- **[flow] Statement before proof.** The sentence "Inside one stratum of such a refinement with the property, a bad simplex never has a good coface" states the Lemma "Badness rises" before the lemma itself. Delete it.
- **[type] Local system defined inline.** "Local system of U′ over F_ρ(T_k)" and its monodromy are defined in running text, but the hypothesis of Prop bp-monodromy depends on them. Make this a Definition.
- **[flow] Paragraph after Lemma "Badness rises".**
  - It mixes the cancellation facts, the separation hypothesis, the homology failure, and a consequence that is the proof of Thm "Coarsest" in advance.
  - Keep the first two points and let the theorem's proof carry the rest.
- **[flow] Proof shape of Prop bp-branch.** It relies on "as in the previous proof". That is fine, but the shared setup (strata $T_i$ of $\mathcal Q$ inside $T$, restricted transport maps) could become one sentence before the three propositions.
- The section's arc reads well: canonical, then forced separation, then the homology exception, then grouping, then the coarsest theorem. Ex "Fin" and Ex "Monodromy" are well placed.

## §4.3 Comparison with intrinsic stratifications

- **[flow] Overlap.** Its first paragraph repeats the Introduction and the Conclusions question 3. Either keep only the pinched-tunnel comparison, or merge the section into the Conclusions.

## §5 Conclusions

- **[flow] Hard-coded number.** "Section 4" is written as a literal number. Use a label.
- **[flow] Citations to update.** The paragraph citing Prop hconical needs updating if that proposition is demoted to a remark.

## Summary of suggested type changes

| Item | Now | Suggested |
|---|---|---|
| Combinatorial and topological path classes | Theorem | Proposition |
| Link decomposition in sd | Theorem | Proposition, or remark with citation |
| Link is a simplicial complex | Proposition | Inline sentence |
| Strictly increasing paths in the link | Corollary | Delete |
| Normal fibres | Proposition (§3.4) | Corollary or remark in §3.3 |
| Homotopy conical structure + Prop hconical | Def + Prop | Remark |
| Open star of a maximal simplex | Corollary | Delete or remark |
| Join of labelled complexes | Lemma, 4 parts | Cite it in Thm conical-transport, or trim |
| link-regular, four levels, closed bad set, bad pair, local system | inline | Definitions |
