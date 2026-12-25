# Papers

Papers and companion code for the BAC project, copied from the [polytope](https://github.com/worldmaker18349276/polytope) repository, where the papers are maintained. The Haskell implementation is in `../src` and `../editsrc`.

| folder | contents |
|---|---|
| `original/` | yw's original 2023 series *Abstract Orientable Incidence Structure and Algorithms for Finite Bounded Acyclic Categories* (I: `paper1`, I½: `paper1_5` "Manifold Complex", II: `paper2`, II½: `paper2_5` "Extended Operations", III: `paper3`), with its pictures, bibliographies, PDFs and the original `README.md`. |
| `drafts/` | The rewrites that led to papers A and B: `rewrite_conical.md` (topological, conical approach), `rewrite_simplicial.md` (simplicial approach), `rewrite_master.md`/`.pdf` (staged rewrite, frozen master before the split), `plan.md` (stage plan and log), `review_of_originals.md`. |
| `paperA_stratified_complexes/` | **Paper A**, *Branch-, Homologically and Homotopically Stratified Simplicial Complexes*: `paperA.md`/`.bib`/`.pdf`; `stratify/` (documented code: refinement algorithm, homology test, benchmark) and `stratify.zip`; `experiments/` (counterexample searches) and `experiments.zip`; `figures/` (`unused/` holds figures no longer in the paper); `notes/` (review, dependency graph, the cut conical-structure section). |
| `paperB_incidence_categories/` | **Paper B**, *Incidence Categories of Stratified Simplicial Complexes*: `paperB.md`/`.pdf`. |

`definition.lua` is the shared pandoc filter for theorem environments. Build with `make` inside a paper folder (`make zips` in Paper A rebuilds the code archives).
