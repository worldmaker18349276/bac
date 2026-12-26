# Papers

Papers and companion code for the BAC project. The original 2023 series is in the [polytope](https://github.com/worldmaker18349276/polytope) repository. The Haskell implementation is in `../src` and `../editsrc`.

| folder | contents |
|---|---|
| `drafts/` | The rewrites that led to papers A and B: `rewrite_conical.md` (topological, conical approach), `rewrite_simplicial.md` (simplicial approach), `rewrite_master.md`/`.pdf` (staged rewrite, frozen master before the split), `plan.md` (stage plan and log), `review_of_originals.md`. |
| `paperA_stratified_complexes/` | **Paper A**, *Branch-, Homologically and Homotopically Stratified Simplicial Complexes*: `paperA.md`/`.bib`/`.pdf`; `stratify/` (documented code: refinement algorithm, homology test, benchmark); `experiments/` (counterexample searches); `figures/`; `notes/` (review, dependency graph, the cut conical-structure section). |
| `paperB_incidence_categories/` | **Paper B**, *Incidence Categories of Stratified Simplicial Complexes*: `paperB.md`/`.pdf`; `notes/` (`plan.md`: status and remaining stages; `incidence_category.md`: chains of morphisms, the right quotient of the exit-path category, and what to assume on the homology level); `experiments/` (computer checks). |

`definition.lua` is the shared pandoc filter for theorem environments. Build with `make` inside a paper folder.
