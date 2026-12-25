# Experiments for Paper A: searches for counterexamples

Pure Python 3, no dependencies. Run from this folder.

- `strat.py`: core library. Complexes are sets of frozensets (proper simplices). A labelling is a dict simplex -> label.
  `is_strat` (frontier condition), `fibre`, `comps` (components of a fibre), `branch_ok_pair` (transport map at a pair
  sigma < sigma' bijective (`'bij'`, branch level) or surjective (`'surj'`, frontier level) on components),
  `bad_simplices`, `transport_ok`, `natural` (P^natural), `algorithm` (Psi = natural), `conn_refine` (P^c),
  `algorithm_c` (Psi = c), `greedy_max` / `greedy_max_c` (random maximal refinements built by merging singletons),
  `canon`, `refines`.
- `grid.py`: triangulated disk `tri_grid(n)`.
- `run.py`: test complexes (cone on octahedron, path * C4/C5, cone on grid, random unions of tetrahedra) and random P;
  `python3 run.py bij 10` searches with Psi = natural.
- `run_c.py`: connected version, `python3 run_c.py bij 60` (600 trials, 0 counterexamples), `python3 run_c.py surj 60`.
- `stats.py`: summary statistics for Psi = natural.
- `show_cex.py`: print a saved counterexample (`python3 show_cex.py cex_bij_0_rand3.pkl bij`, after `run.py` created it)
  and check all coarsenings of the join.
- `two_triangles.py`, `arc_disk.py`: the two hand-made examples in "Regrouping a vertex".

A counterexample is a valid refinement Q that does not refine the algorithm output O; `show_cex.py` then checks
that no partition coarser than O and Q and refining P has the property.

## Added 2026-12-20
- Bug fix in `strat.py`: `bad_simplices` now tests every proper coface in the stratum, not only one-vertex steps
  from the simplex (a vertex can be bad through a failing step higher up).
- `exhaust.py`: exhaustive check, `python3 exhaust.py bij 300 10`: all partitions of a small stratum S (T whole)
  into connected strata with the property, tested against the algorithm output. bij: 0 of 740; surj: many.
- `minimal_surj.py`: the frontier-level example "A fin on an edge of a triangle" (lists all maximal connected refinements).
- `algorithm_c_closed` in `strat.py`: splits off the closed bad set (faces of bad simplices). `CLOSED=1 python3 exhaust.py surj 150 10` reports how often the output is not maximal (closed rule: 0 of 367; B-only rule: 27).
- `pattern.py`: bad simplex sharing a stratum with a good coface (T whole). 0 hits at both levels; now proved (Lemma "Badness rises").
- `upper.py`: refinements that also split T (random vertex-star or membrane cuts of T, then c-refined), all partitions of S; counts valid Q whose S-part does not refine the output. `python3 upper.py bij 300 8 12`: 0 hits in 1.1M tests.
- homology_cex.py: builds the homology-level counterexample (acyclic fibre with monodromy: binary icosahedral presentation complex, 5-sheeted cover, mapping cylinder) and checks homology transport of Q and the bad pair of S. Runs in about 2 minutes.
