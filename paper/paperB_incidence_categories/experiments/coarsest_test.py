"""The construction of Paper A for incidence transport (notes/incidence_category.md, Section 16).

    python3 coarsest_test.py SEED SECONDS

`refine_level` runs the top-down algorithm with incidence transport, alone or
together with homology transport. If its output is the coarsest connected
refinement with the property, then a finer start gives a finer output. This is
tested for random pairs of starting partitions P' finer than P, on small random
complexes, on the Moebius band in the 3-sphere, and on the cone on it, with
random coarsenings and refinements of their strata.
"""
import os
import random
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chains_test import cone_on, moebius_in_sphere  # noqa: E402
from plain_category_test import recursive  # noqa: E402
from stratify import Complex, Stratification, closed_bad_set, connected_refinement, refines  # noqa: E402


def refine_level(K, lab, homology):
    """Returns the output, its invariants, and the number of splits forced by incidences.

    Only a stratum all of whose strata above are settled may be split."""
    lab, forced = connected_refinement(K, lab), 0
    while True:
        r = recursive(K, lab)
        bad, X = r.get('bad', set()), Stratification(K, lab)
        if homology:
            # a homology failure above (or in) the stratum where incidences fail goes first
            where = X.above(r['failed at']) | {r['failed at']} if bad else set(lab.values())
            for S in sorted(where, key=lambda S: len(X.above(S))):
                worse = closed_bad_set(X, S, 'homology')
                if worse:
                    bad = worse | bad if bad and S == r['failed at'] else worse
                    break
        if not bad:
            return lab, r, forced
        forced += bad == r.get('bad')
        lab = connected_refinement(K, {s: (lab[s], s in bad) for s in K})


def random_labels(K, base, rng):
    """A random coarsening of `base`, and a random refinement of that."""
    names = sorted(set(base.values()), key=repr)
    merge = {n: rng.choice(names) if rng.random() < .4 else n for n in names}
    coarse = {s: merge[base[s]] for s in K}
    p = rng.choice([.03, .1, .3])
    fine = {s: (coarse[s], rng.random() < p) for s in K}
    return coarse, fine


def main(seed, seconds):
    rng, t0, tally = random.Random(seed), time.time(), Counter()
    M, lab = moebius_in_sphere()
    CM, clab = cone_on(M, lab)
    while time.time() - t0 < seconds:
        kind = rng.choice(['random', 'moebius', 'cone'])
        if kind == 'random':
            m = rng.randint(4, 6)
            K = Complex([rng.sample(range(m), rng.randint(2, 4)) for _ in range(rng.randint(2, 6))])
            base = {s: rng.choice('ABC') for s in K}
        else:
            K, base = (M, lab) if kind == 'moebius' else (CM, clab)
        coarse, fine = random_labels(K, base, rng)
        homology = rng.random() < .5
        P, r, forced = refine_level(K, coarse, homology)
        Q, r2, _ = refine_level(K, fine, homology)
        tally[kind, 'pairs'] += 1
        tally[kind, 'monodromy'] += max(r['Gamma'].values()) > 1
        tally[kind, 'monodromy in the finer one'] += max(r2['Gamma'].values()) > 1
        tally[kind, 'split'] += forced > 0
        tally[kind, 'VIOLATION' + ' (with homology)' * homology] += not refines(Q, P)
    print(seed, sorted(tally.items()))


if __name__ == '__main__':
    main(int(sys.argv[1]), float(sys.argv[2]))
