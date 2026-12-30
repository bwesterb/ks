Experiments
===========

Code behind the ideas in [../IDEAS.md](../IDEAS.md).  The `.diff` files
are against `../search/ks.cpp`.  Written by subagents unless noted.
Several scripts expect files that are not in the repository and will not
run elsewhere as they are.

![The experiments arranged by the step of the search they belong to](../writeup/img/experiments-map.svg)

| what | contents | notes |
|------|----------|-------|
| `bulk-solver/` | the new solver, 4 to 6 times faster (`kbH.cpp`, `mini.h`, `trie.h`); needs AVX-512; reviewed by a second agent | [cost](../writeup/cost.md), [round 7](../notebook/07-reassessment.md), [round 11](../notebook/11-solver-review.md) |
| `few-bases/` | systems with every ray in at most two bases (55, 57, 66 and 67 rays; `weak42.txt`: at most two needed bases, 42 rays; `check-exact.py`), a system without the altitudes (39 rays), ten bases and half a gap, `check.py`, and the trial rules for 11 and 12 bases as a change to the solver of `order28-run/` | [round 25](../notebook/25-minimality-and-the-sphere.md), [round 26](../notebook/26-what-a-base-does.md) |
| `forced-rays/` | sets of 22, 25, 29 and 30 rays that force a ray to 0 or rays to 1 in every colouring, `check.py`, when a base fits on three rays (`fit.py`), the random search (`shrink.cpp`) | [round 26](../notebook/26-what-a-base-does.md) |
| `loose-bases/` | systems with loose bases: `core24-39.txt` (39 rays), `all-loose-207.txt` (every ray in one base), `seven-loose-42.txt` (42 rays, seven loose bases), `check.py`; `case-tree.cpp`: least number of cases that shows there is no colouring | [round 27](../notebook/27-loose-bases-and-angles.md) |
| `angle-rule/` | certificates that the 1622 candidates of orders 25 to 27 are not embeddable, `check-cert.py`; `rule.cpp`: one ray against one base; `bb.cpp`: angle bounds by interval arithmetic | [round 27](../notebook/27-loose-bases-and-angles.md) |
| `linked-gaps/` | test of the theorem on linked gaps (`linked.py`); a system on 136 rays with at most four right angles per ray and one on 39 rays with a closed ring of bases (`check.py`); 17 rays that make two rays equal | [round 29](../notebook/29-chains-and-switches.md) |
| `rigidity/` | freedoms by count (`count.cpp`); the system on 36 rays that moves, in whole numbers; graphs without a colouring that are flexible; 15 graphs with 11 bases, three of them loose, with certificates that they are not embeddable (`check.py`); small rigid graphs that force a ray (`forced.cpp`) | [round 30](../notebook/30-rigidity-and-loose-bases.md) |
| `two-pairs/` | four sets in which two tied pairs of rays cannot both be 1, on 17 to 24 rays; `check.py` | [round 28](../notebook/28-three-forced-ones.md) |
| `three-squares/` | certificates from one rule for every base: `whole-25-27.jsonl.gz` (the 1622 candidates), `without-base.jsonl.gz` (815 graphs without their loose base); `make-cert.py`, `check-cert.py` | [round 28](../notebook/28-three-forced-ones.md) |
| `order28-run/` | the solver of round 23 with the triangle rules and the ring test, and the scripts of the run of order 28 | [round 23](../notebook/23-sharper-rules.md), [cost](../writeup/cost.md) |
| `audit/` | independent programs that check the search: enumerator, stage 2, sign test, algebra | [lower-bound](../writeup/lower-bound.md#audit-of-the-search-program) |
| `bases-constraint.diff`, `ten-bases-cert.py` | the constraint on ten bases in the search, and its certified constants | [bases](../writeup/bases.md) |
| `eleven-bases/` | the sharper inequality: constants, enclosures, validation | [bases](../writeup/bases.md) |
| `free-pieces/` | programs for the cells page, by another session; `area.c` and the bow-tie covers `bow44.txt`, `bow48.txt` are from round 14 | [cells](../writeup/cells.md), [round 14](../notebook/14-hubs-and-covers.md) |
| `flat-greedy/` | the greedy and the matching rule on sets with at most two bases per ray: search for bad sets (`walk.cpp`, `tuned.py`, `tuned-matching.py`), bounds per base and per pair (`base-bound.py`, `pair-bound.py`), check | [round 15](../notebook/15-flat-systems.md) |
| `covering/` | the cover by 17 bases on 28 rays with its certificate (`cert.py`, needs mpmath), the search that found it (`sa.py`, `lib.py`, `pk.cpp`), an evaluator for covers (`evalcover.cpp`), a system of 42 rays with the plastic number | [round 21](../notebook/21-the-covering-conjecture.md) |
| `colouring-rules/` | the rules of round 22 (wedge, soft cap, clump, balance) and the triangle rules on named sets (`check.py`, needs numpy and scipy); two integer sets that separate the rules | [round 22](../notebook/22-colouring-rules.md) |
| `forcing-a-zero/` | how many rays and bases a forced 0 needs, with certificates; extra right angles of 11 bases with three loose ones | [round 32](../notebook/32-forcing-a-zero.md) |
| `bow-ties/` | certificate that three loose bases and four bow-ties need 31 extra right angles | [round 37](../notebook/37-squeezing.md) |
| `take-over-search/` | the take-over test for the solver: about 50 times faster with 11 bases | [round 37](../notebook/37-squeezing.md) |
| `interval-test/` | an interval for every angle, three halves, and the graphs they were tried on | [round 38](../notebook/38-all-angles-at-once.md) |
| `ring-of-five/` | three linear rules, with certificates for the candidates on 25 to 27 rays | [round 39](../notebook/39-rings-of-five.md) |
| `pattern-rule/` | weights for the bases that fail, three numbers from space that exclude 39 graphs with 11 bases, with certificates; colourings with one mistake | [round 33](../notebook/33-the-pattern-rule.md) |
| `minimal/` | properties of smallest systems: moving a system until rays coincide (`flex3.py`), checks of the rotation proof and of the pairs that are needed, the 22 and the 20 rays that force a 0 (`f0-22.txt`, `check20.py`); motions without coincidence (`loop.py`, `walk.py`), the 13 rays (`contains13.py`), the rule of 23 (`rule23.py`) | [round 16](../notebook/16-minimal-systems.md), [round 17](../notebook/17-motions-and-left-field.md) |
| `hub-base/kbhc.diff` | patch on `bulk-solver/kbH.cpp`: only structures with a hub base; unreviewed | [round 14](../notebook/14-hubs-and-covers.md) |
| `colourings-walk/gs2.cpp` | random walk that lowers the number of colourings | [round 14](../notebook/14-hubs-and-covers.md) |
| `local-minimality/` | search around the systems of Conway-Kochen and Peres | [constructive](../writeup/constructive.md) |
| `tolerance/` | approximate orthogonality (`eps.py`, `cone.py`, `crit.cpp`); main session | [round 8](../notebook/08-tolerance.md) |
| `sign-patterns/` | sign test as patterns inside the solver (`ksp.cpp`), the 128 patterns and the ten most frequent | [cost](../writeup/cost.md) |
| `graph-B-hermitian.py` | the 20-vertex graph B has no Hermitian embedding | [limits](../writeup/limits.md) |
| `mod8-notes.txt` | the arithmetic bound mod 8 | [arithmetic](../writeup/arithmetic.md) |
| `census-prune-cores.diff`, `an.py`, `xt.py`, `defi.py`, `cores.txt`, `prune-patterns-top25.txt` | census of the search, cores, pruning partial structures | [round 1](../notebook/01-ideas-and-census.md) |
| `criticality.diff`, `criticality-check.py` | vertex-critical graphs only | [round 1](../notebook/01-ideas-and-census.md) |
| `lemma.py` | counting argument against sparse structures | [round 1](../notebook/01-ideas-and-census.md) |
| `sparse-cubes.diff`, `richer-skeleton.diff`, `eager-obstructions.diff` | splitting sparse structures, pendant edges first, obstruction clauses up front | [round 1](../notebook/01-ideas-and-census.md) |
