# What the sparse search costs at 29 and 30 rays

The 12- and 13-base flat families shrink from **479 to 246 patterns**.
The initial solver still has almost the same number of colourings to
block, about 1.7 million, and **9.4% more literal occurrences**. In
the 13-base sample, moving from 29 to 30 rays nearly doubled the share
of depth-six cases still unresolved after 4,096 conflicts.

The full cost of order 30 is open. The
[search cost table](../../writeup/cost.md) reports about 2,100 CPU
hours measured at 28, 26,000–60,000 estimated at 29 and
400,000–2,000,000 extrapolated at 30. The short experiment below
measures work on restricted cases. It cannot determine the cost of
finishing the long cases or validate the last range.

## Exact incidence counts

Flat means every ray belongs to one or two of the T bases. We require
all rays covered, intersections of size at most one, and no 4-cycle
in the graph of pairs in the bases. These are incidence conditions
before adding more pairs or testing realisability.

| T | All 29 | All 30 | Flat 29 | Flat 30 | Flat with ≥3 loose, 29 | Flat with ≥3 loose, 30 |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 18 | 7 | 7 | 4 | 7 | 4 |
| 12 | 348 | 127 | 53 | 28 | 34 | 23 |
| 13 | 9,388 | 3,083 | 426 | 218 | 93 | 94 |
| 14 | 280,530 | 99,515 | 3,480 | 1,913 | 125 | 217 |

The two columns for all structures are counts of the original
`cover31/A1/lists/sN.T` archive. The flat columns were independently
generated and matched to those files **up to isomorphism**.
The [graph of bases](../flat-data/README.md) H has T vertices,
3T−n edges, degree at most three and girth at least five. Each
edge is a shared ray. Add 3−d private rays at each vertex of
degree d. An isolated vertex is a loose base.

I obtained the same flat counts by two methods, nauty
`geng -tfD3 T e:e` with e = 3T−n and the independent Python
construction in [flat-data](../flat-data/check.py). In particular
the 30-ray counts are small enough to handle directly. The
`short/AVOID/s30_*.txt` archive contains random samples. Its files
with 11, 12 and 13 bases have 39, 60 and 60 rows, representing only
4, 17 and 18 distinct flat patterns respectively.

Here are the 30-ray distributions. The W column uses
W = Σᵢ binom(dᵢ,2), as in [the earlier 29-ray comparison](../../for-math-model/004-flat-structures.md).
The vector entries are successive counts starting at the indicated value.

| T | Loose count starting at 0 | W range | W counts |
|---:|---|---|---|
| 11 | 0, 0, 0, 0, 0, 1, 1, 2 | 0–3 | 1, 1, 1, 1 |
| 12 | 1, 1, 3, 5, 9, 7, 2 | 0–7 | 1, 1, 2, 4, 5, 6, 6, 3 |
| 13 | 22, 43, 59, 60, 29, 5 | 5–13 | 7, 19, 30, 39, 43, 37, 26, 14, 3 |
| 14 | 567, 643, 486, 188, 28, 1 | 10–21 | 19, 87, 252, 382, 402, 340, 233, 129, 52, 14, 2, 1 |

At 12 bases there is even a W = 0 pattern on 30 rays, six disjoint
bow-ties. A theorem excluding three or more loose bases would leave
just five of the 28 flat 12-base patterns at 30, but still 124 of
the 218 at 13 bases.

## Exact initial workload

The [order-28 solver](../../experiments/order28-run/solver/kbH.cpp)
generates a positive clause for each exact transversal of the bases.
The clause lists extra pairs that would block this selection. The
following totals count that step over the flat families. Each pattern
is used once. They omit symmetry breaking and all later search.

| Rays | T | Possible extra pair variables | Transversal clauses | Literal occurrences |
|---:|---:|---:|---:|---:|
| 29 | 11 | 2,439 | 108,891 | 4,494,285 |
| 30 | 11 | 1,536 | 114,210 | 5,099,841 |
| 29 | 12 | 16,952 | 376,887 | 14,633,938 |
| 30 | 12 | 10,027 | 374,443 | 16,130,013 |
| 29 | 13 | 122,667 | 1,355,725 | 48,250,201 |
| 30 | 13 | 71,325 | 1,313,401 | 52,633,790 |
| 29 | 14 | 883,118 | 4,876,757 | 155,327,942 |
| 30 | 14 | 562,115 | 5,115,366 | 187,010,428 |

For a subset A of the vertices of H, let Z(A) count ways to cover A
exactly by private rays and edges inside A. Set Z(∅) = 1. Choosing
i in A gives

    Z(A) = (3−dᵢ) Z(A − {i}) + Σ Z(A − {i,j}),

where j ranges over neighbours of i inside A. The private counts stay
fixed at their original values throughout the recursion. At A = V(H)
this counts all transversals, since the selected shared rays form a
matching.

This explains why freeing one ray can cost so much. Split the shared
ray ij into two private rays, moving from 29 to 30 while keeping T
fixed. The old transversals correspond to selections taking both new
rays or neither. Those taking exactly one contribute **another**

    Z(V − {i}) + Z(V − {j})

using the old counts. The total increase is exact for each split.
Different splits can lead to isomorphic patterns, so the census
counts the target patterns directly.

For a ray u write Sᵤ for its one or two bases. Two distinct rays
have distance one plus the distance between their supports in H,
since a path passes from basis to basis through shared rays. The
solver allows an extra pair uv exactly when the distance in the ray
graph exceeds three. Each allowed pair contributes
Z(V − (Sᵤ ∪ Sᵥ)) literal occurrences. These recurrences give the
table without generating millions of clauses.

There are no empty transversal clauses in these rows. A disconnected
H supplies selected rays in different components. A connected H would
have to be the 14-vertex tree at order 29. Its diameter is at least
five since a tree of degree at most three and radius two has at most
ten vertices. The rays covering the two ends of a diameter have
supports at distance at least three. In either case some pair is
allowed.

## A measured comparison with the same solver

I used the archived order-28 `kb.cube`, library and split options
from [the split run](../../experiments/order28-run/split/README.md).
The solver was run on one core. This comparison uses the original
switches of the 29-ray sample. It does not time the new CSP hook,
taking over, or subsequent theoretical cuts.

For each trial draw a flat pattern uniformly with replacement. Take
the splitter's private ray with the fewest available partners among
nonempty choices, breaking ties by the degrees of its base neighbours
and then by ray number. Split by the first chosen partner in numerical
order. The branch choosing none is impossible for a degree-two ray
under the solver's minimum-degree condition. Draw uniformly among the
other b children. Repeat to depth d, stopping early if no such ray
remains. Run the solver on this last case with conflict cap L.

For a fixed pattern define the workload to be the sum over the leaves
of this particular split of min(conflicts, L), giving every leaf a
fresh solver. A leaf reached through b₁,…,b_d choices has sampling
probability 1/(b₁⋯b_d). Its measured clipped conflicts times b₁⋯b_d
is therefore an unbiased estimate of this workload. Averaging over
patterns then estimates work per flat pattern. Multiply by the exact
flat count for work on the whole stratum.

This is a fixed-depth split. The historical search split only cases
that ran too long. Solving a restricted formula from scratch can change
the learned clauses, branching and restart history. The estimates here
are neither upper nor lower bounds for the unsplit solver.

### Results

All 1,792 depth-six draws got to depth six. I ran each up to 4,096
conflicts and reran all 281 unresolved draws at 16,384. The last two
columns use the larger cap. The work estimate is in **billions of
clipped conflicts per pattern** with one sampling standard error.
The open share is the fraction of this estimated work contributed by
draws still unresolved at the larger cap.

| Rays | T | Draws | Open at 4,096 | Open at 16,384 | Estimated work | Open share |
|---:|---:|---:|---:|---:|---:|---:|
| 29 | 11 | 96 | 3 | 3 | 23.5 ± 13.1 | 97% |
| 30 | 11 | 96 | 2 | 2 | 24.0 ± 17.0 | 99.6% |
| 28 | 12 | 192 | 4 | 0 | 5.55 ± 1.23 | 0% |
| 29 | 12 | 256 | 37 | 18 | 49.0 ± 7.7 | 61% |
| 30 | 12 | 256 | 41 | 34 | 110.4 ± 16.0 | 84% |
| 28 | 13 | 192 | 1 | 0 | 2.78 ± 0.42 | 0% |
| 29 | 13 | 256 | 53 | 16 | 45.3 ± 5.0 | 37% |
| 30 | 13 | 256 | 99 | 79 | 167.1 ± 13.5 | 83% |
| 29 | 14 | 96 | 2 | 0 | 7.72 ± 1.11 | 0% |
| 30 | 14 | 96 | 39 | 21 | 110.0 ± 14.1 | 63% |

Over **four fifths** of the estimated work at 30 rays with 12 or
13 bases comes from cases still open. Even at 11 bases, two draws
out of 96 carry 99.6% of the measured score for 30 rays. There is
little information on the cost of finishing these cases.

The ratios below compare 30 with 29. The first three columns after T
include the number of flat patterns. Replacing the cap by 512 simply
clips the observed conflict counts again. Relative errors use the
two independent sample means and the first-order error formula.

| T | Total at 512 | Total at 4,096 | Total at 16,384 | Per pattern at 16,384 | Relative SE at 16,384 |
|---:|---:|---:|---:|---:|---:|
| 11 | 0.36 | 0.55 | 0.58 | 1.02 | 90% |
| 12 | 0.74 | 0.89 | 1.19 | 2.25 | 21% |
| 13 | 0.80 | 1.12 | 1.89 | 3.69 | 14% |
| 14 | 0.96 | 2.83 | 7.84 | 14.26 | 19% |

The choice of depth matters too. At depth four, 96 draws per group
give total ratios of 0.58 for both 12 and 13 bases at cap 4,096.
At depth six, the control comparison of 29 with 28 at 12 and 13 bases
goes from 1.98 and 4.40 at 4,096 to 4.55 and 8.73 at 16,384.
These changes are larger than the sampling errors. A projection of
CPU hours from one short conflict limit would depend heavily on the
chosen limit.

**Where a theorem would help.** At depth six and cap 16,384, the
estimated share of work on patterns with at least three loose bases
is as follows. The errors are approximate standard errors of the
weighted fractions.

| T | 29 rays | 30 rays |
|---:|---:|---:|
| 12 | 66 ± 8% | 87 ± 6% |
| 13 | 20 ± 5% | 42 ± 5% |
| 14 | 4 ± 3% | 6 ± 3% |

This makes three loose bases a good target at 12 bases. At 13 bases
on 30 rays a second argument covering the 124 patterns with at most
two loose bases would still matter. The table measures a share of
clipped work. Applying a test at every node carries its own cost.
The [earlier tests of 021 and 013](../../for-math-model/006-lean-and-search.md)
pruned none of 7,506 sampled nodes at 29.

**Machine calibration.** For each order and T in the next table,
I also drew eight distinct flat patterns. I timed the unrestricted
root twice on each, once with a 512-conflict limit and once with
8,192 in random order. All 96 runs reached the limit. Subtracting
the two process CPU times largely cancels loading the library and
building the formula. The entries are the median differences divided
by 7,680, in microseconds per additional conflict.

| T | 28 rays | 29 rays | 30 rays |
|---:|---:|---:|---:|
| 12 | 23.94 | 26.52 | 32.05 |
| 13 | 19.17 | 21.70 | 23.09 |

The same machine and executable were used throughout. The short root
sample says little about the cost per conflict deep in the search.
The 2,272 first runs took 184.39 solver CPU seconds and the 281
extensions took another 87.79.

## What is known about the historical estimates

* The [completed run at 28](../../notebook/24-the-run-of-order-28.md)
  used about 2,100 CPU hours. Roughly 1,100 went to 67 flat patterns.
  An earlier sample had predicted 350–600 hours for the whole order.
* The old middle estimate at 29 was 46,000 CPU hours, of which
  [about 26,000](../../for-math-model/004-flat-structures.md) came
  from flat 12- and 13-base patterns. Using
  [taking over](../../notebook/35-taking-over.md) at 11 bases
  reduces the middle to about 38,000. Neither number is a completed run.
* I checked the local archive `agents/ring5/SEARCH`. All 26 flat
  attempts recorded in `a/s1.1.txt` stopped at a limit. In the first
  pool of 38 flat 12-base paths used by `a/final.py`, one path had an
  inverse-probability score of 93,624 hours, 93.8% of their sum.
  This score extrapolates one short run. The later estimate in
  `NOTES.txt` excludes that outlier from its middle value.
* I found no comparable completed run for 30. The sequential importance
  samples in `agents/cover31/P8/sis29.out` and `sis30.out` estimate
  26.6 and 239 billion incidence patterns over all T before pruning.
  This roughly ninefold increase occurs mainly at high T. The much
  smaller historical estimate of 3.2 billion at 29 for T ≥ 15 includes
  library pruning. Neither count gives the growth of CPU time.

A more informative follow-up would continue a random subsample of the
open cases, stratifying by T and loose count and recording every draw
probability. At 30, the 14-base cases deserve their own budget too.
An estimate of total hours should first reproduce the completed 28-ray
run using the same stopping and splitting schedule.

## Reproduction

Run here with Python 3.10 or later and assertions enabled. These commands
need no local results archive.

```sh
python3 -B census.py --python
python3 -B census.py --triples 13
python3 -B summarize.py
```

The second command prints the complete 30-ray list for T = 13 in the
[flat-data](../flat-data/README.md) format. Use any T from 11 to 14.
Its order is canonical by component and differs from the solver files.
[probe.csv](probe.csv) has one line per solver call with a one-based
line number in `agents/cover31/A1/lists/sN.T`. [tail.csv](tail.csv)
uses one-based data rows of `probe.csv`. The two last columns of
`probe.csv` are loose count and W from the input triples.

With the original archive under `~/ks-results` or `$KS_RESULTS`,
the following commands compare the census, check the older evidence,
regenerate the sampling plan, and optionally repeat the solver calls.

```sh
python3 -B census.py --archive
python3 -B history.py
python3 -B summarize.py --archive
python3 -B probe.py > fresh-first.csv
python3 -B probe.py --extend > fresh-tail.csv
```

[census.py](census.py) uses nauty `geng` if available, otherwise
the Python generator. [probe.py](probe.py) uses seed 290306
(Python 3.14.8 here). Its extension mode replays the trials selected
by the checked-in first pass. The option files are `opt` and `opt14`
from the split run, replacing n, the library path and `-M`. With
`-4 6` the solver exits when the conflict limit would send it to the
unsupported fallback solver. Only that specific failure is recorded
as hitting the cap. See [mini.h](../../experiments/order28-run/solver/mini.h)
and [cube.patch](../../experiments/order28-run/split/cube.patch).

SHA-256 of the two external inputs used for timing

```text
67c20010cef4e4a8771a050a379205cf3c573858166f3fe9711ad3c9511a1978  agents/ring5/SEARCH/a/kb.cube
80a0e17a20a55557992b11432f988cdf16eeaffe699cf915c74f18cfe5fb7c73  order27/lib/final.txt
```
