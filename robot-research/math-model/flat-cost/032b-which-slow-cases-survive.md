# Which slow cases survive the new multiplicity bounds?

**Most of the slow cases remain.** On 29 rays the tests below
remove 5,463 of the 9,388 structures with 13 bases, yet all
17 timeouts in the earlier sample survive. With 12 bases we reach
44 structures. Of the three largest estimates for single probes
in the flat 12-base sample only the largest survives. There is no measured
speedup here for searching inside a surviving structure.

These are results for **real ray-critical systems with the full
list of geometric bases**. An extra pair is a right angle outside
every basis. A flat structure has each ray in one or two bases.

## 1. Before searching for extra pairs

Use the [032](032-flat-search-cost.md) incidence archive. Each
line is a structure with n rays covered by T bases. The tests
are cumulative. Each is a necessary condition, and the census
only measures this particular collection of tests.

1. Apply [056x](../base-types/056x-twelve-through-thirty.md)
   and [057zl](../large-stars/057zl-no-four-at-thirteen.md).
   Eleven bases are impossible. The maximum multiplicity r at
   12, 13, 14 bases is respectively 2, 3, 4 for n = 29, and
   3, 3, 4 for n = 30.
2. Apply [057zk](../large-stars/057zk-two-large-stars.md),
   [057zj](../large-stars/057zj-eight-off-frame.md) and
   [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
   The two highest multiplicities sum to at most T−7, and
   each basis has multiplicity sum at most T−6. At each x
   require

       r(x) + [r(x)=1] + Σ over basis mates y of (r(y)−1) ≤ T−6.

   This counts a lower bound for the bases meeting x⊥.
   At a private ray criticality requires one extra neighbour.
   Its bases are distinct from the ones already counted.
3. At T = 12 with a threefold ray, it has one or two twice-used
   mates by [056be](../base-types/056be-four-ordinary-rays.md)
   and [056ad](../base-types/056ad-three-ordinary-mates.md).
   Such mates are on separate bases by step 2. In flat systems
   apply [056av](../base-types/056av-ordinary-interiors.md).
   Each basis of three twice-used rays must leave at least two
   twice-used rays at order 29, one at order 30, outside it and
   all its basis mates.

| n | T | All | Step 1 | Step 2 | Step 3 | Flat initially | Flat remaining |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 11 | 18 | 0 | 0 | 0 | 7 | 0 |
| 30 | 11 | 7 | 0 | 0 | 0 | 4 | 0 |
| 29 | 12 | 348 | 53 | 53 | 44 | 53 | 44 |
| 30 | 12 | 127 | 91 | 55 | 44 | 28 | 26 |
| 29 | 13 | 9,388 | 5,124 | 3,925 | 3,925 | 426 | 426 |
| 30 | 13 | 3,083 | 1,784 | 1,475 | 1,475 | 218 | 218 |
| 29 | 14 | 280,530 | 241,768 | 163,604 | 163,604 | 3,480 | 3,480 |
| 30 | 14 | 99,515 | 84,634 | 62,235 | 62,235 | 1,913 | 1,913 |

There is a useful distinction at 12 bases on 29 rays. The original
flatness proof [056ag](../base-types/056ag-flatness-at-twenty-nine.md)
assumed criticality. The later 057zl also gives the multiplicity
bound **without criticality**. By 056x a minimal subsystem
retains every basis.

## 2. Comparing with the original 29-ray trials

Read the archived ring5 initial sample used in the
[search cost discussion](../../writeup/cost.md). This sample
is stratified. Each entry below reports how many of the sampled
structures fail at least one test. A timeout is a record with
status 124, including unfinished trials recorded when the run
was stopped. Time limits truncate the work precisely where much
of the cost lies.

| T | Sample | Excluded | Timeouts | Timeouts excluded | Flat timeouts excluded / total |
|---:|---:|---:|---:|---:|---:|
| 11 | 10 | 10 | 7 | 7 | 4/4 |
| 12 | 15 | 11 | 8 | 4 | 3/7 |
| 13 | 31 | 10 | 17 | 0 | 0/10 |
| 14 | 49 | 19 | 8 | 0 | 0/5 |

At 13 and 14 bases even among the nonflat cases all ten
timeouts remain. Of the 13-base nonflat sampled work actually
logged, 76.54 of 1,003.14 seconds are eliminated. At 14 bases
the corresponding figures are 19.46 of 475.61 seconds.
The time that would have been needed after timeout is unknown.

The deeper probe records at 12 bases give a further check.
Use the estimators in the archived `wide.py`. For the earlier
probes use the nonnegative part of the recorded seconds less
0.07, divided by the path probability and 3,600. For the wide
probes use the reported value. Compare the first version of
056av, requiring one surviving edge in the basis graph, with
the strengthened version, requiring two at order 29.

| 12 bases on 29 rays | Flat remaining | Flat timeouts removed | Probes removed | Share of pooled sum | Without largest | Wide only | Wide without largest |
|---|---:|---:|---:|---:|---:|---:|---:|
| One edge | 51 | 1/7 | 4/66 | 0.24% | 1.49% | 1.17% | 4.19% |
| Two edges | 44 | 3/7 | 17/66 | 12.68% | 77.36% | 73.49% | 5.24% |

Each trimmed column drops the largest value in that pool before
calculating the share. The pooled maximum survives both tests.
The wide maximum is the second-largest pooled value. It is
excluded only by the two-edge test.
The estimates have high variance. These ratios describe a sample
and should not be used as predicted speedups.

In the separate [clipped probes](probe.csv) of 032, the tests
remove 14 of 103 censored flat trials on 29 rays with 12 bases
and 5 of 99 on 30 rays with 12 bases. All censored flat trials
at 13 and 14 bases remain.

## 3. Reproduction

Run `python3 -B after.py --timings` with `KS_RESULTS` pointing
to the archive root, default `~/ks-results`. Without the switch
only the `agents/cover31/A1/lists` archive is needed. The
optional comparison reads `agents/ring5/SEARCH/a`, matching
each timing to its own archived structure in `st/`. It does
not assume the two archives have the same ordering. In the
cover31 lists, 1-based lines 294, 296, 304–309 and 315 at
29 rays and 104 and 105 at 30 rays are the flat exclusions
at 12 bases. Add `--original` for the one-edge version.

The next useful benchmark is the same timeout sample with a
test that acts **inside** a structure, or a theorem eliminating
shapes with many isolated bases. Counting all structures once
each badly overstates the effect of deleting high multiplicities.
