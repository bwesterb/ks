# New rules inside the slow 29-ray patterns

These measurements concern the archived enumeration of **real
ray-critical systems with the full geometric list**. There are two
independent effects. Some lists disappear before the solver starts.
On others, the extra pair search gets shorter. The measurements
below are paired comparisons on the same subproblems.

## 1. Which lists survive

Update [032b](032b-which-slow-cases-survive.md) in three places.

* At 30 rays with twelve bases, [056ay](../base-types/056ay-ten-bases-away-from-every-ray.md)
  eliminates the remaining threefolds.
* At 29 rays with twelve bases, [056av](../base-types/056av-ordinary-interiors.md)
  now needs **three** ordinary rays nonperpendicular to every member
  of any fully ordinary basis. Ordinary means occurring twice.
* [066f](../flat-cycles/066f-three-interior-edges.md) eliminates
  patterns 21 and 22 in [flat12](../flat-data/flat12.txt).

| Rays | Twelve-base lists | Flat | Left by these tests | Flat timeouts removed in ring5 |
|---:|---:|---:|---:|---:|
| 29 | 348 | 53 | 31 | 5 of 7 |
| 30 | 127 | 28 | 26 | — |

The 29-ray test removes 38 of the 103 capped flat twelve-base
probes in [032](032-flat-search-cost.md). The 30-ray test removes
5 of 99. At thirteen and fourteen bases the census in 032b stands.
All the flat patterns survive there.

## 2. Four changes to the solver

The program [run_rules.py](run_rules.py) works in a temporary
copy of the [archived solver](../../experiments/order28-run/solver).
Use a mask to switch on any of four changes. In all trials the
input lists cover every ray. The extra pair variables range over
all possible further perpendicularities outside the listed bases.

**Bit 1.** At a ray x allow at most T−6 bases meeting its
perpendicular plane by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
If r counts basis multiplicity and y ranges over mates of x,
the remaining budget is

    T + r(x) − 6 − Σ_y r(y).

The bases through x have each been counted twice in the sum.
Every other basis meets the plane at most once. An extra
neighbour w therefore costs r(w) from the budget. This is a
one-line change to the existing propagation rule in Mini::setFour.
The earlier precheck on the list alone is left as it was.

The other three changes add [clauses](ordinary.hpp) on flat
twelve-base lists. Write z(x) for the number of ordinary mates
of x. Use bits 4 and 8 only on 29 rays.

**Bit 2.** For a fully ordinary basis take the ordinary rays
outside it which have no mate in it. At least three of these
must have no extra pair to the basis on 29 rays, one on 30.
Each such ray can see at most one axis. Therefore the list
length minus the requirement bounds the number of true variables
for contacts to the axes. This implements 056av even when the
whole list survives.

**Bit 4.** By [066g](../flat-cycles/066g-high-ordinary-pair.md),
an extra pair between two ordinary rays with positive z requires
both z values to equal one and forbids any other extra at
either end.

**Bit 8.** An ordinary ray with z = 1 needs an extra by
[046f](../winner-backup/046f-both-mates-and-high-rays.md).
At z = 0 it needs two by [066e](../flat-cycles/066e-ordinary-comparison.md).
For the latter condition require at least one choice even after
omitting any single candidate.

## 3. Trials without clipping

The [029 trials](../lower-extras/probes.txt) specify eight
subproblems with twelve bases and twenty with thirteen. Use
the same option set and library in each comparison. Each
completed trial returned no candidates. Repeating in reverse
mode order gave the same conflict counts. Timings are process
CPU seconds, including startup.

| Bases | Mask | Conflicts | Seconds | Reversed |
|---:|---:|---:|---:|---:|
| 12 | 0 | 1,219,086 | 32.07 | 31.32 |
| 12 | 1 | 1,082,910 | 28.30 | 28.02 |
| 12 | 3 | 490,887 | 14.76 | 14.95 |
| 13 | 0 | 9,096,355 | 221.94 | 218.01 |
| 13 | 3 | 7,769,706 | 183.25 | 190.43 |

At thirteen bases only bit 1 acts. At twelve bases much of the
large gain comes from three trials on now-excluded patterns 2
and 11. Counting this saving a second time after excluding
those patterns would be incorrect.

The surviving flat timeouts in the twelve-base ring5 sample
are [lines 33 and 41](../flat-data/flat12.txt#L33). Ring5 calls
them 327 and 335. The cover31 lists call them 328 and 336.
We identify them by the isomorphism type of the graph of bases.

Here are both subproblems on 335 from ring5 file
`s1.1.probe.2.txt`. They finish without a conflict cap.

| Probe | Original | Bit 1 | Bits 1,4 | Bits 1,4,8 |
|---:|---:|---:|---:|---:|
| 4 conflicts | 907,977 | 918,049 | 710,733 | 702,362 |
| 4 seconds | 25.28 | 25.61 | 18.78 | 18.13 |
| 6 conflicts | 844,628 | 847,221 | 422,544 | 431,530 |
| 6 seconds | 21.54 | 21.27 | 8.98 | 9.25 |

This is a case where bit 1 alone costs conflicts. The
restriction on ordinary pairs matters even on a list which
survives all the prechecks.

## 4. New paired trials

On each surviving timeout pattern take 256 paths of depth five
from [probe.descend](probe.py), with replacement. Cycle the order
of the four masks. Stop at 65,536 conflicts per run. Count a run
hitting the cap as 65,536 conflicts and charge the CPU time it
actually used. The conflict totals are unweighted over the 256
paths. Paths leading to different subproblems have unequal
probabilities. The clipped times and counts measure the cost of
these trials only.

| Pattern | Mask | Conflicts | Capped | Seconds | More | Fewer | Weighted ratio |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 33 | 0 | 1,323,628 | 5 | 56.778 | — | — | 1 |
| 33 | 1 | 1,292,004 | 5 | 55.915 | 42 | 80 | .97594 |
| 33 | 5 | 1,292,004 | 5 | 55.673 | 42 | 80 | .97594 |
| 33 | 13 | 1,035,667 | 3 | 49.126 | 13 | 113 | .78024 |
| 41 | 0 | 4,951,900 | 56 | 147.926 | — | — | 1 |
| 41 | 1 | 4,903,698 | 55 | 146.088 | 20 | 42 | .99139 |
| 41 | 5 | 3,824,204 | 36 | 112.462 | 4 | 81 | .77920 |
| 41 | 13 | 3,822,400 | 35 | 112.739 | 4 | 82 | .77868 |

More and fewer count trials whose clipped conflict count
increased and decreased from mask 0. For the last column weight
each clipped count by the reciprocal path probability and divide
the sum by its value for mask 0. This variation has little effect.
From 0 to 13, two capped trials on 33 and twenty-one on 41 now
finish. No trial moves the other way across the cap.

**Why the difference?** On 33, the seven ordinary rays have
z values 2,2,1,1,0,0,0. The four rays with positive z form
a path on four vertices in the graph of mates. All their mutual
distances are at most three, so the existing triangle and square
tests already prevent every pair relevant to bit 4. Bit 8 benefits from the three isolated edges
of the graph of bases. On 41 all seven rays have positive z,
so bit 4 acts on every proposed ordinary pair.

The best current evidence here is for about **22% fewer clipped
conflicts on both patterns**, with 13% and 24% less CPU for mask
13. The gain on thirteen bases needs a larger sample. These
measurements alone give no defensible forecast of total time.

## 5. Reproduction

Run `python3 -B compare_rules.py` to check the table in §4 from
[paired.txt](paired.txt). Columns are cover31 list index, depth,
zero-based path index, reciprocal path probability, mask, clipped
conflicts, cap indicator and CPU microseconds. The [comparison
program](compare_rules.py) also accepts two new files.

Use the archive layout of [032](032-flat-search-cost.md) under
`KS_RESULTS`, default `~/ks-results`. Set `PREFIX` to the nauty
and CaDiCaL installation prefix used in [029](../lower-extras/029-open-pairs.md).
The experiment uses the [same options](../lower-extras/bench.py)
and the split patch. Run in this directory with assertions enabled.

```sh
python3 -B after.py --latest --timings
library="${KS_RESULTS:-$HOME/ks-results}/order27/lib/final.txt"
python3 -B run_rules.py --prefix "$PREFIX" --library "$library"
python3 -B run_rules.py --prefix "$PREFIX" --library "$library" --reverse
python3 -B run_rules.py --prefix "$PREFIX" --library "$library" --slow
python3 -B run_rules.py --prefix "$PREFIX" --library "$library" --sample 328 336 >fresh.txt
python3 -B compare_rules.py fresh.txt
```
