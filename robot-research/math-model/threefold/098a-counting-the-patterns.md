# What the thirteen-base tests remove

Consider the multiplicity and incidence patterns for thirteen
bases in a ray-critical real KS system. Work up to isomorphism,
count all perpendicularities and all geometric bases. The tests
below use only the incidences. In particular there is no need
to guess extra pairs.

| Test just applied | 29 rays left | 30 rays left |
|:---|---:|---:|
| Original incidence lists | 9,388 | 3,083 |
| Multiplicity at most three | 5,124 | 1,784 |
| No two threefold rays in a basis | 3,311 | 1,265 |
| Shared mates at a threefold | 2,969 | 1,265 |
| At least six untouched bases | 2,827 | 1,229 |
| At most three threefold rays | 2,826 | 1,227 |
| Domination when there are three, order 29 | 2,781 | 1,227 |
| [098](098-two-at-thirteen.md) | **2,715** | **1,173** |

The last step alone removes 66 and 54 patterns respectively.
The largest reductions here come earlier, from multiplicity
bounds. The numbers are for this particular sequence of tests.
A surviving pattern may already fail other necessary conditions.

## 1. Which patterns survive?

A loose basis has all three rays private. These counts give
one way to target further work.

| Order | Threefold rays | 0 loose | 1 | 2 | 3 | 4 | 5 | Total |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 0 | 82 | 126 | 125 | 75 | 17 | 1 | 426 |
| 29 | 1 | 208 | 380 | 455 | 261 | 44 | 0 | 1,348 |
| 29 | 2 | 111 | 270 | 351 | 187 | 22 | 0 | 941 |
| 30 | 0 | 22 | 43 | 59 | 60 | 29 | 5 | 218 |
| 30 | 1 | 45 | 97 | 173 | 181 | 84 | 7 | 587 |
| 30 | 2 | 24 | 66 | 116 | 119 | 41 | 2 | 368 |

At order 29 all 426 flat patterns survive these tests. The
[historical timing estimate](../../writeup/cost.md) assigns
about 17,000 CPU-hours to thirteen bases in its middle scenario.
The underlying estimate assigns about 11,000 of those to flat
patterns. Even a very large reduction in the number of patterns
can have a small effect on this cost.

As a check, I matched the archived samples for thirteen bases
against the tests. The following are the sums of the individual
random descent estimates used by the earlier timing script,
**before** extrapolation. They measure where the weight of
this small sample lies. The two strata were sampled separately.

| Stratum and cases | Patterns probed | Probes | Sum in hours |
|:---|---:|---:|---:|
| Flat, at most two loose | 15 | 25 | 705.14 |
| Flat, at least three loose | 5 | 6 | 179.55 |
| Nonflat, survives with one threefold | 5 | 11 | 31.54 |
| Nonflat, survives with two threefold | 1 | 1 | 0.005 |
| Nonflat, removed | 1 | 4 | 0.65 |

This is far too little data to estimate a speedup for a new
solver. It argues for retaining the flat cases and the case
of a **single** threefold ray as research priorities.

## 2. Filters

Write r for the multiplicity of a ray. Use
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md)
and [092b](../eight-off/092b-perpendicular-multiplicities.md)
to impose r ≤ 3 and r(x)+r(y) ≤ 5 on mates. The total
multiplicity in a basis is then at most seven.

Write z(x) for the number of mates with multiplicity at
least two. At r(x) = 3 require z(x) ≥ 30−N by
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md).
Reserve e(x) extra neighbours as in
[092 §4](../eight-off/092-nine-off-a-frame-at-fifteen.md).
Reserve one when r = 1 or z ≤ 1, raised to two when r = 3
and z = 0, and otherwise reserve zero. In every basis require
the sum of 2r+e at most N−12 by
[047f](../interior/047f-fourteen-interiors.md). This last
step costs no additional patterns at this point. Require

    r(x) + e(x) + Σ_{y a mate of x} (r(y)−1) ≤ 7

by [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
Finish by 098 §1 and then the theorem there. In the domination
step at order 29 we can apply
[092c](../eight-off/092c-extra-pairs-through-twenty-nine.md)
directly. At 30 the special check of 320 with three threefold
rays is included in the 098 step.

## 3. Reproduction

The first line uses the earlier incidence lists. From the
second line onward one can regenerate the table independently
with [count13.py](count13.py) and nauty.

~~~bash
geng -q -f -D6 13 9:15 | python3 -B count13.py
~~~

Make one vertex per basis. A shared ray of multiplicity
two or three contributes one edge or one triangle respectively.
Every triangle in this graph must come from a single ray.
Otherwise the three distinct joining rays are orthogonal
and force the three bases to coincide. There is no four-cycle.
Four distinct joining rays would form a forbidden square,
and repeating a joining ray at a corner would force a
triangle on the other three vertices and hence a fourfold
ray. The maximum degree is six.

Conversely, from a square-free graph read each triangle as
one ray and each remaining edge as one ray. Discard a vertex
requiring more than three slots and complete all other
vertices with private rays. This retains all possible systems
and specifies the incidence uniquely up to isomorphism.
With h threefold rays the number of edges is 39−N+h, in the
range 9 to 15. The reconstructed counts agree exactly with
filtering the original lists at both orders.

For the local archive the first line can also be obtained
with the commands below. The timing check uses the separate
archive in §1 of the cost study.

~~~bash
a=~/ks-results/agents/cover31/A1/lists
cat "$a/s29.13" "$a/s30.13" | python3 -B count13.py --listed
python3 -B timing13.py
~~~
