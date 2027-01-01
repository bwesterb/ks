# Which dense pieces does the pair search actually visit?

I replayed **1,664 archived trials** of the extra-pair search
on flat lists with twelve to fourteen bases at orders 29 and 30.
Flat means that every ray occurs in one or two of the bases.

**Result.** None of the 3,240,073 branching decisions had reached
the high pair counts of [034g](../skeleton-general/034g-two-starts-at-high-edge-counts.md).
But **28.75%** already contained a piece on ten through eighteen
rays with at most one pair missing from the maximum for its size,
found by a single greedy ordering. The most common piece by far
has **eleven rays and seventeen pairs**. Its geometric freedom is
classified in [105](../local-freedom/105-eleven-rays-and-two-angles.md).

## 1. Whole graphs

Use the trials from [032](032-flat-search-cost.md) in
[probe.csv](probe.csv). Each decision is counted once after
propagation and before setting a new variable. At a conflict I
measure the graph currently in the solver's adjacency masks,
before undoing any choices. Counts include the pairs in bases.
The median and 99th percentile use the smallest value reaching
that cumulative proportion.

| Rays | Bases | Trials | Decisions | Median | 99% | Max | Conflicts | Median | 99% | Max |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 12 | 368 | 577,512 | 51 | 57 | 61 | 469,834 | 54 | 60 | 66 |
| 29 | 13 | 368 | 868,638 | 51 | 57 | 64 | 727,689 | 55 | 61 | 67 |
| 29 | 14 | 96 | 76,083 | 53 | 58 | 62 | 66,311 | 56 | 61 | 66 |
| 30 | 12 | 368 | 538,516 | 53 | 59 | 64 | 426,072 | 56 | 63 | 69 |
| 30 | 13 | 368 | 954,480 | 54 | 60 | 67 | 769,850 | 57 | 63 | 71 |
| 30 | 14 | 96 | 224,844 | 55 | 61 | 66 | 191,704 | 58 | 64 | 70 |

The 248 trials hitting their conflict cap at 29 and the 316 at
30 show the same pattern. Their 99th percentiles at decisions
are 57 and 60 respectively. The 29-ray trials at twelve bases
are now excluded wholesale by [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
At thirteen bases, restricting to the 142 trials left by
[094c](../loose-thirteen/094c-three-paths-and-a-cycle.md) gives
365,171 decisions with median 51, 99th percentile 57, maximum 61.

A degree correction changes little. Let q rays still have degree
two and let b of these have some still available degree-two
partner. Every critical extension needs at least q−floor(b/2)
more pairs. Indeed designate one new incident pair at each of
the q vertices. At most floor(b/2) pairs can be designated twice.
Adding this lower bound, the maxima over decisions are still
64 and 67. Stronger lower bounds could use the colouring clauses.

A separate check on the order-28 archive is consistent with the
scale of these counts. Among the 153,991 entries labelled 12+
in the snapshot of `order28/run/candidates.g6` the pair counts
56 through 62 occur respectively

    1, 291, 33,829, 86,985, 31,908, 975, 2 times.

These are candidate graphs, generally unrealizable, and the
snapshot need not represent a finished enumeration.

## 2. Inside the graph

At every decision repeatedly delete a vertex of least current
degree, choosing the lowest solver index on ties. For each
remaining size s from 18 down to 10, compute the gap

    M(s) − number of known pairs within the remaining vertices,

using the exact maxima of [104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md).
Keep the smallest gap, preferring the largest s on ties.

| n | Negative gap | Zero gap | Gap one | Of these last two, 11 rays and 17 pairs |
|---:|---:|---:|---:|---:|
| 29 | 0 | 9,711 | 445,135 | 366,810 |
| 30 | 0 | 6,192 | 470,453 | 368,385 |

Only 11,748 of the 931,491 pieces within one of the maximum have
**any undecided internal pair**. In the 11-ray, 17-pair group
the 29-ray trials visit 128 different unlabelled graphs and the
30-ray trials visit 129. The frequencies are very uneven.
Of 735,195 occurrences, 168 have an induced Petersen minus one
edge, which is impossible here by 105. Eight contain a Petersen
graph. The other **735,019** have exactly two continuous parameters
up to rotation at every real placement of the piece.

## 3. What the piece determines outside itself

Starting with the selected eleven, repeatedly include any ray
with two included neighbours. This ray must be their common
perpendicular. Call the resulting size r. The number of internal
edges unused in this construction, beyond the original 17, is

    e(closure) − 17 − 2(r−11).

| Starting from 11 rays and 17 pairs | 29 rays | 30 rays |
|:---|---:|---:|
| Occurrences | 366,810 | 368,385 |
| At least 18 rays determined | 268,210 | 273,433 |
| At least 22 rays determined | 193,853 | 212,272 |
| At least 25 rays determined | 124,914 | 156,202 |
| All rays determined | 19,404 | 25,023 |
| At least one unused edge | 169,083 | 177,128 |
| At least two | 79,168 | 101,556 |
| At least three | 37,523 | 57,457 |

The unused edges give additional equations on the original
parameters. They can be dependent or even identities. In
particular, three such edges do not automatically exclude a
piece. The measurements favour looking for consequences on the
**outside** of the small piece. A check on its own edge count
would have done little on this path through the subsets.

## 4. Scope and replay

These are frequencies of search events. Repeated visits count
repeatedly. The probes include different split depths and
conflict budgets. The table gives neither a lower bound on
the pairs required in a finished KS system nor a prediction
of total running time. It concerns the archived solver and
one family of incidence lists. Further cuts can change which
branches are expensive.

Run `python3 -B pair_counts.py` with assertions enabled to
check the [saved per-trial histograms](pair_counts.xz).
The [script](pair_counts.py) compares trial identifiers, conflict
counts and cap indicators against the original data. It checks
the extracted masks by graph isomorphism and 105. The [instrumentation](density.inc)
adds counters, including a separate conflict count with pending
positive assignments, which the first table leaves out.

With the archive and library prefix of
[032c §5](032c-inside-the-slow-patterns.md), replay all individual
trials using

    TMPDIR="$HOME/tmp" python3 -B pair_counts.py --replay "$PREFIX"

The second command also identifies the rows left by 094c.
Both commands use Python 3.10 or later. Each solver process
gets a single trial. The order-28 snapshot count can be obtained
separately by taking the first whitespace-delimited field of
each row and summing the bit counts of its graph6 bytes after
the order byte, subtracting 63 from each byte before counting.
