# Which pairs to try first at thirteen bases

On the 29 no-full-basis patterns in
[094e](../loose-thirteen/094e-two-pendant-neighbours.md), I compared
two proposals for changing the search. Giving priority to pairs
between shared rays helps a little. On the 15 patterns with three
odd components there is a much bigger effect from **splitting on
whether seven independent rays can meet twelve bases**. Most of the
work then lies on the side where such a selection exists.

All timings here are **samples with a conflict cap**. The second
experiment measures the cost of just one side of the split.
It gives no licence to drop the other side.

## 1. Moving shared pairs to the front

Use [032f](032f-two-angles-during-search.md), mode 1, with all
geometric bases and all perpendicularities in real dimension
three. Search for extra pairs while forbidding any additional
triangle. The thirteen given bases cover all 29 rays. Each ray
is ordinary (twice used, O) or private (once used, P). An extra
pair is perpendicular outside a common basis.

At level 3 I added these three requirements to the solver.

* At an extra OO pair the two rays have at most three ordinary
  mates in total by
  [094f](../loose-thirteen/094f-shared-mates-at-an-extra-pair.md).
* Any six ordinary rays meeting twelve bases must contain a pair
  by [097h](../six-choices/097h-five-at-twenty-nine.md).
* An ordinary ray with at most one ordinary mate needs an extra
  neighbour by [046f](../winner-backup/046f-both-mates-and-high-rays.md).
  With no ordinary mate it needs two. Otherwise delete it and its
  four private mates and set its possible extra neighbour to zero
  on the 24 remaining rays by
  [093](../forced-one/093-two-wings-at-twenty-four.md). Choosing the
  deleted ordinary ray then restores both bases.

Take ten random branches per pattern at depth six, using the
private-ray rule of [032](032-flat-search-cost.md). Try all modes
on exactly the same branches, permuting run order. Cap each run
at 16,384 conflicts. Count a cap as 16,384 and charge the CPU
time actually used, including startup. The ordinary solver takes
a shortest available positive clause with at most three free
pairs if there is one. A priority class takes the most active
free variable of that class ahead of this rule, or just after
it when marked "second".

| Level and priority | Conflicts | Capped of 290 | CPU s | Weighted conflicts | Weighted CPU |
|:---|---:|---:|---:|---:|---:|
| Original | 885,330 | 12 | 43.771 | 1.298 | 1.147 |
| 3 | 676,814 | 7 | 38.108 | 1 | 1 |
| 3, OO first | 652,274 | 6 | 37.478 | .964 | .984 |
| 3, OO second | 647,780 | 6 | 37.460 | .956 | .983 |
| 3, OP first | 1,508,279 | 45 | 49.495 | 2.249 | 1.304 |
| 3, PP first | 3,542,580 | 203 | 77.964 | 5.162 | 2.037 |
| 2 | 336,993 | 1 | 29.390 | .497 | .768 |
| 1 | 143,754 | 0 | 24.565 | .203 | .636 |
| No OO extras | 121,460 | 0 | 24.083 | .171 | .623 |

The last three experiments test stronger limits. Levels 2 and
1 replace the total of three in the first requirement by two and
one. The final row forbids every OO extra. All three are justified
on these patterns by the subsequent
[094g](../loose-thirteen/094g-no-extra-ordinary-pair.md).
Ratios in the last
two columns weight both totals by inverse branch probability,
using level 3 as denominator. The cap still applies. Prioritising
all OO pairs is a different heuristic from branching on a specific
short list of candidates forced by a matching. In particular this
experiment does not test the latter heuristic in isolation.

## 2. A missing basis on an odd component

Of the 29 patterns, 14 admit a matching of six. In the remaining
15, three components of the graph of bases have odd order. Choose a
matching of five. Exactly one vertex in each odd component remains
uncovered. Take private rays from two of the three vacancies. This
gives five ordinary rays and two private ones, written **5+2**.
Every independent seven meeting twelve bases is of this form.

There are 160 matchings of five and 1,916 selections before
symmetry. The number of private rays at the missed basis is
one for 713 selections, two for 758 and three for 445. For any
selection, add a clause requiring at least one pair among the
seven. Include only eligible pairs. The conjunction of *all*
these clauses expresses the case where there is **no** independent
5+2. With no OO extras a clause has at most eleven entries.

Repeat the same 150 branches on these patterns. Compare requiring
a clash only for selections with a specified kind of missed basis,
and for all. The even stronger final experiment at level 3 demands
a clash even for any five matched ordinary rays and **one** private
ray from a vacancy.

| Level and clauses | Conflicts | Capped of 150 | CPU s | Weighted conflicts | Weighted CPU |
|:---|---:|---:|---:|---:|---:|
| 3, none | 500,839 | 6 | 22.946 | 1 | 1 |
| 3, miss one private | 241,114 | 0 | 16.893 | .474 | .729 |
| 3, miss two private | 135,420 | 0 | 14.324 | .254 | .609 |
| 3, miss three private | 111,384 | 1 | 14.014 | .250 | .620 |
| 3, all 5+2 | 30,918 | 0 | 11.933 | .061 | .512 |
| 3, all 5+1 | 21,284 | 0 | 11.616 | .043 | .499 |
| No OO extras, none | 121,460 | 0 | 13.728 | .235 | .588 |
| No OO extras, all 5+2 | 1,926 | 0 | 11.107 | .004 | .476 |

The level 3 change from none to all 5+2 saves **94% of clipped
conflicts and 48% of CPU**. The conflict count fell on 124 branches
and stayed equal on 26. The baseline includes six capped trials.
The three-private clauses by themselves give the smallest conflict
total among the single classes despite their smaller number.

The natural use is to separate the two cases. Try these clauses in
the general solver. When the clauses fail, work in the frame of the
missed basis and use the seven independent choices immediately.
See [107j](../two-hole-repair/107j-seven-at-thirteen.md) for a
restriction on precisely the latter case.

## 3. Replay

Use [choices.py](choices.py) with [choices.inc](choices.inc).
The two data files [order](choices_order.xz) and
[seven](choices_seven.xz) have one row per trial. The columns
are the job index, line of [flat13](../flat-data/flat13.txt),
replicate, inverse branch probability, level, mode, conflicts,
cap flag, CPU microseconds and candidate count (−1 if capped).
Level −2 is the original, −1 means no OO extras. For the first
file the mode is the sum of endpoint multiplicities for the
priority class, negated for second priority. In the second it is
a mask with bit j set when a missed basis with j private rays is
to be tested. Mode −1 tests 5+1. Zero is the baseline in both.

Run `python3 -B choices.py` here to check and tabulate the stored
trials. With the local archive of 032f add `--prefix "$prefix"`
for a replay. The prefix supplies nauty and CaDiCaL with headers
and static libraries. The solver is built from the repository into
a fresh directory in `~/tmp`. The replay compares branches, cap
indicators, candidate and conflict counts. Timings are from the
original run. The separate `--whole` option needs the prefix
and no results archive. It runs the complete test in
[097i](../six-choices/097i-seven-independent-choices.md).
