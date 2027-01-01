# Seven independent choices meeting twelve of thirteen bases

Use 29 distinct real rays in dimension three with all
perpendicularities and all thirteen geometric bases. Suppose
every ray is private (in one basis) or ordinary (in two bases)
and **no basis has three ordinary rays**. Call a perpendicularity
outside the bases an extra pair.

**Theorem, computer-assisted.** If the family is uncolourable,
**five ordinary
and two private rays can be selected independently to meet
twelve bases**.

The missed basis F gives a frame in
which the seven choices include at least one interior by
[107j](../two-hole-repair/107j-seven-at-thirteen.md). By
[107i](../two-hole-repair/107i-two-generating-classes.md) these
seven choices generate the entire system by common perpendiculars
unless F consists of three private rays of degree three. Whenever
they generate, even the field of squared cosines is determined
exactly by the angles among the seven, by
[107k](../two-hole-repair/107k-an-interior-and-the-field.md).

The theorem gives a reduction to a frame with seven choices.
It does **not** by itself justify a rule requiring every 5+2 to
contain a perpendicular pair.

## 1. Three vacancies

By [094g](../loose-thirteen/094g-no-extra-ordinary-pair.md)
there is no extra pair between ordinary rays. The graph of bases
has thirteen vertices and ten edges. Ordinary rays correspond to
edges and independent ordinary selections to matchings. By
[094c](../loose-thirteen/094c-three-paths-and-a-cycle.md) there
are three paths, at most two singletons, and possibly a cycle of
length five through nine. A matching of six is excluded by
[097h](097h-five-at-twenty-nine.md). Consequently **exactly
three components are odd**. Indeed an even component has a
perfect matching, an odd one can leave just one vacancy and there
are at most four components. Five is attainable.

Each matching M of five leaves one vacancy in each odd component.
At a vacancy call a private ray available if it is perpendicular
to no member of M. Suppose no independent 5+2 exists. Then

1. either all available rays lie in one vacancy, possibly none,
2. or two vacancies have exactly one each and the two available
   rays are perpendicular.

Indeed any two available rays at different vacancies must be
perpendicular. Between disjoint bases there can be at most one
perpendicular pair. Two sharing an endpoint force coincidence
with a basis ray and two disjoint ones give a square. Thus if
three vacancies had available rays we would have three mutually
perpendicular private rays at different bases, an unlisted basis.
This argument also gives a consistency condition across different
matchings. Whenever the second case uses the same two vacant bases,
the available pair is the same.

## 2. Finite check

Generate the fifteen possible graphs by filtering
[flat13](../flat-data/flat13.txt) using 094c and the matching
test. For each matching and two different vacancies take one
private ray at each. Require at least one perpendicularity
within these seven. These are positive clauses in extra-pair
variables. Use the clauses directly, without the consequences
in §1. For example, with three private rays at each of two
vacancies and one at the third there are 9+3+3 = 15 clauses
per matching.

Apply [032g](../flat-cost/032g-which-pairs-to-try.md) at level −1
and mode 14 to each **whole** pattern. The extra-pair variables
range over pairs at distance at least four in the graph of
basis perpendicularities, including infinite distance. Prohibit new
triangles and squares. Require a clash in every exact transversal,
an extra at each private ray, and the extra degrees at ordinary
rays in 032g §1. The hypotheses imply ray criticality by
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md),
since every deletion costs a basis.

The search uses the repository's [solver](../../experiments/order28-run/solver)
with the plane budgets of [032c](../flat-cost/032c-inside-the-slow-patterns.md),
its angular tests and [032f](../flat-cost/032f-two-angles-during-search.md)
mode 1. The table bound in the solver just requires at least
four extra pairs, redundant since nineteen private rays need
an extra neighbour. The matching restriction 097h
has no clauses left here. All added rules preserve the symmetries
of the given bases. No split prefixes or external library of
obstructions are used.

P and C list orders of paths and the cycle, respectively.
All rows completed without a candidate or a fallback to another
solver.

| Line | P | C | Matchings | Clauses | Conflicts |
|---:|:---|---:|---:|---:|---:|
| 87 | 1,1,6 | 5 | 5 | 75 | 1,417,270 |
| 88 | 1,2,5 | 5 | 15 | 145 | 6,307 |
| 89 | 1,3,4 | 5 | 10 | 110 | 21,662 |
| 91 | 2,3,3 | 5 | 20 | 160 | 1,596 |
| 149 | 1,1,5 | 6 | 6 | 114 | 790 |
| 151 | 1,3,3 | 6 | 8 | 128 | 546 |
| 221 | 1,1,4 | 7 | 7 | 105 | 55,147 |
| 222 | 1,2,3 | 7 | 14 | 154 | 10,084 |
| 302 | 1,1,3 | 8 | 4 | 84 | 678 |
| 305 | 1,1,2 | 9 | 9 | 135 | 4,764 |
| 307 | 1,1,11 | – | 6 | 102 | 13,436 |
| 309 | 1,3,9 | – | 10 | 130 | 3,012 |
| 313 | 1,5,7 | – | 12 | 144 | 977 |
| 315 | 3,3,7 | – | 16 | 160 | 1,371 |
| 325 | 3,5,5 | – | 18 | 170 | 1,430 |
| **Total** | | | **160** | **1,916** | **1,539,070** |

## 3. Replay

From this directory use Python with assertions and the nauty
and CaDiCaL prefix of 032g. Run

    python3 -B ../flat-cost/choices.py --prefix "$prefix" --whole

[choices.py](../flat-cost/choices.py) prints the line, conflicts,
cap flag and candidate count. The final two must both be zero for
every pattern. The program fails if a search reaches the cap of
eight million conflicts. This complete check is separate from the
clipped cost trials in 032g.
