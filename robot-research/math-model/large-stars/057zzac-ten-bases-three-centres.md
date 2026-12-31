# Ten geometric bases on 25 rays force at most two ones

**Theorem, computer-assisted.** Use at most 25 distinct
real rays in dimension three with all geometric bases and
perpendicularities imposed. If there are at most ten bases,
**at most two distinct rays can be forced to one**.

In particular the eleven-base lower bound of
[057zzaa](057zzaa-five-bowties.md) extends to three forced
ones. On three specified rays at least one of the three
can receive zero. We check the three remaining arrangements
of bases by considering first those colourings which omit
only one of the three rays.

## 1. Additional neighbours at two forced centres

A ray is private if it occurs once and ordinary if it
occurs twice. Call any other ray in one of its bases a
mate. The other perpendicular neighbours are called extra.

Take any number of covered rays, exactly ten geometric
bases and an ordinary forced one p. If another ray q is
also forced to one, then **p has exactly two extra
neighbours**.

The upper bound is
[056bp11](../base-types/056bp11-six-untouched-at-a-forced-one.md).
Every neighbour of p is private, since a shared one could
be selected while meeting the at most eight bases outside
its own by [027c](../zero-arcs/027c-nine-required.md).
So we can omit both bases of p, losing p and its four mates.
On the eight remaining bases give q and at most one other
ray zero by 027c, selecting a common perpendicular for this
purpose. A common perpendicular outside the remaining union
is only used for the prescription. Thus if p has at most
one extra neighbour give that neighbour zero. Restoring p
at one and all four mates at zero contradicts q forced one.

## 2. The arrangements on 25 rays

By [057c](../type-costs/057c-one-and-two-terminal-table.md)
and [056bq](../base-types/056bq-ten-forcing-one.md) we may
suppose exactly 25 rays all covered and exactly ten geometric
bases. For the coverage assertion delete any unused ray and
restore it at zero.

Suppose three specified rays F are forced to one. As in
057zzaa §4 all three are ordinary. Call their six bases wings.
They use twelve private mates besides F. Write R for the
remaining ten rays. Four bases cover R and give two excess
occurrences. Thus the four bases are

1. two disjoint bowties, each formed from two bases meeting
   at an ordinary ray,
2. three bases with a common member and one disjoint basis,
   or
3. a path of three bases and a disjoint basis, where only
   successive path bases meet and each intersection has one
   member.

The check retains all three arrangements, independently
of [057zzab](057zzab-three-of-five-centres.md) §3.

Each wing mate x has degree at most six by
[037](../prescribed/037-horizontal-choice.md).
The total multiplicity of the extra neighbours of x
is at most five, and each occurs at most twice. Indeed
omit its wing and try selecting x. The other nine geometric
bases forbid this, since we would otherwise give the centre
of x zero. Use [056am](../base-types/056am-two-full-triples.md)
and [056bp10](../base-types/056bp10-no-threefold-horizontal.md).
One of the at most six binary contexts already comes
from the other wing at the same centre.

## 3. Generating contacts and eliminating one omission at a time

The [checker](ten_three.cpp) adds the actual extra edges
within R, then all extra edges at F. Recursion can stop
after any number of additions and also continues. For any
extra edge the endpoints must currently be at distance at
least four, since the bases are all known and no square
can occur. Suppress duplicates by relabelling the whole
graph with loops on F. The triangles and marked vertices
determine R and all wings.

Every added neighbour of F must be private. Enforce the
upper bound in §1, and its lower bound when all chosen
extra neighbours are outside R. This conservative
test suffices. Require a colouring containing F, and for
each shared member of R such a colouring also selecting it.
This is necessary by 027c as in §1. The test only uses the
edges already added. Apply the strict projection tests of
[051k](../connectivity/051k-degree-four.md).

For each p in F enumerate every colouring omitting p
and selecting both other centres, using the current edges.
Call these rows for p. Block these lists in decreasing order
of their initial lengths. Only edges from mates of p into
R can invalidate such a row. The mates at the other two
centres are absent from it, all edges at F and within R
are already decided, and two mates at p in different wings
are nonorthogonal.

Choose a row with fewest available edges and branch on each
such edge. Ban earlier choices of the same list within this
stage. Check the degree and multiplicity bounds of §2 on
the new edges. Once the list for p is exhausted, use the
strict projection tests again. Edges added in this stage
cannot invalidate any row for another centre, so those
lists need no change.

## 4. Finishing the graph

Now enumerate the remaining bad rows, those which select
at most one centre. Only an edge involving a wing mate
can still be missing. Retain the graph so far and take a
minimal set of additional edges blocking all such rows.
Every one of these edges has both endpoints together in
a surviving bad row until added.

Every private slot needs an extra neighbour in this
thinned graph, and if there is just one it cannot be a
member of F. Otherwise omit the basis of the slot, give
that member of F zero on the other nine by 057c and restore
the slot by reading the values of its mates. With no
extra neighbour use any member of F. This contradicts
that all three are still forced.

Thus we can branch also on needed extra neighbours at
private slots. Use the shortest available list. As in §3,
ban earlier alternatives when trying a later choice in
that list. Apply the degree and multiplicity bounds and
strict projection tests at every node. For any completed
cover apply the squared-cosine interval tests at depths
1, 8 and 34.

## 5. Verification

From this directory use C++20 with assertions enabled.
The renamed old entry point may generate a warning.

    g++ -std=c++20 -O3 -march=native ten_three.cpp -o /tmp/ten-three
    /tmp/ten-three

The program prints cumulative counts. Here are the separate
totals. The first three count graphs after edges inside R,
after considering edges at F, and after the tests for passing
these graphs to the row solver.

| Case | R | With F | Passed | §3 nodes | §4 nodes | Intervals | Left |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 10 | 18522 | 13099 | 67410 | 6296 | 0 | 0 |
| 2 | 5 | 7893 | 5210 | 11369 | 0 | 0 | 0 |
| 3 | 10 | 32675 | 13562 | 474164 | 33246 | 8 | 0 |

All cases close in about eleven seconds of CPU time.
