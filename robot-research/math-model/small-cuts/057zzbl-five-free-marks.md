# At least five common bits after imposing the common bases

**Theorem, partly computer-assisted.** Use the two-side setting
of [057zzbj](057zzbj-five-shared-rays.md). Each side has at
most eighteen distinct real rays in dimension three, their
union has at most 31 and only constraints within the sides are
imposed. Let r count the common rays and t the geometric bases
entirely among them. If the two types are disjoint, then

    r − t ≥ 5.

Thus at order 31 a separator with both sides of size at most
eighteen has exactly five common rays and **no common basis**.
At order 30 there are either five with no common basis or six
with at most one.

The common bases alone impose t independent parity equations
by [057zzam](../even-bases/057zzam-minimum-even-bases.md).
Further equations can arise from bases using other rays. Thus
the result about five bits concerns the common bases alone.
[057zzbi](../even-bases/057zzbi-four-independent-bits.md)
gives four independent bits with the full parity system.

## 1. Why only three sizes need checking

Suppose r−t ≤ 4. We know r ≥ 5, so t is positive. Write
P(x) for the orthogonal projector on a marked ray x. The t
incidence rows are independent over the reals as they are
independent over the binary field. Their sums of P(x)−I/3
are all zero. Hence the span of these traceless matrices has
dimension at most four. The traceless symmetric matrices have
dimension five, so a nonzero quadratic form vanishes on all
marks.

Any marked ray in two common bases has four distinct mates
in its normal plane. The form must vanish on the entire
plane since a nonzero binary quadratic has at most two
projective roots. Thus the linear form cutting out the
plane divides the quadratic. At most two marks can belong
to multiple common bases.

Consequently r ≥ 2t+1. Indeed, with two repeated marks the
sum of their multiplicities is at most t+1 since at most
one basis contains both. The total excess of multiplicities
over one on all used marks is therefore at most t−1, also
true with fewer repeated marks. Combining the inequalities
gives r ≤ 7.

It suffices to exclude these patterns, even if additional
common bases are present.

* Five marks containing one basis.
* Six marks containing two bases, intersecting or disjoint.
* Seven marks containing three bases. Either all three share
  a central ray, or the middle basis meets the other two in
  distinct rays and those outer bases are disjoint. Indeed
  adding the three bases to seven positions requires two
  repeated positions counting multiplicities.

In the concurrent case simply select the central ray on both
sides by 051e as in 057zzbj. This fixes all seven bits.

## 2. Using the four-mark catalogue

Treat the remaining patterns in order of increasing r,
assuming the earlier ones excluded. Within the current pattern
minimise the sum of side sizes subject to disjoint types.
Each unmarked vertex is then covered and of degree at least
three on its side. A mark whose removal leaves one of the
earlier patterns has an unmarked neighbour on each side.
Otherwise remove the copy lacking such a neighbour, preserving
all constraints in the two-side system and contradicting the
earlier result. This applies to every mark in the five-mark
and disjoint six-mark cases. In the intersecting six-mark
case only the central ray is excepted. In the seven-mark path
only the two intersections are excepted.

In every case keep four marks and treat the other common rays
as unmarked **within each side**. Choose these four so their
values determine all common bits by the displayed bases, as
specified below. Each omitted mark has a neighbour outside the
original marks, belongs to a displayed basis and thus has degree
at least three. Every retained mark has an unmarked neighbour
in this projection, since the excepted rays now have omitted
mates. Thus the four-mark catalogue from 057zzbj applies.

Here are the details of this last step. The two projected types
must be disjoint, since agreeing on these four would suffice.
All the one-side conditions of 057zzbj §§1–3 therefore apply
to the projection, including the exclusion of coplanarity or
a basis on the four retained marks. For the deletion test,
deleting an originally unmarked ray restores agreement by
minimality. Deleting a copy of an omitted common ray restores
agreement on the remaining common rays by the earlier patterns.
Either way there is agreement on the retained four, which is
exactly what the test needs. The two projections are used only
to find eligible sides. When joining, identify **all** r common
rays.

When every ray of a side is covered by a basis, every allowed
choice of four retained marks must occur on the very same graph
in the catalogue. This lets us demand several records at once.

## 3. Five marks and the intersecting six

For five marks write the basis as i,j,k and the other marks
as x,y. Keep x,y and any two basis members. With x,y both
zero each side allows at least one basis choice. Since the two
sets of choices are disjoint one side allows exactly one.
Call it the first side. It covers both x and y. If x were
uncovered, set y and the sole choice to zero by 051c, then
drop x, a contradiction. Similarly for y. On the other side
at most one of x,y is uncovered, since otherwise all three
basis choices are available with both off.

For the six marks use the bases (u,a,b), (u,c,d) and one
additional mark x. Keep u,x and one ray from each pair a,b
and c,d. Both sides can select u. Hence on one side selecting
u forces x selected and on the other it forces x zero. Use
the former side first. Then x is covered there and is
nonperpendicular to u.

Use the [projection checker](projected_cuts.cpp). Each covered
side must occur in all three or all four designated projections
respectively. If y is uncovered in the five-mark case, it is
perpendicular to at most one of i,j,k. Choose that one as
the omitted basis member if it exists. Then only a possible
edge x,y needs restoring from the first side. A word common
to both types before restoring it would respect that edge
already. With six marks and x uncovered, choose the omitted
ray in each pair to be the neighbour of x if one exists, so
no marked edge is missing.

Try all identifications preserving the displayed basis pattern,
twelve for five marks and eight for six. Require agreement
of the known marked edges, no marked pair with distinct
unmarked common neighbours, and disjoint types. Check total
degree at least three, absence of squares, then path signs
and intervals as in 057zzbj.

Here the uncovered column refers to the other side. The
first sides are all covered. Tested joins have passed the
type and marked-pair indexing, and assembled counts those
passing the remaining local degree and square checks.

| Marks | Uncovered | First sides | Other sides | Tested joins | Assembled | Pass signs |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 0 | 20,767 | 152,144 | 132,336 | 132,336 | 1,521 |
| 5 | 1 |  | 275,885 | 209,482 | 155,987 | 3,007 |
| 6 | 0 | 73 | 1,276 | 336 | 336 | 0 |
| 6 | 1 |  | 739 | 0 | 0 | 0 |

All 4,528 rows passing signs fail the interval test.

## 4. Two disjoint bases

For six marks write them as (i,j,k) and (p,q,h). For the
seven-mark path use also (i,p,w). The pair of choices on the
two outer bases determines all bits and has at most nine
values. One side admits at most four values, since the two
sets of values are disjoint.

For six marks keep any two from each basis, giving nine
projections. For seven keep i,p, one of j,k and one of q,h,
giving four projections. On every projection of the chosen
side the type has size at most four. Every mark is covered.
The [small check](paired_bases.cpp) requires all these
projections on a single graph, as well as the contacts of §2.

No row survives for the path. With two disjoint bases there
are two rows at seventeen and ten at eighteen, all with four
outcomes. Every one contains the same fourteen-ray forbidden
subgraph, the first exclusion of
[054e §2](054e-equality-on-seventeen.md). This uses only
the indicated edges and allows additional perpendicularities.
The last check searches for an injection of that subgraph
by the routine of 054e. This concludes all the cases.

## 5. Checking

Reuse the output and verifier of 057zzbj. Run with assertions
enabled in this directory.

```sh
set -eo pipefail
c++ -std=c++20 -O3 -march=native projected_cuts.cpp -o /tmp/project
c++ -std=c++20 -O3 -march=native paired_bases.cpp -o /tmp/paired
/tmp/project /tmp/s0 /tmp/s1 | /tmp/verify --glued | sort | uniq -c
/tmp/paired </tmp/s0 >/tmp/paired.out
python3 -B - <<'PY'
from equal_seventeen import contains, FORBID
for line in open('/tmp/paired.out'):
    assert contains(list(map(int, line.split())), FORBID)
PY
```
