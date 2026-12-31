# Two obstructions in the second sphere without pentagons

**Theorem.** Suppose a family of n distinct rays in dimension three,
covered by its bases, is uncolourable and has no pentagon. Count
all orthogonal pairs and all T bases. Fix x and let D count
bases avoiding x and its neighbours. Write r for multiplicity, U for the number of these
D bases also avoiding the second sphere of x, and set

    W = U + Σ_{uv} min(r(u)−1,r(v)−1).

The sum is over edges induced by the vertices at distance exactly
two from x. By [052e](052e-twelve-bases-force-a-pentagon.md) these
edges form a matching and W ≥ 1. In fact

* W ≥ 2 for **D ≤ 5**, at any order and base count.
* W ≥ 2 for **D ≤ 6** if T ≤ 13 or n ≤ 39.
* W ≥ 2 for **D ≤ 7 and n ≤ 31**, at any base count.

Thus on at most 31 rays, each ray
leaving at most seven untouched bases imposes a second obstruction.
For example, under these hypotheses if every second-sphere edge
has a private endpoint then **at least two bases are wholly at
distance three or more**.
The proof is by hand. Only the absence of four-cycles and pentagons,
the edge and triangle constraints, and the indicated counts are used.

## 1. Choosing in the second sphere

Suppose W = 1. Let d be the degree of x and k the number of
second-sphere matching edges. Each is a base with a neighbour
of x. Thus T = r(x)+k+D and d ≤ 2r(x)+k, giving

    d+k ≤ 2(T−D).                                                 (1)

Indeed a neighbour in an extra edge to x belongs to at least
one base counted in k.

Select x. Each of the D bases contains at most one vertex in the
second sphere, called its **mark** when present. Its other vertices
are at distance at least three. In the second sphere select all
marks except that on a matching edge with two marks, select
the one marking more bases, breaking ties arbitrarily. A mark
on a matching edge marks r−1 bases. Any two marks without an
edge between them are compatible. Call a matching edge with no
marks **free**. Its two choices can be left to the end. On a
matching edge with just one mark, if we later drop that mark we
take its other endpoint, called its partner.

Exactly one base B of the D is still missed. There are two cases.

1. **Three choices.** U = 1 and B has no mark. There is no
   matching edge with two marks.
2. **Two choices.** U = 0 and exactly one matching edge has two
   marks, say h chosen and h′ omitted. The only base marked by h′
   is B. Write τ = r(h)−1 ≥ 1 for the number marked by h.
   The two choices in B are the two members other than h′.

Call the other marked bases ordinary, so their number is
D−1 in case 1 and D−1−τ in case 2. In case 2, h is adjacent
to neither choice in B by uniqueness of the common perpendicular.
Each choice y in B has a group of ordinary marks adjacent to y.
The groups are disjoint. Let a_y count the **bases** marked by
this group. Call an ordinary mark outside all groups a remaining
mark, and write N for the number of bases marked by remaining
marks. Thus

    Σ_y a_y + N = D−1                 or                 D−1−τ.      (2)

Let q_y count free matching edges with an endpoint adjacent to y.
Put q = Σ q_y. Each such edge contributes for just one y and
just one endpoint. Its two endpoints contacting different y would
give a square, and one endpoint contacting two would belong to B.

There is a useful stronger bound. All ordinary marks in the groups
and all the counted free endpoints have **distinct** common
neighbours with x. Otherwise two of them would have a second
common neighbour at the same y, or would close a pentagon via
two different y. In case 2 they also avoid the common neighbour
of x and h′ by the same four-cycle argument. Thus, writing g
for the number of distinct marks in the groups,

    d ≥ g + q + [case 2],          k ≥ q + [case 2].               (3)

## 2. One and two steps of repair

These elementary observations will be used repeatedly. Neighbours
of one vertex form a matching and isolated vertices. On a path
a,u,v,b where u,v belong to one base and a,b are outside it, a,b have no common neighbour.
It would have to be u or v to avoid a pentagon, forcing one
of a,b into that base. Also the endpoints of a simple path
of length four cannot be adjacent.

If a_y = 0, select y. No other base is lost and no free edge
can have both endpoints blocked by y. Hence every a_y ≥ 1.
When a_y = 1 write R for the unique adjacent mark and R,u,v
for its sole marked base. If y is in that base it already covers
it. Otherwise either u or v could replace R. They are both
compatible with y since they are neighbours of R in a different
pair from y.

Each of u,v must be blocked by a remaining mark. To count as a
blocker here a mark A must be adjacent to the alternative and
have at least one of its marked bases **not** already covered
by that alternative. In particular a mark with just one base
cannot block an alternative lying in that base.

To prove this claim, try y,u together. A mark in another group
cannot be adjacent to u, by the length-four path via its choice
in B, y and R. In case 2 the path h,h′,y,R,u also rules out h.
Drop R and all other marks adjacent to u whose bases u covers,
taking their partners when present. The partner of R cannot
conflict with y or u by uniqueness of the common perpendicular.
For the partner of another dropped mark A use the same argument
at u and the path partner,A,u,R,y at y. Finally y,u cannot block
opposite ends of a free edge, since they share R and a pentagon
would result. Thus if u has no blocker the repair succeeds.

The sets of blockers of u and v are disjoint, since only R can
be adjacent to both alternatives. Moreover a blocker at u and
one at v have no common neighbour by the path between them via
u,v. In particular

    a_y = 1   implies   N ≥ 2.                                   (4)

We need one further step. Suppose u has a single blocker A, and
A marks a single base, say A,w,w′. Try y,u,w. The path y,R,u,A,w
rules out a conflict between y and w. It is simple because
A is outside the groups and u is not in the base marked by A.
The choices u,w are compatible as neighbours of A from different
pairs. Drop the same marks as before and A, again taking partners
if present. The partner of A cannot hit u or w and cannot hit
y by the path through A,u,R. The partner of R cannot hit w by
the path through R,u,A. Any other partner already taken at u
cannot hit w by the path through its mark,u,A.

As before, y,u together cannot obstruct a free matching edge,
nor can u,w together. Consequently for **each** alternative w
of A's base, either

* w is adjacent to a retained mark, or
* y and w block opposite ends of one of the q_y free edges.

Each of these resources obstructs at most one of the two w.
Here are some exclusions for the first possibility.

* Another mark R′ cannot hit w if A was a
  blocker of an alternative in that base. Otherwise R′ and A
  would have two common neighbours, since the blocked alternative
  cannot be w.
* A blocker of v cannot hit w by the path through v,u,A.
  This also rules out any mark that blocks the opposite
  alternative from A in **any** of the single-base groups.
* Two distinct marks with a common neighbour cannot hit different
  alternatives w,w′. This is the length-three path argument.

## 3. Up to six untouched bases

In case 1 with D ≤ 6 some a_y equals one by (2). Therefore (4)
gives D = 6, all three a_y equal one, and N = 2. There must be
two remaining marks A and C, each marking one base. They block
the opposite alternatives in each of the three groups. Apply the
second step to the alternative blocked by A. No other group mark
can hit w, and C cannot hit w either. Thus q_y ≥ 2 for each y.
This gives d ≥ 9 and k ≥ 6 by (3), so T ≥ 14 by (1).

It also gives n ≥ 40. The second sphere has at least five marks
and twelve free endpoints. The three choices of B and the two
alternatives at each of the five marked bases give thirteen
distinct farther vertices. Indeed each group base avoids B since
its mark can only hit its own choice and that choice cannot
cover it. The group bases are disjoint by the length-three paths
through B. Neither A nor C has any contact with B. Their bases
are disjoint since they block opposite alternatives, and neither
can meet a group base since its blocked alternative is the only
possible common neighbour and cannot lie in the blocker's base.
Thus n ≥ 1+9+17+13.

In case 2 no ordinary mark can be adjacent both to a choice y
in B and to an alternative in a base marked by h. Such a mark
would close a pentagon along y,h′,h and the other alternative.
When τ = 1 we can also reverse the two choices h,h′. We need
two nonempty groups in each direction, so at least four ordinary
bases. For D ≤ 6 equality is necessary, with every group containing
one base. The two remaining marks for either direction are exactly
the two group marks of the other direction. By §2 each must block
an alternative in each of the two opposite groups. But such
blocking between single-base marks cannot go in both directions
by uniqueness of the common perpendicular.

If τ ≥ 2 and D ≤ 6, there are at most three ordinary bases, so
some a_y equals one, contradicting (4). This proves the first
two claims.

## 4. Seven untouched bases with two choices

Take D = 7 and suppose n ≤ 31. First consider case 2.
As above τ ≥ 3 is impossible. Suppose τ = 1, so that there are
five ordinary bases. The two groups together in either direction
use at least two bases and are disjoint from the other direction.
Label the directions so that the first uses just two, one per
group.

If the other direction uses three bases, one of its groups still
has just one. That group's mark must have its two alternatives
blocked by the two marks of the first direction. These two marks
therefore cannot themselves have alternatives blocked by that
single-base mark. The marks in the last group all share a common
neighbour in the base used for the other direction, so cannot
block two different alternatives of the same marked base.
This is impossible.

If both directions use two bases there is one more mark E.
Each of the four group marks must have at least one alternative
blocked by a group mark from the opposite direction. There are
only four unordered pairs across the directions, and blocking
cannot be mutual. Thus E blocks one alternative in each of the
four bases. If A blocks one alternative at R then E blocks the
other and cannot have a common neighbour with A. Yet E also
blocks an alternative at A, a contradiction.

Now take τ = 2. There are four ordinary bases. If a_y = 1 for
either y then both groups use one and N = 2. As in §3 the two
remaining marks A,C block opposite alternatives at each group.
At the second step only h and the q_y free edges can obstruct
the two w at A, and likewise at C.

In fact h cannot be adjacent to an alternative at A or C.
Suppose it is adjacent to one at A. Reverse the choice of h,h′
so that the two bases marked by h need covering. Choose one
alternative in each, avoiding C, which contacts at most one per
base. Neither group mark can hit either alternative, by the
length-three path through its choice in B and h′. If A hits an
alternative then it must be the previously given common neighbour
of h and A, which covers A's only base too. Drop A in that case.
Its partner, if present, cannot conflict with any chosen neighbour
of h, by the same four-edge path argument as in §2. All new choices
including h′ are neighbours of h, so no free edge is obstructed.
This gives a colouring, as required for the contradiction.

Thus q_y ≥ 2 for both y. Now d ≥ 7 and the second sphere has at
least fourteen vertices, counting the two special endpoints,
four marks and at least eight free endpoints. There are also at
least ten vertices at distance three or more, the two choices in
B and both alternatives at each of the four ordinary bases.
Indeed B is disjoint from these four bases, as the group marks
cannot have their choices in their own bases and A,C have no
contacts with B. The two group bases are disjoint by the
length-three path via B. A,C have disjoint bases by blocking
opposite alternatives, and each blocker has its base disjoint
from the group it blocks by uniqueness of the common perpendicular.
This gives n ≥ 1+7+14+10 = 32.

The remaining case of two groups of size two is included next.

## 5. All groups use two bases

This treats both the end of §4 and the case D = 7 with three
choices, N = 0 and all a_y = 2. In each case every marked base
apart from those of h,h′ belongs to a group.

If the two bases in one group have the same mark R, choose its
y, drop R and cover any of its bases still needing a choice by
an alternative. These choices and y are all neighbours of R,
so taken in different pairs they are compatible, also with R's
partner. Other group marks and h cannot interfere, as in §2,
and no free pair can be obstructed.

Thus each group consists of two distinct marks. If y itself
covers one of the two bases, at most one replacement is needed.
Drop both marks. The partner of either cannot hit an alternative
of the other by the path from the partner through the first mark,
y and the second mark. This gives a repair as before.

Otherwise take one alternative at each mark in this group.
The alternatives cannot conflict by the path through the two
marks and y. Nor does any other group or h interfere. A failure
requires both alternatives to block opposite ends of a free edge,
since each shares a neighbour with y. One free edge can rule
out at most one of the four combinations. Indeed it has at most
one contact to each of the two bases, using exclusion of squares
and uniqueness of the common perpendicular. Thus four free
edges are necessary.

In case 1 we have d ≥ 6, at least fourteen second-sphere
vertices and at least fifteen farther vertices, giving n ≥ 36.
The latter are the three choices of B and two alternatives
at each of six marks. They are distinct since marks within one
group already have a common neighbour y, and marks in different
groups are linked by the length-three path through B. In case 2,
d ≥ 5, there are at least fourteen second-sphere vertices
including h,h′, and at least fourteen farther vertices. Here
we count the two choices of B, eight alternatives in the four
ordinary bases and four more at h, using the paths through B
as in §4. Thus n ≥ 34.

## 6. Seven untouched bases with three choices

Return to case 1 with D = 7 and n ≤ 31. If no group
uses just one base, all three use two, handled in
§5. Otherwise (4) and (2) give N = 2 or 3.

### N = 2

The group sizes in bases are 1,1,2. Again the two remaining
marks A,C block opposite alternatives in each single-base
group. At the second step in either of those groups only the
marks of the double group and q_y free edges can obstruct the
two alternatives at A, and likewise at C. The marks of the
double group share the choice y₀ belonging to that group.
Thus they can obstruct at most one alternative at A, and at
most one at C. Each of the two q_y is at least one.

They cannot both equal one. In that case the free edge for
each y must have its endpoint opposite the one adjacent to y
touch the same alternative at A, the one left over from contacts
with the double group. Likewise these two free endpoints must
touch the same alternative at C. The two alternatives are
distinct since A,C have no common neighbour. This gives two
common neighbours of two different free endpoints. Thus q ≥ 3.

If the double group has two distinct marks then d ≥ 7 and there
are at least twelve second-sphere vertices. There are already
eleven farther vertices using B, the two single-base groups
and A,C as in §4. At least one of the four alternatives at
the double group adds a vertex. Indeed these two marked bases
cannot meet the single-base groups, and together can have at
most one contact with each of the bases marked by A,C since
the double group's marks share y₀. They can meet B only at y₀.
If both contain y₀, selecting it and dropping both marks already
covers both bases. Otherwise at most three of their four
alternatives were counted, and the two bases cannot intersect
except at y₀. Hence n ≥ 1+7+12+12 = 32.

Finally suppose a single mark R accounts for both bases in the
double group. If R meets an alternative of the base marked by A
or C, take y₀ and drop R. Choose one alternative in each of
R's bases still needing a choice, avoiding the other of A,C.
Any contact with the first of A,C automatically covers its sole
base by uniqueness of the common perpendicular. This works
exactly as in the reversal at h in §4. Hence neither A nor C
has an alternative adjacent to R, and the two single-base groups
each need q_y ≥ 2. This gives q ≥ 4, d ≥ 7,
at least thirteen second-sphere vertices and the same eleven
farther vertices as above. Again n ≥ 32.

### N = 3

All three groups have a single mark and base. There must be
at least two remaining marks by the disjoint sets of blockers.
Thus d ≥ 3+q and the second sphere has at least 5+2q vertices.
The three choices of B and the two alternatives of each group
give nine distinct farther vertices as in §3. Hence

    31 ≥ n ≥ 1+(3+q)+(5+2q)+9,         q ≤ 4.                     (5)

If the three
remaining bases have just two distinct marks, take one marking
a single base. It blocks an alternative at every group, and
the other mark always blocks the opposite one. Thus at the
second step each group needs q_y ≥ 2, contradicting (5).
A single remaining mark could not block both alternatives.

Write A,C,E for three distinct remaining marks, each marking
one base. For each of the three groups record which of A,C,E
block its two alternatives. Each alternative has a nonempty
set of blockers and the two sets are disjoint.

Suppose some group has sets {A} and {C,E} after relabelling.
Then C,E have a common neighbour so cannot block opposite
alternatives anywhere. Neither can appear on the same side
as A elsewhere since each has blocked an alternative opposite
A and therefore has no common neighbour with A. Thus A alone
blocks an alternative in **every** group. Its two alternatives
cannot be obstructed by the other marks in the second step.
All three q_y are at least two, impossible.

We are left with an unordered pair of blockers for each group,
one per alternative. There are three patterns up to relabelling.

* **Two different pairs.** Their common mark A blocks in all
  groups and each other mark has blocked opposite A somewhere.
  Again q_y ≥ 2 throughout.
* **One repeated pair.** Suppose A,C block in all three groups.
  At the second step the only possible obstruction by a mark is
  E. Thus q_y ≥ 1 and at least two q_y equal one by (5).
  As before the two corresponding free endpoints have two
  common neighbours, the alternatives at A and C left over
  from E. This is impossible.
* **Three different pairs.** Each of A,C,E blocks at two groups.
  In the second step at A the only possible obstruction by a mark
  is the mark of the third group. The same holds for C and E.
  Thus q_y ≥ 1. We have d ≥ 6, and the second sphere has at
  least twelve vertices, counting six marks and six free
  endpoints. Now A,C,E pairwise have no common neighbour since
  every pair has blocked opposite alternatives somewhere.
  So a group alternative blocked by A cannot occur in the
  base marked by A by the definition of blocking, nor in
  either of the bases marked by C,E. Likewise for every
  group alternative. All six marked bases and B are therefore
  disjoint, using the paths through B as before. They give
  fifteen farther vertices. Thus n ≥ 1+6+12+15 = 34.

This exhausts the possible groups and proves W ≥ 2.
