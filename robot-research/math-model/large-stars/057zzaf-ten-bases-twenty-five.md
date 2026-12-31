# Ten geometric bases cannot force a one on 25 real rays

**Theorem, computer-assisted.** On at most 25 distinct real
rays in dimension three with at most ten geometric bases,
**any prescribed ray can receive zero**. Impose all
perpendicularities and require one selection per basis.

Thus a forced one on at most 25 rays requires at least
eleven geometric bases. Equivalently a system of ten
geometric bases needs at least 26 rays to force a one.
The previous bound for this problem was 25 in
[056bq](../base-types/056bq-ten-forcing-one.md).
The two-centre argument of
[057zzad](057zzad-ten-bases-two-centres.md) is not needed.

The search first enumerates the perpendicularities in the
twenty rays away from the prescribed ray and its two bases.
There is then a four-cycle test on sets of rays that can
serve as neighbours of its four mates. Determinant signs
are effective both before and after this test.

## 1. Eight bases and two wings

Suppose u must receive one. As in
[056bp12](../base-types/056bp12-one-repair-per-mate.md),
we have exactly 25 rays, ten bases, two bases through u
called wings, and four private mates of u. Here private
means occurring in exactly one basis. Indeed nine bases
permit any one zero by
[057c](../type-costs/057c-one-and-two-terminal-table.md)
and 056bq rules out at most 24 rays with ten bases.
Any uncovered ray could be deleted and restored at zero.
By [056bp5](../base-types/056bp5-two-wings-at-most.md)
u occurs at most twice. Each neighbour of u is private,
since selecting a repeated one would leave at most eight
bases to meet by
[027c](../zero-arcs/027c-nine-required.md).
If u were private, its basis could be removed, losing
three rays. Either mate could be selected while meeting the
remaining nine bases on 22 rays by
[056bz](../base-types/056bz-nine-on-twenty-two.md).

Write R for the remaining twenty rays, covered by eight
bases called rows. Call a perpendicularity outside a
basis an extra edge. We ignore any extra edges at u
since the issue is whether u can receive zero. We retain
**every** edge within R and to the mates.

Let r(x) count the occurrences of x in the rows. Use
[056bp7](../base-types/056bp7-the-other-repeated-rays.md)
and [056bp6](../base-types/056bp6-two-wing-budgets.md).

* Every r is at most three. With four excess occurrences
  the lists of repeated multiplicities are 2222, 322 or 33.
* At every slot x of a row B there is a blocker in R,
  meaning a perpendicular neighbour in a row disjoint
  from B.
* At least thirteen disjoint pairs of rows have a
  perpendicularity between their slots.

The incidence graph of rows and repeated rays is a
forest. A shortest cycle would use two, three or four
repeated rays. Two would give two bases with a common
pair. Three would give a triangle of repeated rays
forcing all three bases to coincide. Four would give a
square of rays, impossible by uniqueness of the common
perpendicular.

## 2. A four-cycle of neighbour sets

For each wing mate v let A(v) be its set of neighbours
in R. These four sets are nonempty by 056bp6. They are
disjoint since u is already the common perpendicular of
any two mates. Within one set no two rays have a common
neighbour in R. They cannot be adjacent either, since v
has only one basis. The union of the two sets in one
wing is independent by exclusion of squares.

Each A(v) has size at most four, since the degree of v
is at most six by
[037](../prescribed/037-horizontal-choice.md).
The sum of r over A(v) is at most five, with every term
at most two by 056bp12. These latter bounds come from
prescribing v at one and omitting its wing, leaving nine
geometric bases which forbid this prescription.

For a fixed graph on R list its colourings, i.e.
independent selections meeting all eight rows. At least
one exists by 027c. Call two candidate neighbour sets
partners if they are disjoint and every colouring meets
their union.

**Each set in one wing must be a partner of both sets
in the other.** Otherwise choose the two corresponding
mates, one in each wing. They are nonorthogonal and a
colouring avoiding their neighbours gives u zero.

Thus we need a four-cycle in the graph of partners with
opposite sets having independent union and being
disjoint. Conversely these partner requirements suffice
to force u, given a real placement and the stated
incidences. No other constraints between the wings
enter the colouring problem with u zero.

## 3. Restrictions on the four-cycle

For a slot x of B count its distinct blockers in R
as defined in §1. Call it low in B if it has only one.
Take one vertex A of the four-cycle, belonging to mate
v, and call its two partners C and D.

Omit the wing of v and prescribe v at one. Among the
other nine bases, the following are binary pairs after
deleting the slots perpendicular to v.

1. The two mates with sets C,D in the other wing.
2. In each row meeting A, the two slots outside A.

By 056bp12 at most one pair has an endpoint lacking
two distinct active blockers. For pair 1 such a
deficiency occurs if C or D is a singleton. For any
pair of kind 2 there is a deficiency if a low endpoint
is outside C and D. Indeed only the two mates of pair 1
can supply an additional active blocker in the nine
bases. This gives a test at every vertex of the
four-cycle.

In particular, when forming A, two rows meeting A
cannot each have both their other slots low. In each
such row at most one of those slots could belong to
C or D, since their union is independent. This early
test remains valid on enlarging A. A new member of A
cannot lie in a row already meeting it.

Write H for the union of the four sets. If a private
x outside H has a sole extra neighbour y in R, draw
an arrow from x to y. Require the following.

* Its target is outside H. Otherwise prescribe the mate
  neighbouring y at one. Omit its wing and the row
  containing x. Use 027c on the eight other bases,
  restore the wing and choose x if its row is missed.
  Since u and y are zero this gives a contradiction.
* Two arrows have different targets. Their sources
  would be in different rows, since otherwise the
  target completes a basis with them. Omit both rows
  and prescribe u and the target zero by 027c with
  their common perpendicular. Restore the two sources
  as needed. They are compatible as both point only
  to the target.
* If the target is private, neither other member of
  its row can be an arrow source. Otherwise omit the
  rows of the two sources and prescribe u and the
  second target zero as above. Keep the first target
  zero, possible by privacy. Restore the two sources
  as needed. Again they are compatible since the
  first points only to the first target.

In these restorations, a ray exclusive to the omitted
bases may simply be set to zero unless needed. The
auxiliary common perpendicular is used only for the zero
prescription. These arrows are on rays, including arrows
to repeated targets. Compare the slot arrows in
056bp6 §3.

## 4. Determinant signs

Choose arbitrary oriented unit representatives. For
each two-edge path a,x,b use the sign of

    det(a,x,b).

The determinant is nonzero since a,b are distinct
rays perpendicular to x. Record one unknown per
unordered pair of endpoints with a common neighbour,
using increasing endpoint order. Reverse order negates
the sign. There is only one possible middle vertex.

For every path a,x,y,b with a distinct from y and
b distinct from x, including a = b, we have

    a·b = det(a,x,y) det(x,y,b).

Indeed in the frame x,y,x×y only the components along
x×y contribute. Thus the product signs agree across
all paths with the same unordered endpoints. At a = b
the product sign is positive. Code negative signs by one
and apply Gaussian elimination modulo two. In the
checker `Linear` uses column zero for the constant.
Each equality adds at most four unknowns, with repeated
ones cancelling. Compare
[057zv §4](057zv-all-eleven-in-the-active-obstruction.md).

This test requires no assumption that all perpendicularities
have been listed. We can therefore use it both on R alone
and after adding the wings without the extra edges at u.

## 5. Enumeration and symmetry

The [checker](one_ordinary.cpp) assigns the repeated
rays to subsets of the eight rows successively, joining
distinct components of the incidence forest. It allows
at most three slots per row, quotients by permutations
of the rows and equal-multiplicity labels, then fills
the other slots with private rays. This gives fifteen
patterns.

Starting from the edges in the eight bases, add extra
edges only at distance at least four. A shorter distance
would give an unintended triangle or a square. Each
added edge xy supplies blockers at every occurrence
of x and y, since every row at x is disjoint from every
row at y. An intersection would complete a basis on xy.
First branch on any still required blocker with fewest
available edges. Once all required blockers are present,
test the graph and also try every further edge. In each
list of alternatives ban previous siblings when trying
a later entry. Following the first available edge of
a target graph in each list reaches that graph.

For symmetry record a 28-bit mask of the disjoint
pairs of rows having a contact. The initial mask can
include contacts from edges in a third basis. An extra
edge xy adds r(x)r(y) distinct bits, since two disjoint
bases have at most one perpendicularity between them.
Require the least mask under row permutations preserving
the repeated incidence sets up to permutation. For a
partial graph the union with all possible further bits
bounds every completion from above. If some permuted
upper bound is already smaller than the current mask,
the branch can be dropped.

Independently, two vertices interchangeable by a swap
in the starting graph are ordered by their lists of
adjacencies, ignoring each other. At the smallest
different column, the higher-numbered vertex must
carry the edge. These swaps exchange private slots
of one row and preserve the mask. A least row-major
upper triangle of the adjacency matrix within those
swaps satisfies all comparisons. During construction
apply a comparison only when its first difference is
settled.

Apply the strict projection tests of
[051k §4](../connectivity/051k-degree-four.md) during
construction, then §4 here on each candidate R.
Generate the sets and four-cycles of §2 with the
restrictions in §3. The 64 sampled colourings in
the code only accelerate the partner test. Every
surviving pair is tested against all colourings of R.
Take the least indexed set first and order its two
partners to account for the symmetries of the wings.

On the combined graph apply strict projections and
the determinant signs again. Test the ordered quadrant
condition of 051k §5 at u, allowing unrecorded extra
edges at u exactly as in that proof. Finally apply the
[squared-cosine interval tests](../squared_intervals.hpp)
at depths 1, 8 and 34.

## 6. Reproduction

From this directory use C++20 with assertions enabled.
The renamed old entry point may generate a warning.

    g++ -std=c++20 -O3 -march=native one_ordinary.cpp -o /tmp/one-ordinary
    /tmp/one-ordinary

The two optional arguments are the first and last
pattern numbers inclusive, so `1 7` and `8 15`
reproduce the two batches used here.

The first two counts are graphs on R passing the symmetry,
contact-count and strict projection tests (`can`) and also
the determinant signs (`R`). The next counts are four-cycles
formed (`quad`), passing §3 (`arrows`), passing strict
projections and signs on 25 rays (`sign`), passing the
ordered quadrants (`intervals`) and surviving all tests
(`open`). The two runs took 1495 and 76 CPU seconds
rounded up.

| Pattern | can | R | quad | arrows | sign | intervals | open |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1639289 | 424915 | 6317053 | 1136743 | 2 | 1 | 0 |
| 2 | 438167 | 92006 | 1631117 | 243628 | 0 | 0 | 0 |
| 3 | 16027611 | 5520808 | 37046407 | 2668224 | 6 | 5 | 0 |
| 4 | 18806122 | 5908841 | 15456336 | 590862 | 1 | 0 | 0 |
| 5 | 3274056 | 804318 | 5264657 | 369080 | 0 | 0 | 0 |
| 6 | 8071814 | 2224915 | 4439896 | 146832 | 0 | 0 | 0 |
| 7 | 1264625 | 329432 | 186769 | 2908 | 0 | 0 | 0 |
| 8 | 2156 | 544 | 58256 | 9360 | 0 | 0 | 0 |
| 9 | 434707 | 170714 | 716396 | 30486 | 0 | 0 | 0 |
| 10 | 362420 | 116803 | 22545 | 112 | 0 | 0 | 0 |
| 11 | 598846 | 184259 | 1964165 | 188651 | 1 | 1 | 0 |
| 12 | 233074 | 75656 | 469771 | 15132 | 0 | 0 | 0 |
| 13 | 486017 | 162379 | 8695 | 55 | 0 | 0 | 0 |
| 14 | 460 | 340 | 19432 | 384 | 0 | 0 | 0 |
| 15 | 13623 | 5035 | 0 | 0 | 0 | 0 | 0 |
| All | 51652987 | 16020965 | 73601495 | 5402457 | 10 | 7 | 0 |

## 7. A stronger count for the predecessors of a cubic ray

Consider a ray-critical KS family of order n with T
geometric bases. As in
[056bh §1](../base-types/056bh-cubic-arrows.md) start
from a target y of an arrow, i.e. a private cubic ray's
only neighbour outside its basis. Mark the source bases,
then also bases pointing into a private slot of a marked
basis, never using y as a source. Denote the resulting
set of bases by P.

Suppose |P| = T−10. The ten remaining bases force y to
one, and they are all the geometric bases on their union
since each marked basis lost its private source. If
p(B) counts the private slots of B and d counts the
shared rays all of whose bases are in P, we now obtain

    Σ_{B in P} p(B) + d ≤ n−26.                                (1)

This improves the previous right hand side n−25. In
particular, through 30 rays the bound |P| ≤ T−10 can
be attained only through T = 14, and through 29 rays
only through T = 13. At thirteen bases on 29 rays,
any three marked bases must each have just one private
slot and every shared ray must occur outside the three.
The same is true of four marked bases at fourteen bases
on 30 rays.

At twelve bases on 29 or 30 rays, every ray is private
or ordinary by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
Join bases having a ray in common. If P consists of
two bases A,B their degrees i,j in this graph are at
most two. Inequality (1) becomes

    i + j − [A,B adjacent] ≥ 32−n.

Consequently on 29 rays the two degrees are 2,1
or 2,2 in either order. The 2,1 pair must be
nonadjacent. On 30 rays a loose basis in such a pair
requires degree two at the other basis.

For two arrows going directly to y, row intersections
cannot use either of the source bases to reduce the
multiplicities of the mates of y. A source basis
meeting a basis at y would complete a triangle on the
extra edge. Thus if y is private its basis is loose,
and if y is ordinary its two bases meet only each
other. Indeed in the residual ten every neighbour of
y is private by 027c. This supplements (1) with
the position restriction from 056bh §1.

**Equality in the loss per source.** More generally, suppose
|P| = T−10 = n−26. Then all the following hold.

1. Every marked basis contains its source and two shared
   rays. **Every marked basis points directly to y.**
2. The marked bases are pairwise disjoint. The bases
   through y are one loose basis or a bowtie disjoint
   from all other bases.
3. In the residual ten there is a matching of |P| extra
   edges between rays nonorthogonal to y, with y in
   the plane of every matched pair. None of their ends
   is perpendicular to any neighbour of y surviving in the ten.

Indeed there is no spare private slot by (1). An indirect
step cannot point to an earlier designated source, since
that source's only extra edge already goes to y or to
a still earlier slot. The rule excluding y as a source
is used here. The same argument shows that **any**
indirect step needs a spare private slot in an earlier
marked basis. In particular at twelve bases on 29 rays
an indirect step requires the degree-one basis first
and the degree-two basis second.

Two direct source bases meeting in z would give the
two sources two common perpendiculars y,z. This proves
disjointness. Every surviving neighbour of y is private
in the ten, and each omitted basis already contains the
only neighbour of y it can contain. The asserted form
of the bases at y now follows by 056bp5. Write each
omitted basis as (x,a,b) with source x. Both a,b survive
by (1), and their unique completion x is gone. Thus
ab is extra and y lies in its plane since y is
perpendicular to x. The unique common perpendicular of
a and y is x, and similarly for b, proving the last
claim.
