# Separation of the targets of private cubic rays at eleven bases

Let G be an uncolourable family of real rays in dimension three,
with all perpendicular pairs and all geometric bases imposed.
Assume there are exactly eleven bases. Discard rays outside the
bases. Call a ray private if it occurs once and a centre if
it occurs twice. These are all possibilities by
[027c](../zero-arcs/027c-nine-required.md). No assumption of
ray-criticality is needed.

For a private ray a of degree three write A for its base and
draw **a → x** to its unique extra neighbour. Call x its target.
The following hold at every order.

1. The targets are distinct and all their neighbours are private.
   Each target's **base mates have degree at least four**.
   A cubic private target must point back to its source.
2. Targets of sources in **different bases have disjoint
   neighbourhoods**. No two targets belong to the same base.
   A centre target is an isolated edge in the graph on bases
   joined at common rays.
3. For nonadjacent sources in different bases, either target can
   be selected while the other is omitted on deleting both source
   bases. They cannot both be omitted there.
4. Any three pairwise nonadjacent sources in three distinct bases
   have targets **outside any common plane**.

These give endpoint and branching restrictions before any colouring
search. The proof uses the lower bounds for forcing a zero or one
of [057c §2](../type-costs/057c-one-and-two-terminal-table.md).
In particular, at most eight listed bases permit every prescribed
one, at most nine permit every prescribed zero, and ten always
admit a colouring. During a deletion keep every perpendicular pair
and just drop the requirement to hit each deleted base.

## 1. One source

By [058 §4](../neighbourhood-types/058-deleting-a-closed-neighbourhood.md),
deleting A forces x to one. Indeed a colouring with x zero could
restore A, selecting a if needed. Hence every neighbour of x
other than a occurs in at most one remaining base. None belongs
to A since this would complete the extra pair a,x to a triangle.
This proves the claim on private neighbours.

Distinct sources cannot point to the same x. For sources in one
base their common normal belongs to it. For sources in different
bases, drop both bases. Assign x zero in the remaining nine.
If the two sources were adjacent they would form a triangle with
x on an extra pair, impossible. Select each source as needed after
turning both off. No other base is affected.

Let F be any base containing x and f either mate of x there.
Deleting **A and F** forces f zero. Otherwise the selection of f
would already hit F and give a colouring missing x on the ten
bases outside A. Thus f has no remaining base by the nine-base
threshold. It must have at least two extra neighbours. With
at most one we could assign that neighbour zero on the nine
remaining bases, then select f. This proves the new degree bound.

When x itself has degree three, it must be private, and its sole
extra neighbour is a. This gives a mutual pair. When x is a centre,
none of its four mates is a centre or a cubic ray. Further, x
needs at least two extra neighbours. Otherwise drop both bases
through x, put its sole extra neighbour zero, give its private
mates zero and select x.

## 2. Two or more source bases

Let a → x and b → y have different source bases A,D. If a and b
are adjacent these are the two directions of a mutual pair, and
x,y have no common neighbour since their edge is extra.

Otherwise drop A,D. If x,y could both be zero, turn off both
sources and restore each as needed. This works even if the two
bases share a ray. Hence 00 is forbidden on x,y by the remaining
nine bases. Each of 10 and 01 occurs since either zero can be
prescribed separately. Both targets must still occur in bases,
since an unused ray can be switched off. Their common normal
cannot belong to any of these nine bases. Selecting it and
dropping its bases would require a prescribed one on at most
eight bases, giving both zeros.

Nor can a common neighbour lie in A. The only possible neighbour
of x in A is a. If a were also a neighbour of y, then y would be
a mate of a in A since a's only extra neighbour is x. But the
mates of a target cannot be cubic by §1. The same argument applies
to D. This proves the claimed disjointness. A common base for
x,y would give a common neighbour. When the source bases are
the same, the targets are simultaneously forced to one after
deleting that base, so they too cannot be in a common base.

More generally let a family of pairwise nonadjacent sources use
different bases. Dropping their bases forbids all zeros on the
target list by simultaneous restoration. For three sources this
leaves eight bases. Their targets cannot be coplanar since
selecting the common normal would suffice.

One can also use the quantitative estimates of
[027e](../zero-arcs/027e-propagating-margins.md).
For k such sources every unit vector p satisfies

    max over their targets x of |p·x|² > d(11−k),

where the first four values, for k = 3,4,5,6 respectively,
are 1/3200, 1/33, 1/20, 37/400. Otherwise select an independent
set on the remaining bases with squared projections greater than
the threshold. Giving all other rays zero violates the forbidden
all-zero clause.

## 3. Counts through order thirty

Suppose now that G has at most thirty rays. By
[055d](055d-three-forced-winners.md), each base has at most
two sources. Write

* d for the number of sources and b for the number of bases
  with two sources,
* t for the number of centre targets, μ for the number of
  unordered mutual pairs,
* L for the number of bases without centres and P for the
  number of private rays.

Then

    d−t ≤ L,         2d−b+t−2μ ≤ 11,         4d+2t−2μ−b ≤ P.

Indeed each private target uses a separate base without centres.
The targets use d+t bases and the sources d−b bases. By the
degree bound in §1 the only coincidences are at mutual pairs,
two per pair. For the last inequality, private targets outside
mutual pairs have degree at least four, mutual targets have
degree three and centre targets have degree at least six.
All their neighbours are private. Two targets can share a neighbour
only for the b pairs from a common source base, and even then
can share at most one by uniqueness of the common normal.

In fact the induced graph on targets consists of **paths on
at most four vertices**, including isolated vertices. Every two
targets at the ends of a path of length two come from the same
source base by §2. Hence the maximum degree is two, there is no
path on five distinct vertices, and neither a triangle nor a
square is possible.

A mutual pair forms an isolated two-vertex component, since
its members have no target among their mates. On a path of
three or four targets the source bases alternate between two
distinct bases. After dropping those two bases the bits on the
path must alternate too. Indeed consecutive targets cannot be
selected together and by §2 cannot both be zero. Both alternating
patterns occur because nine bases permit either prescribed zero.

## 4. Example at the eleven-base path

For [line 3](../flat-data/flat11.txt) on 29 rays, the four
centres in order form a path under sharing a base. No extra
pair can join centres, since this would give a triangle on an
extra pair or a square. No centre can be a target either.
Thus a private cubic ray can send its only extra pair solely
to a private ray in a loose base, with **no** centre extra
neighbours and **neither** mate cubic.

This also restricts saturations in the notation of
[031c](../flat-continuation/031c-bases-and-ends.md). A centre
with k = 4 can contact a private ray outside its own bases by
an extra pair only if the latter has k ≤ 3. That private ray
has at least two extra neighbours because it points to no centre
as a cubic. Its k counts at least two extras and the extra
centre again, so it has no centre mate. Consequently the two
end centres of the path cannot both have k = 4. They have no
common centre mate, and Rule V at equality would require an
extra pair to a private mate of the other centre.
