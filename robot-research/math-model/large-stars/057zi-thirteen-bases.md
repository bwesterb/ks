# Four occurrences require more than thirteen bases

**Theorem, computer-assisted.** A ray-critical uncolourable family
of at most thirty distinct real rays in dimension three with
thirteen geometric bases has **no ray occurring in four bases**.
Require every perpendicular pair and every geometric basis.
By [027c](../zero-arcs/027c-nine-required.md), a ray can
occur at most four times here. Thus the new upper bound is
**three**.

The calculation treats two types of frame. In the first type,
the common normal of rays with four and three occurrences leaves
just six untouched bases. This puts the threefold ray on one of
three prescribed pair contexts. In the second type, every
threefold ray is perpendicular to the fourfold ray and we can
use a basis through the latter as frame.

## 1. Three cuts

Suppose X occurs four times. Denote the order by N. Every ray
occurs in some basis by criticality. Write r for multiplicity,
d for perpendicular degree and m for the number of extra
neighbours. Perpendicular rays are mates if in a common basis
and extra neighbours otherwise. Use

    k(v) = Σ over mates u of (r(u)−1) + Σ over extra neighbours u of r(u).

A basis is untouched at v when none of its members is perpendicular
to v. At a present v its count is t(v) = 13−r(v)−k(v).
Use these earlier results.

* Every other ray occurs at most three times by
  [057zg](../azimuth-order/057zg-two-ray-multiplicities.md).
* Every direction v has t(v) ≥ 6 by
  [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
* There must be **three cuts** at X. These are the bases among
  the remaining nine with one ray perpendicular to X. Their count
  is k(X) ≤ 3 and
  [056as](../base-types/056as-two-cuts-at-a-fourfold-ray.md) excludes fewer.

Call rays perpendicular to X horizontal. All other rays except X
are active. A cut is a pair context (h,v,w) with h horizontal and
v,w active. Prescribing X at one leaves the nine bases away from
X to be met by active rays only, which is impossible. By
[027c](../zero-arcs/027c-nine-required.md) every eight can be met.

Let H count the mates of X shared with a basis away from it and
E its extra neighbours. At least two distinct horizontals occur
in the cuts by 056as §1, so 2 ≤ H+E ≤ 3. The nine bases cover
N−9+H rays on which there are no other geometric bases. By
[056bm](../base-types/056bm-external-zero.md) they cover at least
22 rays. Thus H ≥ 31−N and N ≥ 28.

## 2. A threefold active ray

Suppose W is active and r(W) = 3. Let h be the common perpendicular
of X and W. Their seven bases are touched at h, so t(h) = 6.
If h is present, all its bases contain X or W. Apart from X and W
its neighbours are private mates, where private means multiplicity
one. Indeed any other occurrence of a neighbour contributes an
eighth touched basis.

By [056y (1)](../base-types/056y-the-cost-of-a-common-mate.md),

    6 = t(X) ≥ 7 − [h mates X] − [h mates W].

Consequently h is present. If it is a mate of X and an extra
neighbour of W, equality holds at X. This would require one
further contribution at h besides W and the mates of h in the
basis with X. That is impossible. Thus h is a **mate of W**.
In particular every threefold active ray occurs in a cut.

Use axes X,A,h in order. As in 056as a plane normal of label i
is a non-axis ray perpendicular to axis i. An interior ray
has no zero coordinate. A side of label i is a basis missing
the axes with one plane normal of that label and two interiors.
The counts sᵢ of sides and g of entirely interior triples are

| Case | Bases at h | Axes present | s₁ | s₂ | s₃ | g |
|:---|:---|:---|---:|---:|---:|---:|
| C | (h,W,D) | X,h | 2 | 0 | 2 | 4 |
| D | (h,W,D), (h,X,A) | X,A,h | 2 | 1 or 2 | 2 | 4−s₂ |

Here D is private and A, if present, is private. There are four
pairs of plane 1 normals from X in C and three in D. Neither
case has a pair of plane 2 normals. The only plane 3 normals are
W and D since h has no other neighbours in their plane. W uses
both sides of label 3. The two cuts besides (h,W,D) supply the
sides of label 1. Of the eight bases missing the axes, this
leaves four. In C the frame is unlisted, so all four must be
interior by the [frame lemma](../../notebook/23-sharper-rules.md).
In D, A needs an extra neighbour by criticality, and t(A) ≥ 6
gives s₂ ≤ 2.

## 3. No threefold active ray

By [056ar](../base-types/056ar-transferring-nine-bases.md) the nine
bases have at most three active rays occurring twice. Their 24
active slots thus need at least 21 rays. As there are N−9−E,
this forces N = 30, E = 0 and exactly three active twofold rays.
Call any twofold ray ordinary.

Choose a basis (X,Y,Z) maximising r(Y)+r(Z). Put Y first with
r(Y) ≥ r(Z). By [056e](../base-types/056e-seven-through-thirty.md)
the sum r(Y)+r(Z) is at most four. Each cut uses a mate of X.
This gives the three cases below. Use X,Y,Z as the axes in order.

| Case | r(Y) | r(Z) | Cuts at mates of X | Bases L missing axes | s₁ | s₂,s₃ |
|:---|---:|---:|:---|---:|---:|:---|
| E | 3 | 1 | two at Y, one at an ordinary mate | 7 | 1 | 1 each |
| F | 2 | 2 | one at each of three ordinary mates | 7 | 1 | 0 or 1 each |
| G | 2 | 1 | as F, on three separate bases through X | 8 | 2 | 1 or 2 each |

Indeed L = 11−r(Y)−r(Z), each sᵢ ≤ L−6 by 057zh
and s₁ = 3−(r(Y)+r(Z)−2). If Z is private then the frame
is essential, so each sᵢ is positive as in 057zh.
The sides of label 1 use only existing pairs of normals
at X since E = 0. In G choose the frame with as many ordinary
active mates of Y as possible, then largest k(Y)+k(Z) among ties.

## 4. Local tests at X

Keep all extra pairs. At an active v write kₐ(v) for k(v)
counting only active neighbours, and ε(v) = 1 if v lies in a cut,
zero otherwise. The proof of 056ar §1 gives

    kₐ(u)+kₐ(v) ≤ 8                on every active extra pair,
    r(v)+kₐ(v) ≤ 5+ε(v).

Indeed the proof there works with the whole active problem before
minimising. If ε(v) = 0 then r(v)+k(v) ≤ 5 unless v has an
extra edge to a mate of X, in which case the bound becomes six,
by 056y (1).

In a cut (h,v,w), if r(v)+kₐ(v) = 6 then

    kₐ(w) ≤ r(v)+1,       r(h) = 1+[h mates X],       r(v)+r(w) ≤ 3.

The first two conditions are 056ar (3) and its proof. For the last,
equality at v requires one further unit of k(h) beyond X and the
two mates v,w by 056y. Thus

    r(h)+k(h) = r(h)+(4−[h mates X])+r(v)+r(w)−2+1
              = 4+r(v)+r(w) ≤ 7.

### At most one low pair

For an active choice v in a basis B of the nine count distinct
perpendicular active rays occurring in a basis disjoint from B.
The count is positive by
[056ac §1](../base-types/056ac-directed-contacts.md). In particular
if v has no shared active mate outside B then v needs an active
extra neighbour.

In a cut (h,v,w), the count at v consists of m(v) plus its shared
active mates outside the cut. Indeed v has the unique horizontal
neighbour h. Any extra neighbour occurs only in bases disjoint
from the cut. A mate outside the cut occurring twice or more has
an occurrence disjoint from it, by uniqueness of the common
perpendicular. Call a cut low if either endpoint has count one.

Here **at most one cut is low**, by the following extension of
[056ab](../base-types/056ab-one-low-pair.md). Use c for the number
of active contacts, counting a perpendicular pair once if the
rays can occur in two disjoint bases of the nine. Let U count
disjoint pairs of these bases without any active contact.
Let r′ be multiplicity within the nine and put

    J = Σ over their rays v of binom(r′(v),2),
    M = Σ over active rays v of (r(v)−1) times its number of active extra neighbours.

Two disjoint bases have at most one contact. An extra pair u,v
supplies r(u)r(v) different pairs of disjoint bases. This costs
at least (r(u)−1)+(r(v)−1) beyond its one contact. Thus

    c + U + M ≤ 36−J.

In all cases J+M ≥ 5. There are at least three repeated active
occurrences since the 24 slots use at most 21 rays. A threefold
active ray costs three in J. With four repeated occurrences and
a threefold ray already J ≥ 5. With just three and a threefold
ray, the one other shared active ray is ordinary. The threefold
ray needs an active extra neighbour by 056ac since it can have at
most one shared active mate, so J+M ≥ 4+2. With no threefold ray
the three shared active rays of §3 join pairs among the nine bases.
Their three edges form a forest since a triangle of distinct
joining rays would identify the bases. At least two edges meet
leaves. Each corresponding ray needs an active extra neighbour,
giving J+M ≥ 3+2.

A low cut B has at least two bases disjoint from B with no
geometric contact by [Rule B](../../notebook/23-sharper-rules.md).
Indeed one endpoint has at most one side ray relative to B
since each such ray contributes to the count at that endpoint.
These disjoint bases lie among the nine as every basis through
X touches h. Two low cuts therefore force U ≥ 3, since only
their mutual pair could be counted twice. This gives c ≤ 28.
But two low cuts need c ≥ 29 by
[056ae §1](../base-types/056ae-blockers-on-both-sides.md).
This proves the claim.

## 5. Generating the frames

Use [star_frames.py](star_frames.py) with the octant words and sign
test of [056n §2](../base-types/056n-two-threefold-rays.md).
An interior belongs to one of four projective octants 0,1,2,3.
Three interiors in one basis occupy three different octants.
For a side of label i the two interior octants are either 0,i or
the complementary pair. This distinguishes the two members of
an existing pair of plane normals whenever one occurs on a side.
A side can instead use a new unpaired normal. A repeated normal
requires the same side word. Enumerate existing pairs and new
normals in order of first use within each plane.

Use the side counts from §§2–3, with rᵢ−1 initial pairs in
plane i when all axes are present and rᵢ is the multiplicity
of axis i. In C use the pairs specified in §2. Keep the forms
passing Rule B. In particular with one distinct side normal
at some label require g ≥ 2, with two such labels g ≥ 3, and
with an absent label g ≥ 4. In the unlisted frame C require
all four interior words. In C,D choose signs to put both sides
at W in word 03, then reflect axis 3 if necessary to put at
least half the sides of label 1 in word 01.

The number of interiors is N minus the number of present axes
and plane normals. Require at least fifteen by
[047f](../interior/047f-fourteen-interiors.md). Their excess
occurrences determine the number of identifications needed.
A repeated interior requires identical octants, and can never
occur on two sides of the same label because its perpendicular
plane normal is unique there. Allow pairs and, in C,D, triples
of occurrences. A triple must use a side of label 1 by §2.
For an interior, the horizontal in its cut can only be a plane
1 normal. In E,F,G even the plane 2 and 3 normals are active,
so allow no threefold rays there.

In adding identifications reject links between bases already
at distance one, two or three through shared rays. A shortest
such path uses distinct joining rays. Closing it would repeat
an intersection, identify bases or give a square. Also check
for squares and extra triangles after inserting every mandatory
perpendicularity at the axes.

For C,D order consecutive identical side records or identical
interior words by decreasing number of repeated interiors. For
E,F,G quotient by permutations of equivalent bases and changes
of signs, also exchanging Y,Z in F. Record the words, whether a
normal uses an existing pair, and all equalities of pair names
or of unpaired normal names per plane. These data determine the
incidences outside the interiors. Use the maps to least such
data to canonicalise the interior repetitions as well. In G
count the shared active mates of Y by the plane 2 side normals
using an existing pair. In every other basis through X with
an ordinary mate the corresponding count is the number of
repeated interiors in its cut.

## 6. Searching contacts

The [checker](star_contacts.cpp) is adapted from
[056v §§4–6](../base-types/056v-two-nonorthogonal-high-stars.md).
It keeps the basis pairs and all mandatory pairs involving an
axis. The remaining possibilities join two interiors of different
octants or an interior and a plane normal of the appropriate sign.
In particular, when axis A is absent in case C there is no plane
2 normal.

Use the signed logarithmic orders of
[047d](../interior/047d-orders-of-signed-log-ratios.md) for interior
contacts and shared projections. Apply the projection group bounds
of [051l](../connectivity/051l-quadrant-switches.md) at each axis
as in 056v. In C one may adjoin A with its incident geometric
bases. This cannot change which bases are untouched at A.

Test r(v)+k(v) ≤ 7, and k(u)+k(v) ≤ 9 at every extra pair.
The latter follows by applying the frame lemma at u,v and their
absent common perpendicular. Among the thirteen bases, those
touching u or v number k(u)+k(v). The overlap of the two sets of
touched bases consists exactly of bases through u or v, as any
other overlap would give a square or a triangle on the extra edge.

At every basis require the sum of degrees at most N−12 by 047f.
Use Rule B exactly as in 056v §4, with the number of entirely
interior bases given by

    12 + Σ over v in the basis of (r(v)−1−k(v)).

Require one extra neighbour at every private ray and every shared
ray with at most one shared mate, by
[046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
At X also require at least two shared mates and extra neighbours
combined by §1. Reserve one unit of k per required extra neighbour
still missing. A private ray pointing by an extra edge to a
horizontal needs a second extra neighbour. Indeed it is active
since otherwise the first edge lies in a basis through X.
The contact condition of §4 then requires an active extra neighbour.
In G compare k sums among the tied wings of §3. They are final
on the axes. Their lower bounds on the other wings cannot exceed
the chosen sum.

Store lists of prospective edges for the extra-neighbour conditions
including those of §4. Also enumerate every independent selection
meeting the bases in the initial graph. Each supplies a list of
possible new edges within the selection, of which at least one
must be added. Branch on the first added edge of a short unmet
list, testing the bounds above and excluding all squares and new
triangles. For lists of length at most three remove edges
incompatible with every option. Update the requirements when
r(v)+k(v) exceeds five for a ray in no cut or a pair endpoint
needs a second directed contact. For the latter, bound the
available further contacts by the remaining incident edges
and the unused allowances for both k and kₐ, crediting any
reservations. When one cut is necessarily low, require the
second contact at each endpoint of the other two.

## 7. Reproduction

Run in this directory with assertions enabled and a C++20 compiler.

```sh
python3 -B star_frames.py
```

Case C at N = 28 has no frames. Here h is an extra neighbour
of X, so H ≤ 2 although §1 requires H ≥ 3.

The optional arguments are case letters, for example
`python3 -B star_frames.py C D`. The table gives initial frames,
search nodes and the number of terminal contact graphs.

| Case | N | Frames | Nodes | Terminal |
|:---|---:|---:|---:|---:|
| C | 29 | 11,366 | 227,914 | 0 |
| C | 30 | 17,060 | 959,274 | 0 |
| D | 28 | 15,628 | 184,143 | 0 |
| D | 29 | 20,911 | 886,344 | 0 |
| D | 30 | 12,271 | 2,443,489 | 0 |
| E | 30 | 10,960 | 1,360,120 | 0 |
| F | 30 | 20,313 | 36,711,576 | 0 |
| G | 30 | 22,062 | 87,876,097 | 0 |

In all 130,571 frames, after 130,648,957 search nodes in total,
the search ends before any interval calculations are needed.
This proves the theorem.
