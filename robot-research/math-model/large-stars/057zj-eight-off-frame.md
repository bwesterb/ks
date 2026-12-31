# Eight geometric bases survive deleting any orthogonal frame

**Theorem, computer-assisted.** In any uncolourable family of at
most thirty distinct real rays in dimension three, **at least
eight geometric bases avoid any given orthogonal frame**.

The three axes of the frame may be absent from the family.
Here we delete just the axes and count bases that still have
all three rays. The original colouring problem may omit
constraints. The count uses every geometric basis, even one
that was omitted.

Write T for the number of geometric bases and r(v) for the
number through v. Put r(v) = 0 for absent rays. Then

    Σ over a frame B of r(v) ≤ T−8 + 2[B present],
    Σ over all rays of r(v)² ≤ T(T−6).

Indeed two distinct orthogonal triples can only share one ray.
The second inequality sums the first over all geometric bases.
For perpendicular x,y we obtain

    r(x) + r(y) ≤ T−7,

with equality possible only if their common perpendicular
is present and private, meaning multiplicity one. If it is
absent the bound is T−8.

## 1. Possible frame multiplicities

Impose all perpendicular pairs and geometric bases. Pass to an
inclusion-minimal uncolourable subset, still imposing all of its
geometric constraints. A ray of this subset lies in a basis as
otherwise it could be restored at zero. Finding eight bases in
the subset suffices for the original family. From here on use N,
T and r for the order, number of bases and multiplicities of
the subset.

Take an orthogonal frame. By
[056e](../base-types/056e-seven-through-thirty.md)
at least seven bases avoid it. Suppose exactly seven do.
Order the multiplicities of the axes r₁ ≥ r₂ ≥ r₃. We have
T ≥ 12 by [056x](../base-types/056x-twelve-through-thirty.md)
and r₁ ≤ T−9 by [027c](../zero-arcs/027c-nine-required.md).
Thus at least two axes are present.

An **interior** is a ray having no zero coordinate in this
frame. At least fifteen rays are interior by
[047f](../interior/047f-fourteen-interiors.md).
Write dᵢ for the number of present rays perpendicular to the
ith axis, including other axes.

* If the frame is present, Σrᵢ = T−5. The non-interiors
  number Σdᵢ−3 ≥ 2Σrᵢ−3. Thus N ≥ 2T+2 and T ≤ 14.
* Otherwise r₃ = 0 and r₁+r₂ = T−7. The first two axes
  have no present common perpendicular and each has the
  other as an extra neighbour, which means a perpendicular
  ray outside every common basis. At least d₁+d₂ ≥ 2T−12
  rays are non-interiors. Thus N ≥ 2T+3 and T ≤ 13.

At T = 13 all multiplicities are at most three by
[057zi](057zi-thirteen-bases.md). At T = 14 all axis degrees satisfy
dᵢ = 2rᵢ since N = 30 gives equality in the count above.
Thus every axis is shared, since a private ray without an
extra neighbour could be restored to complete its basis.
The following table covers the possibilities.

| T | Frame absent | Frame present |
|---:|:---|:---|
| 12 | 320 | 331, 322 |
| 13 | 330 | 332 |
| 14 | none | 333, 432, 522 |

Each three-digit string gives the three multiplicities.
[056n](../base-types/056n-two-threefold-rays.md) rules out 331.
At N = 29 or 30 use
[056z](../base-types/056z-an-extra-pair-of-three-and-two.md)
for 320 and [056o](../base-types/056o-no-three-two-two.md) for 322.
We check all remaining cases below.

## 2. At most one side at each axis

A plane normal of label i is a non-axis ray perpendicular to
axis i. Among the seven remaining bases every basis is either
entirely interior or a **side** of one label i having one
plane normal of that label and two interiors. Two normals in
the same plane could only complete to the perpendicular axis,
and two normals in distinct planes cannot be perpendicular.

At each axis i the untouched bases, those containing no
perpendicular to the axis, are precisely the seven except
the sides of label i. By
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
at least six are untouched, even at an absent axis.
Thus at each of the three labels there is **at most one
side**. Write S for the set of labels present on sides.

At a present axis i the bases through it other than the frame
give rᵢ−[frame present] pairs of plane normals. A side can use
either one of these normals or an additional unpaired normal.
A side of label 3 at an absent third axis uses an unpaired
normal. Since every ray is covered these are all the plane
normals. In particular every plane normal occurs at most twice.

Let X ⊆ S give the labels using an additional normal. The
number m of distinct interiors is

    N − 2Σrᵢ + 3 − |X|          with the frame present,
    N − 2Σrᵢ − 2 − |X|          with the frame absent.

There are 21−|S| interior occurrences, giving excess
p = 21−|S|−m between zero and six.

### Missing third axis

In 320 and 330 require both labels 1,2 in S. Suppose one
is absent, at axis x. The mates of x are then private and
its only extra neighbour is the other axis y. Remove x
and its mates. Every colouring of the remaining rays must
give y one, since a zero there would let us select x and
restore the mates at zero. If x is threefold at T = 12 this
would force a one on nine bases, contradicting
[057c](../type-costs/057c-one-and-two-terminal-table.md).
In the other cases it forces a one on ten bases using
N−2r(x)−1 ≤ 23 rays, contradicting
[056bk](../base-types/056bk-costs.md). Here the T = 12
cases checked have N ≤ 28.

### Interior multiplicities

At T = 12 or 13 these are at most three. At T = 14
use [057zg](../azimuth-order/057zg-two-ray-multiplicities.md)
to impose r(v) ≤ 8−r₁ for an interior v. We give more
detailed bounds below.

For nonorthogonal distinct rays x,v write h for their
common perpendicular and a for the number of the two links
to h that belong to bases, zero if h is absent. Write t(x)
for the number of untouched bases at x. By
[056y](../base-types/056y-the-cost-of-a-common-mate.md),

    t(x) ≥ r(v)+4−a.

Here is a useful equality case, as in 057zi §2. Suppose
r(x)+r(v) = T−6 and t(x) = r(v)+3. Then **v has a basis
with h**. Indeed a ≥ 1 and at least T−6 bases are touched
at h, those through x or v. By 057zh no further basis can
be touched there. If only x has a basis with h, equality
holds in 056y, which requires an additional touched basis
through a neighbour of h beyond the bases through x,v.
This proves the claim. When x is an axis and v interior
this basis through v,h is a side of the label of x.

At T = 14, an interior v has at most four occurrences.
In fact, at each axis i, with tᵢ = 7−[i ∈ S], it contributes
r(v)−[v occurs on a side of label i] to the untouched
bases. This is at most tᵢ−3 by the projection group bound
of [051l](../connectivity/051l-quadrant-switches.md).
Thus each fourfold interior must occur on **every side**.
Moreover, if some axis is fourfold this interior must also
occur on a side at that axis. Otherwise that label is
absent, tᵢ = 7 and the equality case above applies.

At T = 12 take x to be axis 1, of multiplicity three.
If 1 ∈ S, each threefold interior must occur on its
side by the same equality case. If there are no threefold
interiors, every active ray at x occurs at most twice,
where active means distinct from x and nonorthogonal to it.
Among the nine bases away from x exactly b = 2+[1 ∈ S]
have a ray perpendicular to x. The number of extra neighbours
of x is e = [1 ∈ X]+[frame absent]. Thus
[056ar](../base-types/056ar-transferring-nine-bases.md)
gives the additional test

    N−7−e ≥ 24−b.

## 3. Generating all frames

The [generator](seven_forms.py) works with the incidences of
shared interior rays first. It assigns signs later, to save
repeating the incidence work on different choices of signs.

Use seven positions for the seven bases avoiding the axes.
For each repeated interior draw a group of two to four
positions containing it. The group costs its size minus
one from p. No position uses more than three groups.

Join positions by an edge if they occur in a common group.
When adding a group check that each pair in it has prior
distance greater than three. Indeed a shortest path uses
distinct shared rays. Distance one gives two intersections
of a pair of bases. Distance two gives a triangle of three
distinct shared rays, making the bases identical. Distance
three yields a square of rays.

Generate all such patterns of cost at most six up to
permutations of the positions. To canonicalise, start with
one colour on all positions. Repeatedly split each colour
by the multiset of group types at a position, the type
being the sorted colours within the group. In the stable
partition take the least pattern over all permutations
inside each class, ordering the classes by their refinement
data. For costs zero through six the resulting counts are

    1, 1, 3, 7, 16, 33, 46.

For each choice of S and X use the appropriate cost.
Assign sides of the required labels to distinct positions
with at most two shared interiors.

### Octants and symmetry

As in [056n §2](../base-types/056n-two-threefold-rays.md)
use the four projective octants 0,1,2,3. A side of label i
is marked +i or −i according as the interior octants are
the pair 0,i or the complementary pair. When using an
existing pair of plane normals we may name it the first
such pair. The sign names the member of that pair. An
entirely interior basis occupies three distinct octants.

Assign an octant to each shared interior, respecting all
these conditions. In each entirely interior basis choose
a missing octant among those still unused. The singleton
interiors are now determined up to names. Use the sign
test of 056n. An octant common to all entirely interior
bases must be missed on a side of each of the three labels.
For an absent axis the frame lemma would require no common
octant at all, so the test is still necessary.

To reduce duplication use the automorphisms of the
incidence pattern, the permutations of equal multiplicity
axes and all changes of coordinate signs. On the octants
the latter two act by permuting 1,2,3 in the same way as
the axes, then applying bitwise exclusive-or with one
of 0,1,2,3. At each step keep the least assignment under
the transformations preserving the earlier choices.
The steps order S and X first, then the unsigned side
locations, their signs, the octants of shared interiors,
and finally the missing octants. For a partially assigned
list of shared interiors, make a comparison only when the
transformation preserves the assigned prefix as a set.

## 4. Checking each frame

Use the contact search of
[056v §§4–6](../base-types/056v-two-nonorthogonal-high-stars.md).
The [driver](seven_contacts.py) adapts its
[checker](../base-types/double_pole.cpp) to T = 12,13,14.
Here are the tests with their general constants.

Start with all basis pairs and all compulsory perpendicularities
at the axes. Exclude squares and any further triangles. The only
pairs remaining to consider join two interiors of distinct
octants or an interior and a plane normal with compatible sign.
Pairs of perpendicular plane normals are already included since
they have the same label and there is at most one normal of
an absent label's plane.

Write mates for rays sharing a basis, and use

    k(v) = Σ over mates u of (r(u)−1)
         + Σ over extra neighbours u of r(u).

Use the following bounds in the search.

* Require r(v)+k(v) ≤ T−6 by 057zh and k(u)+k(v) ≤ T−4
  at every extra pair by the
  [frame lemma](../../notebook/23-sharper-rules.md). As in
  057zi §6 this sum counts the bases touching at least one
  member of the pair.
* At every private ray and every shared ray with at most
  one shared mate require at least one extra neighbour by
  [046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
  If a private ray points along an extra edge to a neighbour
  of any ray of multiplicity T−9, require a second extra
  neighbour. Indeed by 027c one may select the latter ray
  and meet all but the private ray's basis, leaving only
  eight bases to satisfy away from the selected ray.
  The private ray's basis is away from it because an extra
  edge lies in no triangle. If the omitted basis was missed,
  selecting the private ray restores it unless another
  extra neighbour blocks the choice.
* In each basis require the sum of perpendicular degrees
  at most N−12 by 047f. Also apply Rule B as in 056v §4.
  The number of entirely interior triples at that basis
  is T−1 + Σ(r(v)−1−k(v)) summed over its three members v.
  Reserve one unit of k per required extra neighbour still
  missing, allowing additional neighbours up to the
  remaining capacity.
* Apply the [047d](../interior/047d-orders-of-signed-log-ratios.md)
  signed log order test and the projection bounds of
  051l at each axis as in 056v, including any fourth
  occurrence in counting weights here.

For every independent transversal of the initial graph
require at least one available pair within it. Keep these
lists together with those requiring extra neighbours.
Branch on the first additional edge of a short unmet
list, with the above tests after each insertion. For lists
of length at most three remove options incompatible with
every member. At a terminal contact graph use the
[squared cosine test](../squared_intervals.hpp) at depth 32.

## 5. Reproduction

Use Python with assertions and a C++20 compiler in this
directory.

```sh
python3 -B seven_forms.py
```

Optional arguments restrict the profiles. For instance
`python3 -B seven_forms.py 33228 33229` checks frame 332
at orders 28 and 29. For splitting the marked patterns
into k parts use `--part i k` before the profiles, with
0 ≤ i < k.

The table gives marked patterns before colouring interiors,
frames after colouring, contact search nodes, and terminal
contact graphs passed to the interval test.

| Profile | Marked | Frames | Nodes | Terminal |
|:---|---:|---:|---:|---:|
| 32027 | 37 | 6659 | 12087 | 0 |
| 32028 | 144 | 15106 | 50823 | 0 |
| 32226 | 253 | 152970 | 149304 | 0 |
| 32227 | 450 | 167613 | 540944 | 0 |
| 32228 | 572 | 71998 | 14510300 | 0 |
| 33029 | 107 | 24613 | 222455 | 0 |
| 33030 | 424 | 60539 | 1864845 | 0 |
| 33228 | 736 | 362706 | 3112176 | 0 |
| 33229 | 1569 | 507305 | 26244177 | 0 |
| 33230 | 1335 | 232833 | 164791897 | 0 |
| 33330 | 370 | 125585 | 5060603 | 0 |
| 43230 | 1247 | 728777 | 10359078 | 0 |
| 52230 | 736 | 362706 | 1277739 | 0 |

All cases are excluded. This proves the theorem.
