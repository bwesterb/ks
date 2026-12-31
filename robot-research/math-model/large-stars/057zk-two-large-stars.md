# Any two rays miss at least seven geometric bases

**Theorem, computer-assisted.** Let at most thirty distinct
real rays in dimension three form an uncolourable family.
Write T for the number of geometric bases and r(v) for the
number through v. Then for any distinct rays x,y

    r(x)+r(y) ≤ T−7.

In particular **at T = 14 every ray occurs at most four times**.
The original colouring problem may impose only selected
perpendicularities and bases. Both statements count all the
geometric bases. No criticality is assumed in the conclusions.

For perpendicular pairs use
[057zj](057zj-eight-off-frame.md).
We prove the bound for nonorthogonal pairs by studying an
equality case of [057zg](../azimuth-order/057zg-two-ray-multiplicities.md).
At equality in that earlier bound, the bases avoiding the
two centres form a small incidence graph. They have at most
two occurrences available for contacts to each centre and
likewise at most two for contacts to each centre's perpendicular
in their plane.

## 1. Reduction

Impose all perpendicularities and all geometric bases.
Pass to an inclusion-minimal uncolourable subset, still
imposing all of its geometric constraints. A ray of this
subset occurs in at least one basis. Otherwise it could be
restored at zero. For nonorthogonal x,y our assertion counts
the bases avoiding them. It suffices to find seven in this
subset, allowing absent x or y with multiplicity zero.

Write N,T,r for the parameters of the subset. By
[056x](../base-types/056x-twelve-through-thirty.md)
and [027c](../zero-arcs/027c-nine-required.md), T ≥ 12
and every r is at most T−9. So both x,y must be present
in any counterexample. By 057zg the only case to exclude is

    p = r(x) ≥ q = r(y),     T = p+q+6.

We have q ≥ 3. By
[030c](../active-extension/030c-eighteen-nonorthogonal.md)
each ray has at most N−19 perpendicular neighbours.
Thus p ≤ 5. At T = 13 use
[057zi](057zi-thirteen-bases.md) to exclude p = 4,
and at T = 12 on 29 or 30 rays use
[056v](../base-types/056v-two-nonorthogonal-high-stars.md)
and its inputs to exclude two threefold rays.
The cases left are

| T | (p,q) | Order bound |
|---:|:---|:---|
| 12 | (3,3) | N ≤ 28 |
| 14 | (4,4), (5,3) | N ≤ 30 |
| 15 | (5,4) | N ≤ 30 |
| 16 | (5,5) | N ≤ 30 |

## 2. At most two occurrences for each contact

Let h be the common perpendicular of the centres x,y,
whether present or absent. Write R for the six bases
avoiding x and y. Say that a basis is touched at h when
it contains any ray perpendicular to h. Every basis through
x or y is touched. Therefore by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
no basis of R is touched. In particular h cannot occur in R.

Call rays sharing a basis mates and call perpendicular
rays sharing no basis extra neighbours. Put δₓ = 1 if
x,h are mates, zero otherwise. Define δᵧ similarly.

The only present rays perpendicular to h are x,y and their
possible perpendiculars in the plane they span, a and b
respectively. Indeed any such ray must occur in a basis
through a centre. Other than the centre, this is possible
only in a basis with h. Thus a is present precisely when
δₓ = 1 and then a occurs only in (x,a,h). Likewise b
is private when present, meaning multiplicity one.
All bases through h use a centre, so h is present exactly
when at least one of the two indicators is one.

Let u be x or, if present, a. Count the occurrences of
neighbours of u in R, writing this number as c(u). Each
basis of R contains at most one by the common perpendicular
rule. For t(u), the number of bases untouched at u, we have

    t(u) = q−δᵧ + 6−c(u).

Indeed all p bases through x are touched at u. The only
possible contact in a basis through y is h. Now let
δᵤ denote the indicator that u,h are mates. By
[056y](../base-types/056y-the-cost-of-a-common-mate.md),

    t(u) ≥ q+4−δᵤ−δᵧ,    hence    c(u) ≤ 2+δᵤ.

When δᵤ = 1, equality would require a further contribution
to the bases touched at h besides those through x,y, by
the equality statement there. Namely, outside the basis
(x,a,h) one would need a neighbour of h other than y
contributing an extra occurrence. None exists.

This proves **c(u) ≤ 2** for x and any present a, and the
same proof applies to y and any present b.

### Intersections of the six bases

Each ray of R occurs there at most twice. If it has a
neighbour perpendicular to h, use the result just proved
for that neighbour. Otherwise apply 056y with pole h.
For such a ray v the common perpendicular of v,h is absent,
so 6 = t(h) ≥ r(v)+4. When h itself is absent one can
adjoin h, including all new geometric bases, since any new
basis is touched there. This does not change r(v).

Consequently the six bases form a **simple subcubic graph
of girth at least five** on joining intersecting bases.
The edges are the repeated rays within R. A triangle of
distinct joining rays would identify bases, and a square
would give a square of rays.

### Contacts needed at the centres

Mark a ray of R with x or y if perpendicular to the
respective centre. No ray receives both marks since h is
absent from R. Let mₓ be the number of distinct rays
marked x. Then

    mₓ+δᵧ ≥ 2,      mᵧ+δₓ ≥ 2.                                (1)

Indeed on deleting the bases through x, the only neighbours
of x still occurring are those mₓ rays and possibly h,
present among the remaining bases if δᵧ = 1. If there are
none, use criticality to colour the remaining rays, then
restore x at one and its private mates at zero. If there
is just one, the remaining bases must force this neighbour
to one, since a zero again permits the extension.

For p ≥ 4, those remaining rays number at most N−2p ≤ 22,
contradicting [037b](../prescribed/037b-forced-one.md).
For (p,q) = (3,3) there are only nine remaining bases,
contrary to [057c](../type-costs/057c-one-and-two-terminal-table.md).
The same arguments apply with the centres exchanged
except at (5,3), considered next.

Whenever q = 3, the nine bases away from x cover at least
22 distinct rays by [056bm](../base-types/056bm-external-zero.md).
If Hₓ counts the mates of x also used in those nine bases,

    Hₓ ≥ 23+2p−N,      Hₓ ≤ mₓ+δₓδᵧ.                          (2)

The count of covered rays is N−1−2p+Hₓ. Its only possible
other geometric bases would be through x, which is absent.
In (3,3) apply this at both centres.

At (5,3), (2) forces **N = 30, δₓ = δᵧ = 1 and Hₓ = 3**.
Both marks at x therefore use mates of x. Here h is shared.
If y has no marks, it has no extra neighbour and just
one shared mate h. This contradicts
[046f §1](../winner-backup/046f-both-mates-and-high-rays.md)
and proves (1) also at y.

## 3. Generating marked graphs

Use [pair_forms.py](pair_forms.py). Generate the intersection
graph of R by adding one edge at a time, keeping maximum
degree three and requiring the old distance between the new
endpoints to exceed three. Take the least image under the
720 permutations of the six bases. For zero through six
edges the numbers of graphs are

    1, 1, 2, 4, 5, 5, 2.

There are none with more. Represent each ray of R by the
positions containing it. Edges supply two-element positions
and singletons fill the remaining slots of each basis.

Choose the marks, each using at most two occurrences, with
no double marking and at most one occurrence of the same
mark per basis. A marked ray either belongs to an additional
basis through its centre or forms an extra pair with that
centre. Record this choice. Quotient by automorphisms of
the intersection graph and by interchanging the centres
when their multiplicities and indicators agree. Within
one position the singleton slots are interchangeable.

The p+q bases through the centres use

    D = 2(p+q)+2−δₓδᵧ

distinct rays. Their only possible intersection across the
two stars is h. Thus N = D+18−j−c, where j counts the
edges of the intersection graph of R and c counts marked
rays shared with bases through their centres. At T = 12
such a marked ray can only occur once in R. Otherwise it
would be threefold and perpendicular to another threefold
ray, contrary to [056n](../base-types/056n-two-threefold-rays.md).
In particular x,y are then the only threefold rays.

Use (1), (2)
and the degree bound N−19 at each centre. If two marked
rays belong to bases through the same centre try both
sharing that basis and using distinct ones. Otherwise the
remaining slots are already determined up to names. Reject
squares, repeated intersections and triangles on extra pairs.

### Test selecting both centres

The [first checker](pair_ones.cpp) uses the following
necessary condition. Some choice of the still unknown
extra pairs **within R** must destroy all independent
transversals of R avoiding marked rays. Indeed if one
such transversal survives then adjoining x,y to it
colours the whole family.

For a ray v use

    k(v) = Σ over mates u of (r(u)−1)
         + Σ over extra neighbours u of r(u).

Use the bounds of [057zj §4](057zj-eight-off-frame.md),
which follow from 057zh, the frame lemma, 047f and 046f
independently of 057zj's frame count.

* Require r(v)+k(v) ≤ T−6, degree at most N−19 and
  k(v)+k(w) ≤ T−4 on each extra pair.
* Reserve one extra neighbour at every private ray and
  every shared ray with at most one shared mate.
* In each basis require degree sum at most N−12 and
  T−1 + Σ(r(v)−1−k(v)) ≥ 0 summed over its three members.

These tests use lower bounds on degree and k, with the
reservation counting as one unit until met. Find an
independent transversal with a short list of possible
new pairs within it. Branch on the first such pair added,
excluding squares and extra triangles. If at some node
there is no transversal left, keep the original marked
graph, forgetting the pairs added by this test.

## 4. Checking the full system

### Coordinates

Use frame x,a,h. If only one of x,y shares a basis with h,
take the other centre as the first axis x, exchanging their
names if necessary. A **plane normal of label i** is a
non-axis ray perpendicular to axis i. An **interior** has
no zero coordinate.

All normals of label 1 are known from the graph.
The only label 3 normals are y and possibly b.
A label 2 normal must belong to R. Indeed it cannot be in
a basis through either centre. For y this follows since
its common perpendicular with a is h. In R it cannot be
marked or be perpendicular to a ray marked x.

Call a basis avoiding the axes with a plane normal of
label i a side of label i. Its other two slots are interior.
The label 3 sides are precisely the bases through y
other than any basis with h. Inside R, c(x) bases are
sides of label 1. Enumerate the rays supplying the label 2
sides. If a is present use at most two occurrences by
§2, and at least one since a is private. No two such
normals may be perpendicular or share a neighbour other
than a. If a is absent there is at most one occurrence,
since c(x) ≥ 1 and at least four of R must be entirely
interior by the [frame lemma](../../notebook/23-sharper-rules.md).
In the present frame require at least two entirely interior
bases by Rule B, since y is the only side ray at label 3.
Require at least fifteen distinct interiors by
[047f](../interior/047f-fourteen-interiors.md).

### Signs

Use the octant words of
[056n §2](../base-types/056n-two-threefold-rays.md).
A positive normal of label i permits interior neighbours
only in projective octants 0,i, and a negative one only
in the complementary two. Perpendicular normals of one
label have opposite signs. All other pairs of plane normals
are nonperpendicular. This uses the fact that there is at
most one normal of label 2 when a is absent and only y
in label 3 when h is absent.

Choose signs by reflecting axes to make y positive and
one specified label 1 side normal positive. For a pair of
normals unused on sides their names are interchangeable.
Try every remaining choice. Assign one octant to each
interior, respecting the known normal contacts and using
different octants on adjacent interiors. Within a basis
the interior singletons with no current extra edges can
be ordered by octant. Every octant common to all entirely
interior bases must be missed on a side of each label
when the frame is present, and no such common octant is
allowed in the absent frame.

### Further contacts

Use [seven_contacts.py](seven_contacts.py) from 057zj,
specialising the number of bases and permitting a frame
with only one present axis. Keep the same degree, contact,
Rule B, signed order and projection group tests as there.
All interiors occur at most three times since a ray of R
can occur there twice and belong to one additional basis
through a centre. Insert every mandatory extra edge, so
that all neighbours of y are fixed. At b, if present,
allow at most two further units of k beyond its basis
mates by §2.

At T ≥ 14 use [pair_transversals.inc](pair_transversals.inc) to
search for a short unmet constraint directly at each node.
Discard individually impossible edges. Test for a
transversal independent even after adding **all** the
remaining available edges at once. If one exists, no
extension can be uncolourable. Otherwise count the
available pairs in a prospective transversal while
selecting its rays. Each new pair to a previously selected
ray costs one. Prefer constraints with few options,
including requirements for further neighbours. Branch on
the first option taken. As in 057zj, a terminal contact graph
can be passed to the squared cosine test at depth 32.

### Extra tests at twelve bases

At T = 12 we use the static transversal lists of 057zj
with [pair_active.inc](pair_active.inc). Apply §4 of
[057zi](057zi-thirteen-bases.md) at each of x,y.
Here we detail the tests and the small changes in the proof.

For centre X active rays are those distinct from X and
nonorthogonal to it. Among the nine bases away from X,
b = k(X) are cuts, each with a mate or extra neighbour
of X, called the horizontal, and two active endpoints.
We have 2 ≤ b ≤ 3 by (1) and 057zh. At any active v,
if all its shared active mates lie in one of its bases,
require an active extra neighbour. This is the directed
contact condition of
[056ac](../base-types/056ac-directed-contacts.md).

If an active v has r(v)+k(v) = 6, apply 056y at v
with the other ray X. These rays must have a common
perpendicular u with at least one of the two links
in a basis. When u is missing from the current adjacency
lists this requires an extra edge to a mate of X.
When only one link is in a basis there is equality
in 056y and we use its following consequences.

* If u is an extra neighbour of v, require k(u) ≤ r(v)+2
  since only X and v can contribute.
* If u is an extra neighbour of X, take the basis
  (v,u,w). Then k(u) = 2+r(v)+r(w), k(w) = r(v)+r(u),
  and hence r(u)+r(w)+r(v) ≤ 4 by r(u)+k(u) ≤ 6.
  Test the upper bounds.

Call a cut low if either endpoint has just one
directed contact, counted as in 057zi §4 by the total
of its extra neighbours and its shared active mates
outside that cut. There is at most one low cut.
Indeed the 27−b active slots use at most N−7 distinct
rays. Thus there are at least 34−N−b ≥ 3 repeated
occurrences.
One active ray is threefold. Exactly as in 057zi §4 this
gives J+M ≥ 5, where J counts intersecting pairs of the
nine bases and M counts the sum of (r−1) times active
extra degree over the active rays. With two low cuts the
upper bound on the number of contacts is again 28,
whereas [056ae](../base-types/056ae-blockers-on-both-sides.md)
requires at least 29 for b = 3 or 30 for b = 2.
In the search, bound additional contacts by the remaining
incident options and by unused k capacity accounting for
reservations. When one cut must be low require a second
contact at both endpoints of every other cut.

## 5. Reproduction

Run in this directory with assertions and a C++20 compiler.

```sh
python3 -B pair_forms.py
```

Optional arguments restrict the profiles. For example
`python3 -B pair_forms.py 5510 5511` uses p = q = 5,
δₓ = 1 and both values of δᵧ.

The table gives marked graphs, those retained by the test
selecting both centres, signed frames, full contact search
nodes and terminal contact graphs.

| pqδₓδᵧ | Graphs | Retained | Frames | Nodes | Terminal |
|:---|---:|---:|---:|---:|---:|
| 3300 | 169 | 161 | 15766 | 1923766 | 0 |
| 3310 | 324 | 296 | 106828 | 1078506 | 0 |
| 3311 | 730 | 524 | 330529 | 7288746 | 0 |
| 4400 | 3093 | 1291 | 87036 | 2165765 | 0 |
| 4410 | 7430 | 2410 | 248140 | 588388 | 0 |
| 4411 | 7628 | 2327 | 431218 | 6131253 | 0 |
| 5311 | 605 | 374 | 87382 | 1634447 | 0 |
| 5400 | 1449 | 240 | 11516 | 10225 | 0 |
| 5401 | 1095 | 137 | 7490 | 7669 | 0 |
| 5410 | 1885 | 250 | 11996 | 10292 | 0 |
| 5411 | 5504 | 975 | 82053 | 123795 | 0 |
| 5500 | 23 | 0 | 0 | 0 | 0 |
| 5510 | 34 | 0 | 0 | 0 | 0 |
| 5511 | 284 | 13 | 334 | 204 | 0 |

All cases are excluded. This proves the theorem.

## 6. Consequences

Suppose now that X occurs T−9 times, without assuming
criticality. Every other ray occurs at most twice by
the theorem. At most three of the nine bases away from X
have a ray perpendicular to X, by 057zh. Thus
[056ar](../base-types/056ar-transferring-nine-bases.md)
requires at least 21 rays besides X and its neighbours.
Counting also the mates of X gives

    N ≥ 22 + 2(T−9).

This excludes five occurrences at T = 14. It requires N = 30
for four occurrences at T = 13 and N ≥ 28 for three at T = 12.
At equality X has no extra neighbours, exactly three of the
other nine bases use a mate of X, and these use three distinct
mates.
