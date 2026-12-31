# Three ordinary mates of a threefold ray on separate bases

Take 29 or 30 distinct real rays in dimension three with
all perpendicular pairs and all geometric bases imposed.
Suppose the family is ray-critical uncolourable with exactly
twelve bases. Let X occur in three bases. All other rays are
private or ordinary, occurring once or twice respectively,
by [056v](056v-two-nonorthogonal-high-stars.md).

**Theorem, computer-assisted.** It is impossible that each of
the three bases at X has exactly one ordinary mate of X.

By [056z](056z-an-extra-pair-of-three-and-two.md), any extra
neighbour of X is private. Here an extra neighbour is a
perpendicular ray in no common basis. Call the three bases
at X its wings. We give a search applicable whenever one, two
or three wings have one ordinary mate each and all remaining
mates are private. Here we run only the three-wing case.

## 1. Choosing a wing

Use H for the number of ordinary mates of X. Let b = k(X)
in the notation of [056y](056y-the-cost-of-a-common-mate.md).
By 056v §1, 2 ≤ b ≤ 4. Set one wing B = (X,Y,Z) as the
coordinate frame, with Y ordinary and Z private. Among such
wings maximise k(Y)+k(Z), or equivalently minimise the number
of bases untouched by B by 056v §4.

In the coordinate planes H₁,H₂,H₃ normal to X,Y,Z there
are respectively two, one and zero perpendicular pairs from
further bases at these axes. Eight bases remain. Each is
an interior triple or a side with one plane normal and two
interiors, as in [056n](056n-two-threefold-rays.md).
If sᵢ count the sides in plane i and g the interior triples,
then

    k(X) = 1+s₁,      k(Y) = 2+s₂,      k(Z) = 3+s₃,
    1 ≤ sᵢ ≤ 3,       g = 8−Σsᵢ.

Indeed the terms 1,2,3 are the contributions from the other
axes. The lower bounds follow from b ≥ 2 and from the extra
neighbour requirements of 056v §1. In detail, if s₂ vanished
Y would have no extra neighbour and just one shared mate X.
Z is private and needs an extra neighbour. The upper bounds
follow from k ≤ 7−r with r the multiplicity.

Write N for the order. The number of ordinary rays is
34−N. Beyond the three axes and the six non-axis rays in
the pairs, let a count unpaired plane normals and n count
distinct interiors. Let p count interiors occurring twice.
Then

    n = 24−Σsᵢ−p ≥ 15,          N = 9+a+n,
    p = 33−N−(Σsᵢ−a).

Use [047f](../interior/047f-fourteen-interiors.md) for n ≥ 15.

## 2. Forms and projection counts

Use the octant words of 056n §2. Try all side counts and assign
each side either a member of an existing pair of plane normals
or an unpaired normal. A sign of the interior slots distinguishes
the two members of a pair. An unpaired normal can occur once
or twice with one sign. In H₁ the s₁ sides require H−1
ordinary mates from the two pairs, all from different pairs.
Any remaining normals there are private extra neighbours of X.
Keep only the words satisfying the sign test of 056n. Require
g ≥ 2 if one plane has only one distinct normal on sides, and
g ≥ 3 if two do, by Rule B.

As in 056z, try all p disjoint identifications of interior
occurrences of equal octant on distinct bases. Two sides with
the same plane label cannot share an interior. Join the eight
remaining bases at all their repetitions, including unpaired
normals. This graph has no multiple edges, triangles or squares.
Reject additional triangles and squares in the initial ray
graph. Quotient by changes of coordinate signs and permutations
of bases preserving the words and normal identifications. Names
of existing pairs in H₁ can be exchanged freely, and there is
only one such pair in H₂.

The projection estimates of
[051l](../connectivity/051l-quadrant-switches.md) apply at each
coordinate axis i, with t = 8−sᵢ untouched bases.

* The other two axes form a paired group in the projection.
  Its quadrant weights are the counts of sides in their two
  planes, separated by the two signs. In cyclic order these
  alternate the planes, taking first one sign and then the other.
  Indeed these normals project onto the axes and their direction
  after orienting them towards axis i is given by the sign of
  their two nonzero coordinates' product. The side word uses its
  opposite sign. Interchanging the signs in either plane only
  reverses or rotates the cycle. Require half the cyclic total
  variation to be at most t−4.
* At an unpaired normal the total weight is at most t−4.
  Each repeated interior at its sides contributes one through
  the other occurrence. A private unpaired normal in H₂ or H₃
  needs another extra neighbour besides its axis, by
  056v §1 since that axis is a neighbour of X. Reserve one
  unit for this neighbour.

* At t = 5 at most two rays repeat in the untouched bases.
  Each repeated interior there needs a different paired group
  in this plane, necessarily one of the two, one or zero
  non-axis pairs. Its weights are 2,1,1,1. If i = 1 and g > 0
  we can use at most **3−H** such pairs. Indeed the full group
  touches all five bases untouched by X, so its wing leaves
  no base untouched. A wing with an ordinary mate would then
  contradict our choice of B.
* At most one private unpaired normal in H₁ has X as its only
  extra neighbour. If two did, delete their two bases. Both
  occurrences of Y remain. Select Y and meet the other eight
  bases by [027c](../zero-arcs/027c-nine-required.md). Then
  X is zero, so both omitted bases can be restored by selecting
  their respective normals when missed. They cannot be
  perpendicular since otherwise they are mates of X. Thus if
  s₁ = 3, at most one repeated interior can occur on the sides
  of such unpaired normals taken together. Each repetition
  would exhaust the allowance t−4 = 1 for its normal, forcing
  the only extra neighbour to be X.

## 3. Extra pairs to block the colourings

The [checker](mate_projection.py) adapts the search in
[extra_pole.py](extra_pole.py) and [double_pole.cpp](double_pole.cpp).
The only possible new perpendicular pairs are between interiors
or from an interior to a plane normal. As in 056z, use the
pair bound of 056y at every nonorthogonal v,z with z an axis.
An interior v without a mate perpendicular to z must have

    k(v) + r(v) + r(z) ≤ 8

unless it contacts a mate of z. Such a contact becomes a
requirement as soon as the current lower bound exceeds eight.
For a plane normal v, its links to other plane normals and
axes are already known. Include in particular any extra pair
from v to an axis which is a mate of z.

In addition to the rules of 056z use these tests.

* At each other wing with ordinary mate Y′ and private mate Z′,
  require k(Y′)+k(Z′) ≤ k(Y)+k(Z). The two terms on the right
  are completely fixed by the initial form.
* Enforce the last two projection restrictions of §2 on the
  actual contacts. Use the same row for every repeated
  interior as in 056z at t = 5. For any two private unpaired
  normals in H₁ require a further neighbour at one of them.
* Every active private ray needs an active extra neighbour,
  by [056aa](056aa-repairing-active-pairs.md) applied at X.
  For active ordinary rays retain the rule of 056z §2.
* In all but at most one pair context away from X, both active
  endpoints need at least two active contacts by
  [056ab](056ab-one-low-pair.md). For such an endpoint all
  extra neighbours are active. Allow one further contact for
  each active ordinary mate when the endpoint itself is
  ordinary. If even the available pairs and the degree
  allowance cannot reach two at one endpoint, the other
  contexts must reach two. This uses the original version of
  the contact count and can overestimate the directed count
  of [056ac](056ac-directed-contacts.md).

## 4. Verification

Run `python3 -B mate_projection.py` in this directory with a
C++20 compiler and assertions enabled. Use H = 3 throughout.

| Rays | Initial forms | Nodes | Unresolved leaves |
|---:|---:|---:|---:|
| 29 | 10,384 | 98,958,510 | 0 |
| 30 | 983 | 280,932,875 | 0 |
