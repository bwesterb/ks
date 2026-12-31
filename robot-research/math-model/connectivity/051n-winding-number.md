# Counting extra visits as well as turns

**Hand theorem.** Orient the rays of an uncolourable family of T
required real bases toward **any generic pole**, then project them
to the equatorial plane. Require a 1 in every listed basis and
forbid two perpendicular 1s. Count the bases on x as r(x).

There is a multiset of directed simple cycles of perpendicular
rays, visiting each x at least r(x) times, with

    Σ_C winding(C) ≤ T−1.                                          (1)

Here a step takes the positive azimuthal turn θ from x to y, between
90° and 270°. The winding is the sum of these turns divided by 360°.
Both orientations are available. A cycle of length two is allowed.

As in [051m §5](051m-cycles-of-quadrant-switches.md) write
price(C) for the sum of (θ−90°)/90° on the cycle. If there are e
visits in excess of the required 3T, the new bound says

    Σ_C price(C) + e ≤ T−4.                                        (2)

Thus **every extra visit costs another quarter turn**. One can
also use any nonnegative integral weights on the bases, repeating
the corresponding requirements, provided the positive part is
uncolourable.

At a pole belonging to the system we get a stronger form of the
**single cycle through the moving groups** of 051m. Its edges
must use specific projection directions in their groups. This
restricts both the rays on the cycle and their actual heights.

## 1. The graph theorem

This is an application of **Gallai's 1958 theorem** on weighted
cycle covering. See [Erdős, Frank and Kun, Theorem 4.2](https://arxiv.org/pdf/1205.6071#page=10).
Here is a short proof of the case needed, including integrality.

Place vertices of a graph on an oriented circle so adjacent
vertices are at different angles. A vertex a has nonnegative
integral weight w(a). With both directions available on each
edge, the vertices can be covered to their weights by directed
simple cycles of total winding **at most the maximum weight of
an independent set**. Assume every positive-weight vertex has a
neighbour.

Cut the circle away from all vertices and give arc ab cost q(ab)
equal to one if it goes across the cut, zero otherwise. The total
cost of a closed walk is its winding. Use a split vertex with
internal arc from inlet to outlet of cost zero and lower flow
bound w(a). Each graph arc goes from outlet to inlet, with the
cost just defined and lower bound zero. An integral circulation
is possible by using two-step returns. Take one of minimum cost.

Keep all arcs and add reverse arcs of negated cost wherever the
flow exceeds the lower bound. No directed cycle of negative cost
is possible, since it would give a cheaper integral circulation by
adding one on forward arcs and subtracting one on reverse arcs.
Take integer shortest distances from an additional vertex with
arcs of cost zero to all vertices. Write h(a) for the outlet
distance and h(a)+s(a) for the inlet distance. Then

    s(a) ≥ 0,       h(b)+s(b) ≤ h(a)+q(ab).

Both directions together imply s(a)+s(b) ≤ 1 on every edge.
So the s = 1 vertices are independent, ignoring isolated
vertices. Every positive external flow makes the displayed
inequality tight by its reverse. Summing with flow multiplicity
cancels the h terms. At a vertex with s(a) positive the internal
flow equals w(a), again by the reverse arc. Hence the cost is
Σ w(a)s(a). Splitting the circulation into simple cycles proves
the assertion.

Conversely for any integers h,s with the displayed properties,
every covering has winding at least Σ w(a)s(a), by adding the
inequalities around its cycles. Thus the bound has a directly
checkable dual. When the best independent set is a colouring,
it need not be obtainable from h,s for the specified order.

## 2. A generic pole

Use the graph of all perpendicular pairs on the covered rays.
For generic pole v orient a unit representative x by v·x > 0.
Write αₓ for the azimuth of the planar projection and

    ρₓ = (v·x) / √(1−(v·x)²).

If x and y are perpendicular, cos(αᵧ−αₓ) = −ρₓρᵧ < 0.
Thus every step is strictly between 90° and 270°. This still
works if two nonadjacent azimuths coincide.

Weight x by r(x). The weight of an independent set counts exactly
the required bases it hits. It is at most T−1. The graph theorem
now gives (1). Subtracting the total required weight 3T from four
times the winding gives (2).

In fact **any cyclic order** gives (1), with winding counting
crossings of a cut in that order. The geometric choice ensures
that every step has strictly positive excess over 90°. This is
what makes (2) useful.

## 3. A pole in the system

Assume v cannot be zero. Use all geometric bases and pairs.
Let t be the number of untouched bases, those missing v and all
its neighbours. Form the groups of [051l §1](051l-quadrant-switches.md).
The active rays are those distinct from v and nonorthogonal to it.
A pair of perpendicular horizontals, meaning neighbours of v, gives
one group of active rays perpendicular to either. An unpaired
horizontal gives another group of its active neighbours. Use a
singleton group for each remaining active ray. Leave out empty
groups.

Replace each group G by a clique of **four vertices**, one at
each of the four possible azimuths in that group, including
unoccupied positions. Call these positions slots. The four slots
are spaced by 90°. A perpendicular pair between different groups
gives an edge between the corresponding slots. Write w(a) for
the number of occurrences in untouched bases of the rays in slot a.
Give slot a weight **1+w(a)**.

An independent set selects at most one slot per group. Select all
active rays occupying the chosen slots. They are independent since
their projected dot products would have to be negative if they were
perpendicular. Thus at most t untouched occurrences are selected.
If every group contributes a slot, we can set v to zero and satisfy
all remaining requirements except possibly the untouched bases.
For each horizontal put zero if its active neighbours lie on
the line of the group's selected slot, one otherwise. Use the
line perpendicular to that horizontal as its line, even with no
active neighbours. The two sides of a horizontal pair have opposite
values. If both sides have no active rays choose either one. An
unpaired horizontal with no active neighbours may take one.
In a basis with one horizontal and two active rays, the latter
occupy opposite slots, so the prescription works. Hence when all
groups contribute, at most t−1 untouched occurrences are selected.

With g groups the maximum independent weight is therefore at
most g+t−1, including the case of a missed group. By §1 we can
cover the slots to their weights with total winding at most
g+t−1. Subtract the required 4g+3t from four times this. We get

    e + Σ_steps (θ−90°)/90° ≤ t−4,                                (3)

with e the number of excess visits to slots. Only consecutive
forward steps inside a group have zero cost. Both the coverage
and the order of the four slots matter.

## 4. Five untouched bases

Call a group moving if its four w values are not all equal. By
051l these are precisely the groups of total weight 1, 2, 3 or 5
before adding the unit weights. In each, the four w values consist
of a constant plus one extra occurrence on a nonempty proper run
of consecutive slots.

Suppose **at least two groups move**. Then the conclusion of
051m §4 sharpens as follows.

* One simple directed cycle of groups visits every moving group.
* **At each moving group the incoming contact arrives in the first
  slot of the run. The outgoing contact leaves in the last slot.**
* At any other group visited, the outgoing slot is one quarter
  turn **before** the incoming slot. In particular every such
  intermediate group comes from two perpendicular horizontals.
* The total excess of the directed contacts over 90° is 90°.
  Consequently the positive gap δ between consecutive group
  residues modulo 90° on the cycle satisfies

      sin δ = ρₓρᵧ                                                 (4)

  for the rays x,y supplying that contact.

For a proof take a cover in (3). At least one edge goes between
groups. Otherwise a group using exactly its weights and only
forward quarter turns has constant w, and each other group costs
at least one in (3). Two such groups cannot fit.

Contract all groups and retain only the steps between different
groups. This gives a nonempty circulation. On each directed
simple cycle the excess is a **positive multiple of 90°**, since
residues modulo 90° telescope. Thus there is exactly one cycle.
It consumes the whole budget in (3). There are no excess visits
and all steps inside a group are forward quarter turns.

Index slots modulo four. At a visited group let I and O be the
incoming and outgoing slots of the two external contacts. The
number of internal steps from j to j+1 is both 1+wⱼ−[O=j]
and 1+wⱼ₊₁−[I=j+1]. Thus

    wⱼ − wⱼ₊₁ = [O=j] − [I=j+1].

An unvisited group must have constant w. The identity gives the
stated slots at all visited groups. Each external step has strictly
positive excess less than 90°, since there are at least two. The
residues occur in cyclic order with precisely these excesses as
gaps. Taking the cosine of 90°+δ gives (4).

For instance if a group has just one occurrence and no horizontal
neighbour, its single ray has to supply **both** contacts. If an
intermediate group has no untouched occurrence, each of its two
sides needs a basis with a pair of active rays, assuming every ray
is covered. Such a group uses at least six rays outside the five
untouched bases. At count four no such expense follows.

### Relation to the old cost

At any t, write c(G) = Σⱼ (wⱼ − wⱼ₊₁)₊ as in 051m. The new
price in (3) dominates the minimum price of 051m. To see it, first
replace each internal step by the forward quarter-turn path between
its slots. This keeps winding and increases excess visits by its
previous angular cost. Now if a group has k external departures
and e(G) excess visits, the same conservation identity as above,
with visit counts in place of weights and multiplicities for I,O,
gives c(G) ≤ k+e(G). Indeed adding one to a visit count can
decrease the sum of positive differences by at most one.
Use the external steps as a circulation on groups, plus e(G)
unit loops at each G. Its total old price is at most the new
price. This also applies at a generic pole directly by (2).

## 5. Checks on two examples

Run [winding.py](winding.py) in this directory.

    python3 -B winding.py

The minimum winding is computed by the assignment method of 051m,
with edge cost zero or one according to whether the cut is crossed.
A return loop of cost one may be used there since every vertex has
a neighbour and a two-step return costs one. The script compares
the old price and the new price including extra visits.

| System | Generic chambers | Improved | Actual poles | Improved |
|---|---:|---:|---:|---:|
| Conway–Kochen 31 | 264 | 216 | 31 | 12 |
| Peres 33 | 336 | 216 | 33 | 12 |

**Every single test attains equality** in (2) or (3) for its
optimal cover. In particular at every generic pole in either
example the dual construction gives a selection missing just one
basis. The new price is congruent to t modulo four, which explains
many of the improvements. The eight generic chambers of CK31 with
old price 9 and new price 13 show that congruence alone does not
explain all of them.

As in 051m the chambers use the great circles perpendicular to
the rays, identifying antipodes. This counts regions, not volumes.
The angular order on a nonedge can change within one chamber. On
every directed cycle the sum of the positive turns is continuous
and an integer number of revolutions. Thus the winding and its
optimum are constant throughout the chamber. Neither example has
an actual pole with five untouched bases.
