# A common cycle when five bases survive a plane cut

**Hand theorem.** Suppose a real ray v cannot receive zero.
Use all perpendicular pairs and geometric bases in dimension
three. Remove v and its neighbours. Let t be the number of bases
left, called untouched. Group the remaining rays by their
horizontal neighbours as in
[051l](051l-quadrant-switches.md). Make one vertex per group, with
edges for perpendicular pairs across groups. Keep parallel edges.

When **t = 5**, count incidences with untouched bases at each
group, counting multiplicity. **One simple cycle must visit every
group whose count is 1, 2, 3 or 5**, provided there are at least
two such groups. A two-edge cycle may use parallel edges. A group
with count four has one incidence in each quadrant and may be
omitted.

There is also a direction and angle condition on this cycle.
Run once around it. Each step uses the projected directions of
the two rays supplying the edge. Take the positive directed
angle, subtract 90°, and sum over steps. The sum must be exactly
**90°**. At a group one may enter and leave at different rays.

The result comes from a general cycle bound at any t. It also
applies about a generic axis, without removing any rays. For the
generic case see §5. The proof uses a minimum cost circulation
with a short proof of integrality included below.

## 1. Groups and colours

Use v as vertical. Call its neighbours horizontal and write the
other rays except v as (b,1), with b a nonzero planar vector.
These are the active rays. For each perpendicular pair of
horizontals, group all their active neighbours together. At each
unpaired horizontal group its active neighbours. Each remaining
active ray forms a group on its own. This is a partition since
an active ray can be perpendicular to at most one horizontal.

The angles of b in a group agree modulo 90°. Choose a generic
origin and write each azimuth as

    90° k(x) + φ(G),     k(x) in ℤ/4,     0 < φ(G) < 90°,

where x belongs to G. Perpendicular active rays satisfy b·b′ = −1
and thus get different colours k. For a directed perpendicular
edge from x in F to y in G write

    D(x,y) = k(y)−k(x) mod 4 in {1,2,3},
    ℓ(x,y) = D(x,y)−1.

Use both directions. The positive directed azimuthal turn θ
from x to y satisfies

    0 < θ−90° = 90° ℓ(x,y) + φ(G)−φ(F) < 180°.                  (1)

These inequalities hold also for a perpendicular pair inside
one group, which has opposite colours and cost one.

Suppose we subtract an arbitrary integer h(G) from all colours
in group G, keeping every active perpendicular pair properly
coloured. Selecting all active rays of any one colour j still
extends to meet every base other than the untouched ones with
v zero. Indeed the neighbours of a horizontal have a common
colour parity. Give that horizontal zero if the parity agrees
with j, and one otherwise. Perpendicular horizontals have
opposite parities. Empty sides admit the compatible assignment.
Two active rays in a base through a horizontal have opposite
colours. These properties persist under all the group shifts.

Consequently among the t untouched bases, each colour must be
missing at least once, also after any such shifts. Each of the
t bases misses exactly one colour.

## 2. A simultaneous bound

In a group G let wᵢ count active occurrences of colour i in
untouched bases. Define its demand

    c(G) = Σᵢ (wᵢ₊₁ − wᵢ)₊ = ½ Σᵢ |wᵢ₊₁ − wᵢ|.

It does not change under a shift. Suppose a set of groups can
each reduce its colours by one, allowing **any subset** to
make the change simultaneously with all active edges still
proper. Then

    Σ_{such G} c(G) ≤ t−4.                                      (2)

Indeed, if mᵢ bases currently miss i, group G uses up wᵢ₊₁−wᵢ
of these misses. Switch just the groups for which this is
positive. At least one miss must remain, so the positive terms
sum to at most mᵢ−1. Now sum over i.

For instance, take the directed graph on groups using just the
cost-zero arrows. It is acyclic by (1). For any antichain under
reachability, first switch its strict predecessors. Now any
subset of the antichain can switch. This follows since the
only possible collision at a single step of this sweep is an
unswitched ray followed along a zero arrow by a switched ray.
Thus (2) bounds the total demand of **every antichain**. The
next proof allows several successive sweeps to interact.

## 3. Covering the demands by cycles

Use the directed graph on groups with costs ℓ. Add a loop of
cost one at every group. Then **there is a multiset of directed
simple cycles visiting each G at least c(G) times, of total cost
at most t−4**. Costs and visit counts are integral. Every cycle
costs at least one, since the zero arrows are acyclic.

Split each group into an inlet and outlet, joined in this order
by an arc of cost zero with lower flow bound c(G). All other
arcs go from outlets to inlets, with lower bound zero. Include
the loops just added as outlet-to-inlet arcs. We need an integral
circulation, meaning flow conserved at each node and all lower
bounds obeyed. Repeating the loops gives a feasible one. Choose
an integral circulation of minimum cost.

Keep all arcs and add a reverse arc of negated cost whenever
its forward flow exceeds the lower bound. No directed cycle
in this residual graph has negative length. Otherwise augment
around it by one unit, decreasing flow on arcs traversed in
reverse, to reduce the cost. Take shortest distances d from a
new source with a zero arc to every node. These are finite
integers, since we can discard cycles on shortest paths.

Put

    h(G) = d(outlet of G),      z(G) = d(inlet of G) − h(G).

The internal arc and the return loop give 0 ≤ z(G) ≤ 1.
For every original arrow from F to G the distance inequality is

    h(G) + z(G) ≤ h(F) + ℓ(x,y).                                 (3)

Subtract h(G) from all colours of G. We can now subtract one
more independently at each group with z(G) = 1. In fact for
any choices 0 ≤ u(G) ≤ z(G) of integers, (3) gives

    D(x,y) − (h(G)+u(G)) + (h(F)+u(F)) ≥ 1.

The reverse arrow gives the upper bound three. This proves
properness, so (2) bounds Σ c(G) z(G) by t−4.

That sum is exactly the circulation cost. On every positive-flow
external arc, including a return loop, (3) is tight by its
reverse. The h terms cancel by flow conservation. The remaining
term z(G) multiplies the flow through G, which is exactly c(G)
whenever z(G) is positive, again by the reverse of the internal
arc if it carries excess. Decomposing the resulting integral
circulation into simple cycles proves the theorem.

In particular this construction is a test with an exact dual
witness. A minimum cost above t−4 supplies shifts and simultaneous
switches that actually give a colouring with v = 0. No search
over switch sequences is needed.

## 4. Five untouched bases

An untouched base has at most one member of a given group, by
051l §1. If t = 5, every demand is at most one. A zero demand
requires all four weights equal, hence total zero or four. A
total of four with demand one is impossible. A nonconstant
vector of demand one consists of a constant background plus
ones on a single nonempty proper run of consecutive colours.
Thus the positive demands are **exactly** the counts 1,2,3,5.

The cycle budget is one. When two or more groups have positive
demand the cycle cannot be a loop and must visit all of them.
Equation (1) telescopes, giving the asserted total excess of
90°. The residues φ of all groups on this cycle are distinct
and occur in its cyclic order, since every increment in (1)
is strictly positive and the sum is one quarter turn. Exactly
one edge has cost one and all others have cost zero. After
cutting at that edge we see all the positive groups on a
single path of zero arrows.

This gives a graph test without any coordinates or colours. A
group count above five is impossible, and for at least three
positive groups, all of them must lie on a common simple cycle.
For example deleting one group cannot separate two others of
positive demand. More generally, deleting k ≥ 1 groups leaves
at most k components containing positive groups. This follows
by cutting the cycle into at most k pieces.

## 5. A generic frame forces efficient rings

Now take any uncolourable family of T listed bases, with the
perpendicular pairs imposed. The pole v can be a generic direction
outside the family, perpendicular to no ray. Take one group per ray.
The same proof works directly for **listed** bases since there are
no horizontal extensions to check. All rays may be assumed covered.

Write r(x) for the number of listed bases through x. There is a
multiset of simple directed cycles of perpendicular rays visiting
each x at least r(x) times, satisfying

    Σ_C price(C) ≤ T−4,
    price(C) = Σ_{x→y in C} (θ(x,y)−90°)/90°.                    (4)

Every price is a positive integer by (1). We can dispense with
the artificial loops. Replace each by a triangle through its
ray, which also costs one, since the colours on a triangle are
three consecutive colours in one of the cyclic orders. Use
that order to go around the triangle.

For a cycle C of length m and price k,

    m + k ≡ 0 mod 4,         Σ_C (m−3k)/4 ≥ 3.                    (5)

Indeed going around the cycle adds up the positive directed
angles θ to a multiple of 360°. There are at least 3T visits
in all, giving the inequality by (4).

Thus for **every** generic pole there is a simple ring satisfying

    m ≥ 3k+4,        k ≥ 1.

The shortest possibilities are seven rays at price one and ten
at price two. A price-one ring has all projected turns between
90° and 180° and excess above 90° totalling just 90°. This is a
statement about projections along the chosen pole. The turns in
[060d](../holonomy/060d-odd-rings.md) concern instead the actual
rotations around the successive rays.

There is an alternative interpretation of the price. Orient each
ray x toward v, and write ρₓ for the height divided by the planar
projection length. The smaller of the two prices on the opposite
arrows of an edge xy, before summing on a cycle, is

    asin(ρₓ ρᵧ) / 90°.

This follows from the projected dot product. The price on the
other arrow is two minus this. Thus (4) links real heights,
cyclic order and all base multiplicities in a single inequality.

## 6. Exact checks and a sharpness example

The minimum circulation cost equals the cost of a small assignment
problem. Make c(G) copies of each group. The cost of matching a
copy of F to one of G is the shortest cost of a **nonempty**
directed walk between the groups. Assign the copies bijectively
to themselves. Any assignment yields the required circulation
by tracing its walks. Conversely take simple cycles of a
circulation, designate c(G) visits to each G and pair consecutive
designated visits around each cycle. This gives an assignment
at no greater cost. Cycles with no designated visit can be dropped.

Run [quadrant_cycles.py](quadrant_cycles.py) in this directory.

    python3 -B quadrant_cycles.py

It checks the assignment by matching primal and dual integers.
For the generic case the counts below are **numbers of chambers**,
identifying antipodes. They are not frame volumes. Both examples
attain T−4, so the four-unit saving in (4) cannot be increased.

| System | T | cost 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | 17 | 8 | 52 | 64 | 92 | **48** |
| Peres 33 | 16 | 0 | 96 | 120 | **120** | 0 |

For a fixed cycle the price is constant as the pole ranges over
a chamber of the great circles perpendicular to the rays. The
directed projected angles vary continuously there and (4) gives
an integer. No ray can be parallel to an interior pole, since each
ray has a neighbour. Changing the pole to its antipode reverses
all cycles, preserving the optimum.

To visit every chamber use the intersections of pairs of great
circles. At each intersection follow each incident circle a
little way in each direction and then perturb to each side by
a smaller amount. Every chamber has such a corner and adjacent
side. Signs at the successive scales are evaluated lexicographically
and an actual interior pole is checked in exact arithmetic.
The program also tests the actual rays as poles with group
contraction. Neither example has an actual pole with t = 5.
