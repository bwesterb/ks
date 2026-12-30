# Thirty-five contacts through ten repeated occurrences

**Theorem.** Take any family of T distinct real orthogonal triples
covering n rays in dimension three. Impose exactly one 1 per listed
triple and at most one per orthogonal pair. If no colouring exists and

    3T − n ≤ 10,

then at least **35 pairs of disjoint listed bases are in contact**
through a perpendicular pair. In particular this covers **every**
11-, 12- or 13-base family on 29 or 30 covered rays, with arbitrary
multiplicities. At 12 bases the result goes down to 26 covered rays.
As in [045](045-two-averages.md) a single perpendicular pair can supply
several contacts. No graph enumeration is needed.

An odd cycle of bases may prevent a choice of representatives from
giving a colouring. The new geometric observation is that the
directions that keep an entire odd orthogonality cycle above the
one-third threshold lie, up to antipodes, in a region of diameter
at most **19.48°**. Two such regions are small enough to absorb in
a slightly different mixture of the two experiments.

## 1. Diameter of the exceptional directions

Let x₁,…,xₖ be an odd cycle of rays with consecutive rays perpendicular,
including the last and first. For a uniform direction p the probability
that all satisfy |p·xᵢ| > a = 1/√3 is at most

    (3√2−4)/16 < 0.015166.                                      (1)

Take unit representatives oriented to make all projections positive.
Such a sign pattern is unique up to simultaneous reversal. Indeed
in the plane normal to xᵢ both adjacent representatives have dot
product with the normalized projection of p strictly above
a/√(1−a²) = 1/√2. They therefore have positive dot product with
one another. This fixes the relative signs at distance two around
the cycle, and steps of two visit the whole odd cycle.

For one fixed orientation take any two distinct successful directions
p and q. They cannot be antipodal. Project the representatives to
the plane spanned by p,q and normalize. The projections still have
positive dot products above a with both p and q. Writing α = acos a
and δ for the angle between p and q, the projected directions lie
in an open arc of length 2α−δ. If this is at most π/2, consecutive
projections have strictly positive dot product. Perpendicularity then
requires the components normal to this plane to be nonzero with
alternating signs. That is impossible around an odd cycle. Hence

    δ < 2β,               β = α−π/4,        cos(2β) = 2√2/3.

Here is an elementary area bound. Orthogonally project the region
of successful directions onto the tangent plane at any one of
them. The projection is injective, with area factor at least
cos(2β), and has planar diameter at most the chord 2 sin β.
Any bounded open planar region of diameter d has area at most
πd²/4. Indeed centre each vertical slice as an interval of the same
length. This cannot increase diameter, since the largest vertical
difference between two slices was at least half the sum of their
lengths. Repeat horizontally. The result has both reflection
symmetries and lies in the disk of radius d/2. The two operations
preserve area by integration of slice lengths.

Thus our spherical area for one orientation is at most
π sin²β / cos(2β). Include both orientations and divide by 4π to
obtain (1).

## 2. A bound with an odd cycle count

The incidence graph has the bases on one side, their rays on the
other and edges for membership. Write o for the number of simple
cycles using an odd number of bases, counted without orientations
or starting points. Let N count contacts and let m = m(A,x) count
the contacts supplied at each occurrence, with repetitions of
opposite rays. Put h = Σ (m−2)₊. We prove

    1000000 ≤ 29090 N − 254 h + 4854 o.                         (2)

This holds without a bound on 3T−n. In particular N ≥ 35 if o ≤ 2
and N ≥ 34 if o ≤ 8.

Use the experiments of 045. The winner charges W always sum to at
least one, by [044](../winner-contact/044-simultaneous-winners.md).
Indeed a cycle in the representative argument of 045 is impossible
for winners, since strength strictly increases along every arrow.

For the other experiment let a candidate have squared projection
above one third. If a candidate choice avoiding contacts exists,
the representative argument must produce an odd directed cycle.
The corresponding odd incidence cycle has all its ray vertices
candidates, and these form an odd orthogonality cycle. Outside the
union of these events the Hall argument of 045 still applies, so

    Σ C ≥ 1 − o (3√2−4)/16.

Take M = (17W+8C)/25 this time. The local bound below gives

    1000000 M ≤ 14545 min(2,m) + 14291 (m−2)₊.                 (3)

Sum and apply (1), with 10⁶(8/25)(3√2−4)/16 < 4854, to obtain (2).
For o ≤ 2 the right side at N ≤ 34 is at most 998768.

## 3. Checking the local bound

Use the functions f and h(d), and constants q, h₀ of 045. Here h(d)
is a probability, distinct from the count h in (2). Write
L = 1/(π√2) = f′(0). For m = 0 there is no charge. When marks
occupy just one quarter, let u,v be the two gaps to its endpoints
and set s = u+v. The intersections with the two mates in (2) of
045 contribute at least h(u)+h(v) ≥ 2h(s/2). Bound the other gaps
in the occupied quarter by their length times L. Then

    25 M ≤ 17(1/√2−2/3)/2 + 4m h₀ + V(s),
    V(s) = 17(2f(s/2)−s L) − 8h(s/2),                  0 ≤ s ≤ q.

When both quarters are occupied take the sums s,t of the adjacent
gap lengths at each mate, as in 045. We have s+t ≤ π. Then

    25 M ≤ 17(1/√2−2/3) + 4m h₀ + U(s)+U(t),
    U(s) = 17(2f(s/2)−s L) − 4(2h(s/2)−h(s)),          0 ≤ s ≤ π.

Duplicate marks cause no problem since a repeated mark adds zero
gap length and simply contributes to m. The numerical estimates,
rounded up in units of 10⁻⁸, are

| Case | Bound on M |
|---|---:|
| One occupied quarter, m = 1 | 1451081 |
| Both quarters occupied, m = 2 | 2908251 |
| Increment 4h₀/25 per further mark in either formula | 1429063 |

These give (3). Run `python3 -B odd.py` from this directory.
[odd.py](odd.py) uses the directed intervals of [check.py](check.py)
at spacing Δ = π/512. For U and V the absolute second derivatives
on their smooth pieces are bounded by 2 using |f″| ≤ 1/15 and
|h″| ≤ 1/5, and their first derivatives are continuous. Round s,t
to adjacent grid nodes with their respective means, using a common
uniform offset in [0,1] before flooring s/Δ and the complementary
offset for t/Δ. This preserves s+t ≤ π almost surely. Each function
costs at most Δ²/4 in interpolation. The maximum over grid pairs
uses a running maximum of U over all nodes allowed for the other
argument.

## 4. Branching at a repeated ray

Assume N ≤ 34. We will show that every ray in the union of the
incidence cycles has degree two **in that union**.

At a ray x occurring in k listed bases call its perpendicular
neighbours outside these bases extra neighbours. Call the other
members of its bases which occur at least twice shared mates.
Use only rays in the union of the bases. At the occurrence (A,x)
the distinct marks are exactly all the extra neighbours and all
the shared mates outside A. Indeed for any such mate choose a
supplying base other than the one through x. This base and A are
disjoint, as in section 1 of 045.

Write D for the number of duplicate marks as in 045. The winner
bound per distinct mark is A₀ = 2f(π/4)−1/3, by the gap formula
with one mark and concavity. We need 1 ≤ A₀(2N−D), whereas
64A₀ < 1. Thus D ≤ 3.

Suppose x has at least three bases containing another shared ray.
Then k ≥ 3 and x has z ≥ 3 shared mates. At each such mate y
take an occurrence outside the base through x,y. All k−1 other
bases through x supply the same mark there, contributing at least
k−2 duplicates. Hence D ≥ z(k−2). Equality D = 3 is now necessary,
with k = z = 3. There are no extra neighbours of x, since even
one would give k−1 further duplicates at an occurrence of that
neighbour.

We can charge x itself just once. Select all shared winners, then
the private winners from bases still unhit. Every base is hit.
A selected perpendicular pair is either extra or two shared mates.
Charge the weaker end, which wins some base and loses to an extra
neighbour or shared mate. For every other ray the previous
occurrence bounds still cover this event. At x there are six
distinct marks counted over its three occurrences. Replace these
six charges by the single bound from
[019](../four-bases/019-no-four.md) for three bases and three
blockers,

    F(3,3) = 9 f(π/3) − 2.

There are at most 68−3−6 = 59 other distinct marks counted over
occurrences. Yet 59A₀+F(3,3) < 0.9881, checked in odd.py. This
contradiction proves the claim, since any base on an incidence
cycle uses at least two shared rays.

## 5. At most ten repeated occurrences

Keep just the union of the incidence cycles and suppress each ray
vertex, now of degree two. We get a graph G on bases, with one
edge per retained ray. It has at most 3T−n edges, since each such
ray was counted at least twice. The graph is simple, subcubic
and has girth at least five by the common normal argument of
[041](../matching/041-shared-rays.md). Its odd cycles correspond
exactly to the incidence cycles in o.

Two components containing cycles cost at least ten edges together.
If there are two, each is a five-cycle. For one connected component
with e edges and v vertices the dimension of the cycle space is
e−v+1, by taking a spanning tree and one cycle for each non-tree
edge. With dimension at most two there are at most two odd cycles
since parity of edge count is a linear functional over the two
element field.

It remains to exclude e−v+1 ≥ 3 with e ≤ 10. Then v ≤ 8 and
e ≥ v+2. The graph has minimum degree two. Its number of degree-three
vertices is 2(e−v) ≥ 4. Girth at least five gives

    v(v−1) ≥ Σ deg² ≥ 4v+20

by counting distinct vertices at distances one and two. Thus
v = 8, e = 10 and exactly four vertices have degree three.

Suppress the degree-two vertices. The resulting cubic multigraph
has four vertices and no bridges since all edges were on cycles.
It has no loops since the third edge at a loop would be a bridge.
A parallel pair would require another parallel pair on the other
two vertices by cubicity. These would give two vertex-disjoint
cycles in the original graph, impossible on eight vertices. Thus
the multigraph is K₄.

The four triangles of K₄ lift to cycles of total length 20. Each
must have length five. Subtracting these equations gives equal
lengths on opposite edges. The three lengths add to five. Lengths
1,1,3 would give a square, leaving only 1,2,2. The two opposite
unit edges represent two rays each lying in two bases. The four
paths of length two match their four leaves in perpendicular pairs.
This is excluded by the dilation argument for four leaves in
[020](../threefold/020-two-stars.md), also called obstruction A in
[022](../loose/022-flat-realizations.md). The argument concerns
only those rays and therefore also applies when other bases exist.

This proves o ≤ 2 under the assumption N ≤ 34. Equation (2) gives
the contradiction, completing the proof.
