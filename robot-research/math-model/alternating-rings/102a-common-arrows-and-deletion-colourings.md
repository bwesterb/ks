# Common arrows and deletion colourings

Fix a generic pole of an uncolourable family, and use the graph
of [102 §2](102-exact-visits-and-a-single-ring.md#2-extracting-a-single-exchange).
A ring below is a simple negative directed cycle in that graph.
We write its old arrows x → v and its new arrows y → v in
the original circle direction. In the two-copy graph the
corresponding arcs are left(x) → right(v) and right(v) → left(y).

**Common-arrow test, by hand.**

* If an old arrow of basis B is used by **every** ring, then
  there is an independent selection hitting all bases except B.
* If a new arrow on an extra pair uv is used by **every**
  ring, then there is a selection hitting all bases, violating
  just that perpendicularity. Both u and v are selected.

The converses at a fixed pole need not be assumed. Both tests
are polynomial for that pole. For each of the two systems below,
taking the union over poles detects **all** the individually
essential bases and extra pairs.

## 1. Proof

Delete the specified arc from the two-copy graph. By hypothesis
no negative cycle remains. Take the shortest distances f on
the left as in 102. With an old arrow removed, the old gaps in
102 §1 have length zero except possibly that one. The arcs at
the vertices still give an independent set at any generic phase.
Thus all bases other than B are hit. B must be missed since
the family is uncolourable.

When removing a new arrow u → v, leave out just u from the
minimum defining A(v). The old predecessors of v are still
present since uv is extra. All old gaps have length zero.
The disjointness argument holds for every pair except possibly
uv, so the resulting selection hits all bases. It must include
both u and v.

In either case we also get a family of ordinary ray-deletion
colourings. In the first case delete any one ray of B, in the
second case either endpoint of the pair. Keep the remaining
labels unchanged.

At one pole all the common new arrows on extra pairs must have
distinct tails and distinct heads. To see it, take **one** ring,
which contains them all. In particular at most two such pairs
meet any one ray, and if two meet they must point in opposite
senses there. The same restriction holds separately for common
old arrows. A ring of k exchanges can certify at most k distinct
common old arrows and at most k distinct common new arrows.

## 2. A sufficient condition for a common arrow

Orient towards p and use the azimuths. Suppose a selection S
violating just one constraint has all its azimuths in an open
semicircle. Equivalently there is a unit vector q perpendicular
to p such that

    (p·x)(q·x) > 0     for all x in S.                          (1)

Then the violated constraint is detected by the common-arrow
test. For an extra pair, its compulsory new arrow goes forward
inside that semicircle.

Indeed cut the circle so the selected angles are in (0,π).
Assign to each vertex u an integer s(u) = 1 for selected and
0 otherwise. For an extra pair violation omit its short arrow.
For all other directed perpendicularities put

    c(u,v) = [αᵤ > αᵥ].

There are integers h(v) such that

    h(v) ≥ h(u) + s(u) − c(u,v)                                (2)

on all the retained arrows. To prove this, consider a closed
walk. Its winding equals the sum of c. From one visit to S
to the next there are at least two steps, each exceeding π/2,
or the one remaining long step on the violated pair. In either
case the total turn exceeds π. The selected endpoints are in
(0,π), so this part crosses the cut at least once. This also
works for return to the same selected vertex. Thus every closed
walk has nonpositive total weight for s(u)−c(u,v), proving (2)
by longest paths from a source.

Put b(u) = h(u)+s(u). At each hit basis (2) is tight all the way
around, because the three cut counts sum to one. At a missed
basis its total slack is one, so exactly one old arrow has slack
one. For each tight old arrow x → v and every retained y → v
we have

    b(y) − b(x) ≤ c(y,v) − c(x,v).                              (3)

The sum of these inequalities on any ring avoiding the exceptional
arrow would contradict its negative cost. Indeed the θ differences
of 102 telescope to 2π times the corresponding differences of
cut counts on a ring. This proves the claim.

Thus a useful way to produce a compulsory arrow is to have two
orthogonal directions in the **same open sign chamber** of the
selected rays. The condition makes no demand on the signs of
the remaining rays, apart from taking p generic. Small rotations
of the orthogonal pair preserve the strict inequalities.

## 3. Exact checks

[rings.py](rings.py) uses the chamber enumeration and exact
quadrant signs of
[051m §6](../connectivity/051m-cycles-of-quadrant-switches.md#6-exact-checks-and-a-sharpness-example).
A chamber here is for the great circles perpendicular to the
entire ray list, identifying antipodes. These are counts of
regions, without volume weighting.

The orientation of each basis is constant inside a chamber,
since its successive angles are strictly between π/2 and π.
The cost of a ring is a continuous integral multiple of 2π,
hence constant. Antipodes reverse the arrows and swap the two
copies, preserving lengths and the underlying tested constraints.
It suffices to compare quadrants for the cut counts on edges,
since adjacent vertices cannot share a quadrant.

For each chamber find a shortest negative closed walk by
dynamic programming on the number of exchanges. The first
such walk is simple in the two-copy graph, since otherwise
one part would be negative and shorter. Only arrows on this
one witness can be common. For each candidate remove it and
test for negative cycles by relaxation. Use (3) as the
difference constraints, writing the potential in whole turns
after absorbing the vertex angles. With a potential b the
integral starting point at v is

    max over retained y → v of b(y) − c(y,v).

Select v when b(v) exceeds that value. The script checks
every produced selection against the original graph and bases.
It checks essentiality separately by ordinary branching on
unhit bases, removing one constraint at a time. Removing a
basis leaves its three pair constraints in force.

| System | Chambers | Shortest ring k | Detectable bases per chamber | Detectable extra pairs per chamber |
|---|---:|---:|---:|---:|
| Conway–Kochen 31 | 264 | 10–23 | 4–17 | 3–10 |
| Peres 33 | 336 | 13–24 | 9–13 | 7–18 |

In Conway–Kochen all 17 bases and 20 extra pairs are essential.
Each basis is detected in at least 116 chambers and each extra
pair in at least 40. Four chambers detect **all 17 bases at
once**, in the sense that any of them may be chosen as the
sole failure there.

In Peres 13 of 16 bases and all 24 extra pairs are essential.
Each essential basis is detected in at least 216 chambers,
and every extra pair in exactly 195. The three undetected
bases remain impossible to miss alone even without the order
restriction.

From this directory run

~~~bash
python3 -B rings.py
~~~

There is no general assertion here that an arbitrary essential
constraint has a pole passing this test.
