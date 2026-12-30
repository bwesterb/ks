# Eight contexts forcing zero would have almost every pair in contact

**Theorem, computer-assisted.** Fix a real ray v in dimension three.
Suppose at most eight required orthogonal triples rule out a colouring
with v assigned 1. Enforce at most one 1 in every orthogonal pair.
Extra rays or unrequired geometric triples are allowed.

There must be **exactly eight different required triples**, all missing v.
Call a triple touched if one of its rays is perpendicular to v. Delete
all such perpendicular rays, leaving one active pair per touched triple
and a full active triple otherwise. The eight active contexts are
**pairwise disjoint**. Every active ray has an orthogonal neighbour in
another context. The following are the only cases left.

| Touched pairs | Full triples | Distinct active rays | Contacts needed | Missing contacts allowed |
|---:|---:|---:|---:|---:|
| 3 | 5 | 21 | ≥27 | ≤1 |
| 4 | 4 | 20 | ≥26 | ≤2 |

In the second row at least one missing contact is between two touched
pairs. A contact uses disjoint original triples and an orthogonal pair
of active rays between them. There is at most one such pair by the
common perpendicular argument of [036](../frame-average/036-ten-bases-always-colour.md).

This also applies to active contexts spanning v, by completing pairs in
their planes. For an uncolourable family of T required triples with v in
T−8 of them, take the remaining eight by
[round 32](../../notebook/32-forcing-a-zero.md). In particular
[024d](../single-centre/024d-five-untouched.md) leaves only the first
row when all geometric triples are required and there are at most
30 rays.

The proof below works directly with directions. It uses no graph
enumeration. The two rows are necessary conditions. Both are excluded in
[027c](027c-nine-required.md).

## Angular selection

Ignore triples through v. A triple missing v has at most one ray
perpendicular to v, called horizontal. All other rays in the triple
are active. We need an independent transversal of these active
contexts. Adding v and assigning the other rays zero then works.

The order lemma of [044](../winner-contact/044-simultaneous-winners.md)
allows a useful relaxation. Take **any** random subset of active rays,
without assuming independence. If every context meets it, rank the
selected rays first, other active rays next and horizontals last. Break
ties consistently and take the strongest ray in each triple. If no
disjoint triples have perpendicular winners, there is a colouring with
v assigned 1. Indeed, process winners from weakest to strongest, taking
each unless it conflicts with one already taken. If a triple is missed,
its winner y was refused by x winning another triple. The two triples
cannot meet at y since x was the weaker winner. They cannot meet at x
since the triple was missed. Meeting at any other ray forces y into
the triple won by x, again impossible.

Consequently, if v cannot be 1 then either some active context missed
the random subset, or a contact has **both ends selected**. Count only
one copy of each distinct pair of contact ends, even if supplied by
several pairs of triples.

Represent every active ray x by a unit vector pointing towards v. Write
c(x) = (x·v)², so 0 < c(x) < 1 and the heights c sum to one in each
active context. For perpendicular x,y with heights c,d, their horizontal
projections have angular separation π D(c,d), with

    D(c,d) = 1/2 + atan √(cd/(1−c−d)) / π.

Indeed the cosine of the separation is −√(cd/((1−c)(1−d))). Use D = 1
at c+d = 1 with both heights positive. On the axes of the closed
triangle c,d ≥ 0, c+d ≤ 1 put D = 1/2, including (0,1) and (1,0).

Choose a row t of an angular table with probability pₜ/P, where P
is the sum of the row weights. Choose one uniform point on the
azimuth circle. In row t select x if this point lies on an arc about
its projected direction, of half-width π wₜ(c)/pₜ. Use 0 ≤ wₜ ≤ pₜ,
omit arcs of zero width and ignore rows of zero weight.

The probability of selecting a ray of height c is U(c)/P, where
U(c) = Σₜ wₜ(c). For a perpendicular pair put s = wₜ(c)+wₜ(d).
An upper bound on the weighted contribution of row t to selecting
both rays is

    max(0, (s − pₜ D)/2, s − pₜ).                               (1)

For the separation along either of the two ways around the circle,
the intersection length is at most the positive part of the sum
of the half-widths minus that separation. Add the two bounds and
use D ≤ 1 to obtain (1). When either ray lies below the activation
threshold of this row, use zero instead.

Let Q(c,d) majorise the sum of these bounds over the rows. Define

    B = min [U(c)+U(d) − Q(c,d)]                          c+d = 1,
    L = min [U(c)+U(d)+U(f) − Q(c,d)−Q(c,f)−Q(d,f)]      c+d+f = 1,
    C = max Q(c,d)                                       c+d ≤ 1,

with nonnegative heights. By the first two inclusion-exclusion
terms, B/P and L/P are lower bounds on the chance of hitting a pair
and triple respectively. Thus for b pairs among eight contexts and
m **distinct** active contacts, impossibility with v assigned 1 implies

    (8−b) L + b B − m C ≤ 7 P.                                  (2)

The use of an upper bound on overlaps lets us widen the arcs just
where the coverage argument of [025b](../cap-cover/025b-seven-cannot-cover.md)
is most restrictive. These arcs need no common interpretation as
a cap in three dimensions.

## Applying the certificates

Run `python3 -B check.py` in this directory with assertions enabled.
The [checker](check.py) verifies the following integer data.

| Table | L | B | C | P | Excluded (b,m) |
|---|---:|---:|---:|---:|---|
| [3](arcs3.txt) | 89418754550 | 88546262452 | 485674784 | 100000000012 | b ≤ 2, or b = 3 and m ≤ 26 |
| [4](arcs4.txt) | 89000341586 | 88788620592 | 445812166 | 100000000014 | b = 4 and m ≤ 25 |
| [5](arcs5.txt) | 87405088695 | 89216867955 | 314758474 | 100000000012 | b = 5 and m ≤ 26, or b ≥ 6 |

In each excluded case the left side of (2) strictly exceeds the right.
With fewer than eight triples missing v, pad to eight by choosing further
triples in general position without any contact. This gives m ≤ 21, so
the same bounds apply. The generic choices avoid only finitely many
equalities and right angles. The argument therefore also covers lists
with repeated triples, after deleting repetitions.

### Four pair contexts cannot all be in contact

Put v vertical and represent each active ray by (z,1), where z is
a nonzero planar vector. Each pair spanning v has planar vectors
z and −z/|z|². They lie on opposite sides of the origin.

Suppose four pairs are mutually in contact. Their four planar lines
are distinct, as pairs on the same line have the same horizontal
completion. Across any two pairs, **all four** scalar products of
the corresponding unit representatives in space are nonnegative.
Indeed, for the contact x ⟂ y choose unit vectors with
a = v·x > 0 and b = v·y > 0. Their opposite options are positive
multiples of v−a x and v−b y. The remaining three signs follow
from a, b and 1−a²−b² ≥ 0.

Thus any two planar vectors among these eight have scalar product
at least −1. Their convex hull contains the origin in its interior
and every vector z lies on the boundary, supported by its opposite
option through the equality of scalar product to −1.

Take the contacting options p and q in planar coordinates. The
support line p·z = −1 contains both q and the opposite of p. No
third vector can lie strictly between these two. Such an interior
point of a face has only one supporting line. Its own opposite
option would have to be p, which already has its unique partner.
Hence q and the opposite of p are consecutive in angular order.
The corresponding two lines must be consecutive modulo π. Four
lines cannot be pairwise consecutive, a contradiction.

This requires at least one missing contact among four pairs.
Among five pairs it requires at least two missing contacts, since
a single missing edge would leave four pairwise contacting pairs.
Table 5 now eliminates five pairs as well.

### Shared rays and private rays

Only b = 3 or 4 remain. In either row at most one pair of contexts
can share an active ray. Indeed pair contexts never share an active
ray, because the other option is determined by v and that ray.
A shared active ray costs one missing contact, in addition to the
missing contact among four pairs if b = 4.

Suppose A and B share an active ray x. They exhaust the missing
allowance outside pairs of touched contexts. If x is orthogonal to
an active ray y in a third context D, then D cannot share an active
ray with A or B. Nor can D meet either triple at a horizontal ray.
Sharing a horizontal ray puts the active pairs in the same plane
and the orthogonal pair x,y would then force them to coincide.
So A,D and B,D supply the same contact x,y twice. This costs one
more in the count m than allowed by the table. If there is no such
y, choose x and use the result for at most seven contexts on the
other six. Hence there is no shared active ray.

Finally, if an active ray has no active neighbour beyond its own
context, solve the other seven and add this ray. This proves the
claimed minimum of one external contact at each ray.

## Verifying all heights

Each table starts with N = 48 and the number of rows. A row lists
an activation index e, weight p, and integer values of w at knots
e through N in units of 1/N on the height axis. Interpolate w
linearly between knots. It is zero below e/N and at e/N when e > 0.
The row with e = 0 may have a nonzero limiting value at height zero.
Actual horizontal rays remain ineligible.

The final lines of the table list integer values Q(i/N,j/N), for
i = 0,…,N/2 and j = i,…,N−i. Reflect by symmetry and interpolate
affinely on the triangles bounded by grid lines of constant c, d and
c+d. Thus C is the largest entry. On a triple of heights summing to
one, the grid induced by all pairs is the same triangular subdivision.
As U is linear between knots, the minima defining B and L are attained
at grid vertices.

To verify the upper bound Q, first hold c+d fixed within a small
triangle. The function D is concave in c on this segment. Indeed
cd is concave, and square root and arctangent are increasing and
concave on the nonnegative axis. On c+d = 1 the constant 1 in the
interior with lowered endpoint values is also concave. Consequently
(1) is convex on the segment. Activation is fixed inside each open
triangle. On its boundary we may count a row at its activation
threshold even when the true overlap is zero. It suffices to check
the ends of the segment where one height is at a knot. Symmetry
reduces this to c = i/N and d = (j+t)/N, 0 ≤ t ≤ 1.

On this edge we check all rows with e ≤ min(i,j). A row just becoming
eligible at t = 1 has zero width at that point. The upper
bound counting it at that knot is also checked as the left endpoint
of the next interval if there is one. At c+d = 1 with both heights
positive, D = 1 and a zero width contributes zero to (1). The checker uses
a linear lower bound on D on each subinterval. This leaves an upper
bound on (1) convex in t, so only the endpoints need checking against
the linear interpolant Q. Start from the whole edge, bisecting until
the tests pass.

For c = 0 use 1/2. For c > 0 the derivative with respect to d is

    D′ = √(c/(d(1−c−d))) / (2π(1−d)).

The second derivative has the sign of

    −(1−c) + (5−3c)d − 4d².

This quadratic starts negative and ends positive at d = 1−c in
each nondegenerate edge. Where D is concave, use the chord. Where
it is convex, use the tangent at the midpoint. If curvature changes
sign, the value at the left endpoint is a lower bound. Endpoint
singularities are handled by continuity.

### Integer rounding

Angles are scaled by S = 10¹⁶. The checker bounds π between PI/S
and (PI+1)/S using Machin's identity and the alternating series.
The identity follows by the tangent addition law, since
4 atan(1/5)−atan(1/239) lies between zero and π/2 and has tangent 1.

To enclose atan(x/S) for 0 ≤ x ≤ S, halve the angle twice using
the tangent formula u ↦ u/(1+√(1+u²)). The integer square root of
S²+x² plus one bounds the scaled square root from above. Each step
loses at most two scaled units and the exact map has slope at most
one. The reduced argument is at most 1/5. Sum twenty terms of the
alternating series there. Each successive odd power loses less
than two scaled units since the multiplier is at most 1/25 and
each rounding loses less than one. After signed division, each term
has error at most three units. The remainder is below one unit.
Including the two halvings, multiplying back by four gives error
less than 300. Subtracting 300 therefore gives a lower bound with
error less than 600.

For D, take the integer square root in the arctangent argument,
using the reciprocal when the argument exceeds one and subtracting
the angle from π/2. The allowance of 700 in the latter case covers
the arctangent bound and the initial argument error of less than one
unit. The derivative needs only square roots and directed divisions.
All remaining comparisons use integers with no size limit.

The three runs visit 5228, 5238 and 4282 intervals at maximum depths
9, 10 and 9 respectively. None of the discovery code is needed for
reproduction. This is a finite mathematical computation, pending
independent checking and formalisation.

### Finding further tables

Fix the activation thresholds. Treat the weights, weighted widths
at knots, the Q entries and L,B,C as variables of a linear program.
Set P = 1. Each maximum in (1) at a grid point has three linear
lower constraints on an auxiliary overlap variable. The inequalities
defining L,B,C at grid points are also linear. Maximise the left side
of (2) for the desired b and m. For intermediate points of a grid
edge, add violated inequalities by choosing the largest of the
three terms in each row at that point. The discovery calculation
used a finer sampling near c+d = 1, then rounded to integers and
increased Q slightly. The checks above replace all floating point
calculations and sampling in the proof.
