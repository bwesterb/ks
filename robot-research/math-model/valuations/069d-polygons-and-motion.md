# Can a motion survive the first extra right angles?

Suppose a finite **uncolourable** graph of orthogonal pairs and
triples has an induced path u,a,b,v that generates the graph.
As in [049f](../fields/049f-local-squared-cosines.md), generating
means that we can repeatedly add a vertex having two distinct
known neighbours. We consider real placements in dimension
three with distinct rays. Additional right angles may occur.

**A necessary condition for infinitely many placements up to
rotation** is that the equations in §1 have a common irreducible
factor whose Newton polygon

* has positive area,
* has every vertex in (2ℤ)², and
* has coefficients of the same sign at all its vertices.

In particular, no motion is possible when one nonzero equation
has degree at most one in either variable after removing monomial
factors. One can often use higher degrees just as easily. This
condition uses uncolourability, with no minimum-size assumption.

For example, the polynomial A²+B²−AB−1 has an even triangle but
opposite signs at two vertices. The polynomial A³+B²+1−4AB
has the right signs but an odd vertex. Neither can itself be
the irreducible equation of such a motion. The test on the
*common* factor matters if an equation is reducible.

## 1. Why there have to be equations

Use a,b as the first two axes. Neither endpoint u,v can be
the third axis, even if extra right angles are permitted.
Otherwise all four rays are in the closed perpendicular
neighbourhood of one axis. This is preserved by common
perpendiculars and is colourable.

By changing the scales of the axes the four starting rays and
metric can therefore be written

    a = (1,0,0),    b = (0,1,0),    u = (0,1,1),    v = (1,0,1),
    D = diag(A,B,1),               A,B > 0.

For example A = c(a,v)/(1−c(a,v)). The four rays are uniquely
placed up to isometry for each A,B. Each subsequent ray
perpendicular to s,t has the polynomial representative

    (D s) × (D t).

It is nonzero at every genuine placement, by distinctness.
Common polynomial factors of its coordinates may be cancelled.
Record the dot product in D on every required edge not already
used. Skip identities. Every recorded polynomial must vanish.

If all these products were identities, take generic real A < 0
and B > 0. No constructed vector or squared norm has to vanish,
since each is nonzero at the original placement. The minority
sign of the form would colour the graph, as in
[049d §1](../fields/049d-real-embeddings-and-one-generator.md).
Hence at least one equation is nonzero whenever a placement exists.

## 2. Why a moving factor needs an even polygon

With infinitely many placements, some irreducible factor p over
ℚ of the first equation vanishes at infinitely many distinct
positive pairs A,B. It divides every other equation, and divides
none of the squared norms. We use only the elementary fact
that two relatively prime bivariate rational polynomials have
finitely many common zeros. Elimination in both directions
gives nonzero univariate polynomials in each coordinate by
Bézout's identity over the corresponding rational function field.

Consequently all but finitely many real zeros of p give
nonzero norms for every constructed vector. No such zero can
satisfy A < 0 or B < 0. The sign of D would again give a
colouring. Points on the axes may first be discarded since
neither A nor B divides p. This is the sign argument underlying
[069c](069c-real-specializations.md), applied before increasing
the list of coordinates.

In particular p has constant strict sign throughout

    {A < 0} ∪ {B < 0}

apart from finitely many zeros. This region remains connected
after removing finitely many points. Its three open quadrants
are the key. For any vertex (i,j) of the convex hull of the
exponent pairs occurring in p, choose r,s such that ri+sj is
the unique maximum. Substitute

    A = ±tʳ,     B = ±tˢ,          t → +∞.

In the three sign choices outside the positive quadrant the
vertex monomial dominates. Its signs must agree in all three
choices. Comparing (−,+), (+,−), (−,−) forces i and j even.
It also shows that all vertex coefficients have the same sign.

The polygon cannot be a segment. If it were, the exponent
differences would be multiples of one primitive vector (d,e).
There is a nontrivial choice of sign changes preserving AᵈBᵉ.
It sends infinitely many positive zeros into the forbidden
region. A single monomial is impossible too.

The result does allow ovals, for instance the necessary
conditions hold for (A−2)²+(B−2)²−1. We do not know a proof
that such a factor is impossible in every minimum system.

## 3. Testing without factoring

Walk counterclockwise around the Newton polygon of each
nonzero equation. Keep the primitive oriented direction of
every edge of lattice length at least two. The lattice length
of (r,s) is gcd(|r|,|s|). Intersect these direction sets.

**If the intersection lies in a closed half-plane through zero,
there are only finitely many shapes.** Indeed the face of a
product in any supporting direction is the sum of the two faces.
To see this, take the terms of maximal weight in both factors.
Their product is nonzero and its two extreme terms along the
supporting line are products of extremes. Thus an edge of p
occurs with at least its full length in every multiple of p.
All edges of p have length at least two. Their vectors sum to
zero and span the plane, so no closed half-plane contains them.

This needs only a few surplus edges. Once the condition is
met, the remaining edges can be ignored provided the original
four vertices generate the full graph. The conclusion would
not follow merely from the four vertices generating the
subgraph used to obtain the polynomials.

## 4. Check on the saved graphs

[no_motion.cpp](no_motion.cpp) tests the paths in graph6 label order.
It constructs the next layer of rays from the first two available
neighbours in the previous layers. It removes common integer
and monomial factors in each vector. It skips a path on reaching
a size or coefficient limit. The limit gives no conclusion on
that path. The output below counts the first successful test,
with code 0 for no path and 6 for paths without a conclusion.

| Code | First available conclusion | Order 28 | Real controls | 29–30 interval survivors |
|---:|---|---:|---:|---:|
| 0 | No generating path | 1,472 | 1 | 0 |
| 1 | Impossible by a zero vector or a polynomial with just one coefficient sign | 103,712 | 0 | 37 |
| 2 | Finite by degree at most one | 16,366 | 38 | 0 |
| 3 | Finite by a single polygon | 28,885 | 11 | 12 |
| 4 | Finite by intersecting the edge directions | 3,544 | 0 | 0 |
| 5 | All identities, impossible by §1 | 0 | 0 | 0 |
| 6 | Second pass needed | 12 | 0 | 0 |

For the twelve code 6 graphs,
[path_polynomials.py](path_polynomials.py) uses the first path
and cancels full polynomial common factors from each constructed
vector. The first two nonidentity equations have gcd 1 on three
graphs, A on one, B on four and AB on four. They thus have only
finitely many common zeros with A,B positive. This finishes
**all 152,519 order-28 graphs with a generating path**. The
updated checker verifies uncolourability separately by branching
on an unhit basis with fewest remaining choices. It does not
certify the existence of a placement. In particular these order-28 candidates have already
been excluded by other methods.

Run from this directory, with SymPy for the second pass.

    g++ -std=c++20 -O3 no_motion.cpp -o /tmp/no-motion
    gzip -cd ../../data/order28/candidates.g6.gz | /tmp/no-motion >/tmp/rest28
    python3 -B path_polynomials.py </tmp/rest28
    /tmp/no-motion <../../experiments/interval-test/real.g6
    /tmp/no-motion <../../experiments/interval-test/angle-passes.g6

See [the interval experiments](../../experiments/interval-test/README.md)
for those controls. For the real controls the single graph without
such a path is Peres 33. A separate argument in
[049j §3](../fields/049j-two-forced-halves.md) gives two shapes
there. On these controls 049j is stronger than the polygon test.
