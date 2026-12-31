# Orienting every ray and the parity of a field degree

A ray in a moving system is a line, so in principle a unit
representative could come back with its sign reversed. **Three
neighbours prevent this.** There is also a field version for
systems of minimum cardinality. Both results are by hand.

## 1. A continuous sign choice

Fix three distinct neighbours y,z,w of x. For arbitrary nonzero
representatives put

    H(x) = det(x,y,z) det(x,z,w) det(x,w,y) / (|y|² |z|² |w|²).

This does not depend on the scales of the three neighbours.
It is homogeneous of degree three in x. Each determinant is
nonzero because the two neighbours are distinct lines in x⊥.
Exactly one unit representative of x therefore has H(x) > 0.
The choice varies continuously with the four labelled rays.
No orientation of the other three is needed.

Hence along **every closed path of distinct labelled rays**
preserving the indicated perpendicularities, the continuous
lift of x to unit vectors returns to itself. For a ray-critical
KS system every ray has at least three neighbours. This follows
by restoring a ray outside all bases at zero, or a degree-two
ray in a basis according to its two mates.

Here and below |x|² can use any positive definite metric, with
det taken in the original coordinates.

## 2. A field obstruction at minimum cardinality

Let X have the fewest possible distinct rays in an uncolourable
real system in dimension three. Fix a subfield K of ℝ containing
the entries of the metric. Write E for the extension of K generated
by all within-ray coordinate ratios of X. Let a,b be independent
vectors over K and suppose some ray has representative

    x = a + t b,             t transcendental over K.

Then t belongs to E and **if [E:K(t)] is finite it is even**.
One can first put any additional independent parameters into K.
In particular, for any transcendence basis over K containing
this slope, the remaining finite extension has even degree.

The proof also works if x is represented by a homogeneous vector
of any **odd** degree d in [1:t] over K without a real projective
zero, assuming t belongs to E. In the first case d = 1.

Consider the whole space of real assignments of projective rays
respecting the original right angles. This is compact, and every
assignment has distinct rays. Indeed, a collision would give
a smaller uncolourable image, as in
[069c](../valuations/069c-real-specializations.md). Thus by §1
there are constants 0 < m ≤ M with

    m |x|³ ≤ |H(x)| ≤ M |x|³                                      (1)

for every assignment, using the fixed three neighbours. In
particular these bounds hold after any real substitution that
gives such an assignment.

Suppose [E:K(t)] is odd. Take the minimal polynomial of H(x)
over K(t), clearing denominators and removing the gcd of the
coefficients, and write it as P(T,Z) in K[T,Z]. Its Z-degree
is odd. For generic real s, **every real root of P(s,Z) is
realised by a placement with parameter s**. Here generic may
be read as transcendental over a certain countable subfield.
Indeed a real root gives an embedding of the simple extension,
and its remaining extension to E has odd degree, so it admits
a real embedding as well.

For precision if K is uncountable, use a primitive element for
E over K(t,H(x)). Keep the coefficients of P, the constants
needed to express the primitive element's minimal polynomial
over K(t,H(x)), and the constants in the expressions for the
metric, x and the other representatives. They generate a
countable subfield K₀. Both minimal polynomials remain
irreducible over the corresponding smaller fields since
they were irreducible over the larger ones. The embedding
argument now takes t to any s transcendental over K₀. The
second polynomial of odd degree has a real root, so all
required coordinates and identities are carried along.

For generic s the roots are simple. By (1) the parity of the
number of **positive real roots** is locally constant across
the entire real s-axis. To see this even at an exceptional
point s₀, choose 0 < ε < A so that for generic s near s₀
all positive roots lie in (ε,A). Such bounds exist by (1)
and the nonvanishing of x(s₀). Take ε,A avoiding the zeros
of P(s₀,Z), possible since P has no common coefficient factor.
The parity equals the sign-change count modulo two between
P(s,ε) and P(s,A), which is constant near s₀. These local
parities agree on overlaps by density and therefore give
a single parity on ℝ.

Now use the chart r = 1/s and the representative rᵈ x(1/r).
The root coordinate changes to r³ᵈ Z. For the polynomial
P(1/r,Z/r³ᵈ) clear powers of r so that at r = 0 the resulting
polynomial in Z is nonzero. The same argument applies near
zero, since the new representative does not vanish there.
But the new positive roots correspond to the old positive
roots for r > 0 and to the old **negative** roots for r < 0.
The two counts have opposite parities since the total degree
is odd, nonreal roots come in pairs and zero is excluded.
This is the contradiction.

## 3. Closing from one more ray

Here is a direct graph consequence. Suppose some rays R are
defined over K and **one more ray u together with R generates
X** by common perpendiculars. Then

* if u has a neighbour in R, all coordinates are algebraic
  over K,
* even without such a neighbour, at most **one** further
  algebraically independent number is possible.

Indeed in the first case u lies in a fixed K-plane. If its
slope t there were transcendental then E = K(t) by taking
common perpendiculars, contrary to §2. In the second case
adjoin one coordinate ratio to K so u lies in a plane over
the enlarged field, and repeat.

There is a shorter proof of the first case that applies also
to a continuous motion. If u varies in a fixed plane and
all of R is stationary, write u as a homogeneous linear
vector in two real parameters. Recover all further rays by
cross products, cancelling polynomial common factors from each
triple of coordinates. Each resulting homogeneous vector is
nonzero on the whole real projective line, since a common
real projective zero gives a common linear factor. The formulas
are valid for infinitely many positions, so all orthogonality
equations are identities. Thus the whole projective line gives
a closed loop of placements and there are no collisions by
minimality. But the unit representative of the initial u
reverses on this loop, contradicting §1. It is enough here to
have infinitely many distinct placements of u with R fixed.

This proves a restriction even when the fixed plane normal
does not occur in X. It also avoids having to find a particular
parameter value producing a collision.
