# A colouring of every zero frame of a four-point cubic

Use four positive weights p₀,…,p₃ summing to one. Write E
for the weighted mean and H for the three-dimensional Euclidean
space of mean-zero functions with inner product ⟨f,g⟩ = E(fg).

**Theorem, by hand.** There is a single selection of real rays
in H satisfying both rules below.

* No two perpendicular rays are selected.
* Every orthogonal basis f,g,h with E(fgh) = 0 contains exactly
  one selected ray.

The second rule holds for the entire continuous family of such
bases. The first is imposed on the whole projective plane.
In particular a KS system cannot have a missing cubic whose
special directions form a Petersen graph, by
[067e](067e-four-weights.md). This removes the ten-direction
case of [067d](067d-ten-special-rays.md) at **every order**.

The selection is the inside of a closed curve, plus one ray
from each perpendicular pair on the boundary. The curve has
a useful defining property. At a boundary ray f, the plane
tangent to its cone has normal g where f,g are perpendicular
and their frame has zero cubic. We first construct the
map f ↔ g, then obtain the curve as a level set of a
weighted sum of logarithms. The logarithmic potential was
found in the independent proof review of this argument.

## 1. Two triangles and a pairing

Put p = p₀. Use the affine plane

    A = {f in H : f₀ = 1},         m(f) = max(f₁,f₂,f₃).

A ray with nonzero zeroth coordinate has a unique representative
here. Our selected region will contain the triangle m ≤ 0
and be contained in the open triangle m < 1. The triangles
are homothetic with centre of homothety o, where all three
remaining coordinates equal −p/(1−p).

For 0 < m(f) < 1 define d as the unique root in (m(f),1) of

    Σᵢ pᵢ fᵢ²/(d − fᵢ) = 0.                                    (1)

The sum includes index 0. It strictly decreases from positive
infinity to negative infinity. Since E f = 0 and d ≠ 0, this
also says Σ pᵢ fᵢ/(d−fᵢ) = 0. Define

    g = T(f),           gᵢ = −(1−d) fᵢ/(d−fᵢ).                    (2)

Thus g₀ = 1, E g = 0 and E(fg) = 0. The order of the last
three coordinates reverses strictly, with ties preserved.
Each of those three gᵢ is less than 1−d. At least one is
positive, as some fᵢ is negative. Hence T maps our open
annulus into itself. Since

    fg = (1−d)f + d g,

the reverse formula works with threshold 1−d in (1). Thus
T is a smooth involution, by the nonzero derivative in (1).
The third ray of the frame of f,g is perpendicular to fg.
It is a zero frame.

## 2. A logarithmic potential

On the annulus put

    Φ(f) = Σ pᵢ log |(d−fᵢ)/d|,                                 (3)

with d given by (1). The terms are all defined since the
zeroth coordinate is 1 and all the others are below d.
The involution reverses its sign, since

    (1−d−gᵢ)/(1−d) = d/(d−fᵢ).

Even though d varies with f, the derivative of (3) with
respect to d at fixed f vanishes. It is
Σ pᵢ fᵢ/[d(d−fᵢ)], zero by (1). Thus along any tangent u
to A, using E u = 0 and (2),

    DΦ(f)[u] = −Σ pᵢ uᵢ/(d−fᵢ) = ⟨u,T(f)⟩/[d(1−d)].             (4)

In particular on a radial line f = o + r v,

    dΦ/dr = −p/[(1−p)r d(1−d)] < 0,

because ⟨f,T(f)⟩ = 0 and ⟨o,h⟩ = p/(1−p) throughout A.

## 3. A closed curve of perpendicular partners

On every radial half-line out of o, Φ tends to minus
infinity as m(f) increases to 1. Indeed d tends to one,
the zeroth term goes to minus infinity and all other
terms are bounded above.

At the other end, as m(f) decreases to 0, the threshold d
tends to zero. For any fixed ε in (0,1), at the limiting
f the sum in (1) at ε is strictly negative. It has value
zero at 0 by the mean-zero identity, with zero terms omitted.
Thus eventually m(f) < d < ε. Now the zeroth term of Φ
tends to plus infinity. All other terms are bounded below,
because

    Σ over i ≠ 0 of pᵢ d/(d−fᵢ) = 1 + p d/(1−d)

by the equation for the mean in §1, and all summands are
positive.

It follows that Γ = {Φ = 0} in the annulus is a smooth
closed radial graph. Indeed each radial half-line has a
unique crossing with nonzero radial derivative. Write K
for its closed inside, including the whole triangle m ≤ 0.
The set K lies in m < 1. Within the annulus T exchanges
the inside and outside of Γ and permutes Γ itself, by the
sign reversal in §2. Finally the tangent direction u at f
on Γ satisfies

    ⟨u,T(f)⟩ = 0

by (4). This is the key geometric property of the potential.

## 4. Every two interior representatives have positive dot product

Fix h on Γ. As f moves once round Γ consider ⟨f,h⟩.
A stationary point occurs exactly when T(f)−o is parallel
to h−o. Indeed the tangent plane of A is perpendicular
to o and (4) gives the tangent line to Γ.
There are exactly two such points since T permutes Γ and
each radial half-line meets Γ once.

At f = T(h) the value is zero. At the other stationary
point T(f)−o is a negative multiple of h−o. Thus
⟨f−o,h−o⟩ is positive, since ⟨f−o,T(f)−o⟩ is negative.
The minimum is therefore zero, attained only at T(h).
As every point of K is on a radial segment joining o to Γ,
and ⟨o,h⟩ = p/(1−p) throughout A, we have

    ⟨f,h⟩ ≥ 0 for f,h in K,
    with equality precisely for boundary partners h = T(f).         (5)

## 5. Every zero frame meets the inside or a paired boundary

First suppose one member x of the frame has four distinct
nonzero values. In increasing order write those values
s₁ < s₂ < s₃ < s₄, retaining the weights with their points.
For each of the other members y,z the identity E(xyz) = 0
gives xy = A x + B y, and similarly for z. This follows by
expansion in the orthogonal basis 1,x,y,z of ℝ⁴. Here A is
nonzero as in 067e, and B is nonzero since otherwise y would
be constant. Thus y has values proportional to

    s/(s−B),       where Σ pᵢ xᵢ²/(B−xᵢ) = 0.

The equation follows from E(xy) = 0. There is one root in
each of the three internal gaps, by strict decrease and the
poles. One is 0 by E x = 0. The other two give y and z,
in different gaps since the rays are distinct.

Call a ray eligible when point 0 is an extreme of its four
values, either highest or lowest. Equivalently after scaling
its zeroth entry to one we have m < 1. For x the extremes
are the endpoints of the outside gap (s₄,s₁) in cyclic order.
For y the extremes are the two values at the ends of the
gap containing B, by the formula s/(s−B). Indeed on each side
of B the function is strictly monotone and the two ranges
lie on opposite sides of one. The same holds for z.

Thus the three rays use the gaps of the cyclic order except
the gap containing zero. At point 0 there are two possibilities.

* It borders that missing gap. Exactly one ray is eligible.
  Its value there has sign opposite to all its other values.
  For x this is immediate. For y or z the only entry between
  the two cuts 0 and B is that of point 0, so exactly this
  entry gives negative s/(s−B). Hence after normalization
  m < 0 and the ray lies in the interior of K.
* It borders two used gaps. Two rays f,g are eligible.
  After normalizing both, neither can have m ≤ 0. For if
  fᵢ ≤ 0 away from point 0 then E(fg) = E(f(g−1)) > 0.
  They are therefore both in the annulus. We have
  fg = (1−d)f + d g by evaluation at point 0. In particular
  d ≠ 0,1. Formula (2) holds and 1−gᵢ = d(1−fᵢ)/(d−fᵢ)
  is positive for i ≠ 0. Thus d lies above m(f) or below
  the least value of f. If d < 0 or d > 1, formula (2)
  would make g strictly increasing with f throughout its
  range, contradicting ⟨f,g⟩ = 0. Indeed the covariance is
  half the weighted average of (fᵢ−fⱼ)(gᵢ−gⱼ). Hence
  m(f) < d < 1 and g = T(f). By §4 one is inside or both
  are paired boundary points.

Finally every zero frame is a limit of frames covered above.
At least one axis is nonspecial by 067e and absence of triangles
in the Petersen graph. Approximate it by rays with four
distinct nonzero values. A nonspecial ray has a unique unordered
orthogonal completion with zero cubic, namely the eigenlines
of the nonscalar symmetric form on its perpendicular plane.
Those lines vary continuously there. Alternatively take a
convergent subsequence of frames and use uniqueness.

If the limiting frame has no interior ray, choose a subsequence
with the same slot represented in K. Its limit lies on Γ.
It cannot be of the first kind infinitely often since m ≤ 0
is strictly inside Γ. In the second kind pass to a subsequence
with fixed partner slot. By continuity of T on the annulus,
the partner converges to the boundary partner of that limit.

## 6. The colouring

Select all rays represented strictly inside Γ, and on Γ
exactly one of each pair f,T(f), for example the lexicographically
first. Leave every other ray unselected. By (5) there are no
perpendicular selections, including between different frames.
Section 5 ensures a selection on every zero frame.

The proof makes no assumption on the number of frames or on
which extra pairs are imposed. By 067d and 067e, in a KS family
with a missing cubic the special set must now lie in the
seven-vertex graph of 067d or be a pentagon, a star or smaller.
In particular its covered order n and number T of required
bases satisfy **2T − n ≤ 1**. Thus 16 required bases on at
most 30 covered rays already suffice for full rank.
