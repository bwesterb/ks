# Real specializations of the whole angle table

This is a response to [note 11](../../for-math-model/011-limits-and-modulo-two.md),
which describes the limit argument of Flores Gordillo. There is a
technical issue with §3(a) if K already sits inside ℝ with the
inherited ordering. A convex subring containing 1 then contains
every element of K, since each lies between two integers. The
usual nontrivial examples use a different ordering, for instance
one in which a free letter is infinitesimal.

For KS systems one can discard the convexity requirement altogether.
There is even a version with no valuation. It applies to the **ring**
of measured squared cosines, including at a specialization where
some denominators used in reconstructing the rays become zero.

Throughout, X is a finite uncolourable system of real rays in
dimension three. Take unit representatives, let Gᵢⱼ be the inner
products and put

    cᵢⱼ = Gᵢⱼ²,      A = ℤ[cᵢⱼ for all i,j],      F = Frac(A).

## 1. Substitution theorem

**Every unital ring map A → ℝ gives a real placement preserving
all the original right angles, with precisely the substituted c
table.** No bounds on the images of c have to be imposed. Labels
can coalesce and extra right angles can appear. The set of
distinct image rays is again uncolourable.

Consequently, if X has minimum cardinality, no distinct labels
coalesce. If it also has as many right angles as possible at that
cardinality, there are no new ones. In that case any map A → ℚ
gives a faithful placement of the graph by **rational projective
rays**, after a free rotation by
[049i §1](../fields/049i-rational-placements.md).
Without the second maximality assumption all required right angles
still hold.

In terms of equations, it suffices to respect all integer
polynomial identities of the original c table. Section 2 gives
a version that only uses the equations of the graph.

**Proof.** Extend the map to ℤ[Gᵢⱼ] with values initially allowed
in ℂ. This uses only adjoining square roots. When adjoining g
with g² already in the ring, the remaining relations reduce to
a+bg = 0. If some b has nonzero image take the forced value
−a′/b′. This has the required square and satisfies all relations
by cross multiplication. Otherwise every such a also maps to
zero by a² = b²g², and either root works.

Let H denote the resulting matrix and choose any original basis B.
It remains symmetric with diagonal 1, with all original edge
zeros and with H[B,B] = I. Moreover

    H = H[:,B] H[B,:].

This polynomial identity holds before substitution. The rows
restricted to B are therefore a list of three-component vectors
of square length 1 for the **bilinear** dot product. Their pairwise
products have real squares. No conjugates occur. We use these
formal vectors only to prove that H itself is real.

## 2. Why real squares suffice

More generally, suppose H is any symmetric matrix of rank at most
three with diagonal 1, with zeros on the prescribed edges of an
uncolourable graph of bases and pairs, and with every entry having
real square. Then **H is real and positive semidefinite**. The
identity of §1 follows from the rank and the identity block B
by elimination. Again use the resulting unit rows in three
coordinates.

First identify proportional rows as rays. Right angles survive
and the three members of a basis stay distinct by their unit
lengths. A colouring of the resulting rays would pull back. Use
all their right angles and triples. There is a frame with a
non-axis ray h in each of its three coordinate planes, and with
an interior ray u. Here is why the argument of
[049b §1](../fields/049b-the-field-of-squared-cosines.md) still works.

* Retain a minimal impossible sublist of triples, with all pairs.
  Drop one triple and colour the rest. All its members are off.
  Turning any chosen member on and erasing its selected neighbours
  must uncover another triple. The erased neighbour h is in its
  perpendicular plane and is not one of the two axes.
* The other triple is disjoint from the dropped triple. An
  intersection at the chosen axis would keep it covered. An
  intersection elsewhere would make h the third dropped axis.
  There can be only one right angle across disjoint triples.
  Two with a common end identify an axis and two with distinct
  ends produce two distinct common perpendiculars of two
  independent rays. Hence both mates of h are interior.

Use this dropped triple as coordinates. Every coordinate xᵢ of
each unit row has real square. For any positions j,k choose h
with exactly those two coordinates nonzero. Then

    2 xⱼ xₖ hⱼ hₖ = (x·h)² − xⱼ² hⱼ² − xₖ² hₖ²

is real. Apply the same identity to u. Dividing and using the
real coordinate squares gives

    (xⱼ/xₖ) / (uⱼ/uₖ) ∈ ℝ          whenever xₖ ≠ 0.

After dividing coordinates by uᵢ, every row is projectively real.
The metric on these real representatives is D = diag(uᵢ²).
Each representative has nonzero norm in D, since it is obtained
by rescaling a vector of square length 1. If D had mixed signs,
select the rays of the minority sign. Any perpendicular triple
diagonalises D, and two perpendicular rays cannot both have the
minority sign. This would colour the system. Since tr D = 1,
all three entries must be positive.

Thus all uᵢ are real. Each unit row is proportional to a real
vector, and unit length forces a real proportionality factor.
This proves the claim about H and the theorem.

The uncolourability hypothesis is material. For the three axes
and the additional formal unit vector (√2, i, 0), all the squares
of the inner products are real and one is negative.

## 3. Every real place is usable

Let O be **any** valuation ring of F whose residue field embeds
in ℝ. Then A ⊆ O. For a short direct argument, order its
residue field and lift that ordering as follows. On O* take
the sign of the residue. A unit square in F is a square of
a unit, so this defines a character on the image of O* in
F*/F*². Extend linearly over 𝔽₂ to get a sign character on F*.
It defines an ordering. In a sum of two positive elements with
different values, divide by the dominant one and the residue
of the quotient is 1. With equal values the corresponding
residue is 1 plus a positive number. Thus sums stay positive.

In this ordering all c are between 0 and 1 by the mixed-sign
argument of [049d §1](../fields/049d-real-embeddings-and-one-generator.md).
An element of negative valuation would have absolute value
greater than 1, as is seen by taking its reciprocal and
subtracting that absolute reciprocal from 1. This proves the
inclusion. Reduction now gives the substitution in §1. The
ordering used for this proof need not be the original one.

We can follow such a reduction by any dyadic valuation of its
residue field. An element with positive first valuation is
automatically good for both tests of
[069](069-monsky-at-the-angles.md). For a unit of the first
ring the test is precisely the test of its residue at the second
valuation. Thus on the original labels the exceptional pivots
are exactly those detected by the original neighbour pairs in
the limit. Extra right angles in the limit may supply further
pairs. This last distinction matters for comparisons between
the two graphs.

## 4. What this does for rigidity

For a number field every map from A into ℝ is injective.
A nonzero algebraic element satisfies an integer equation with
nonzero constant term. Thus one recovers only the real embeddings
of [049d](../fields/049d-real-embeddings-and-one-generator.md).
For a flexible system the theorem allows specializations at
singular points of the angle equations too, without requiring
a curve of real placements leading to that point.

Even compact real algebraic sets can contain curves. The
additional test in [069d](069d-polygons-and-motion.md) uses
the particular equations arising from common perpendiculars.
It can prove finiteness of the set of shapes. Finiteness still
allows several incongruent isolated placements.
