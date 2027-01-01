# Adding a free direction to a universal extension problem

Use the real three-dimensional setting of
[064zh](../island-skeleton/064zh-exact-extension-by-projection.md).
There are fixed pairwise nonorthogonal centres to be assigned
zero and an independent set of prescriptions to be assigned
one, disjoint from the centres. Call this assignment **universal**
if every finite list of bases through those centres can be
filled with these assignments. All perpendicular pairs count.

Take any subfield K of ℝ over which the centres and prescriptions
have homogeneous coordinates in a fixed orthonormal frame.
Call a ray free over K if its two coordinate ratios in an affine
chart are algebraically independent over K.

**Hand theorem.** Given a universal assignment, a free ray can
be added **either as a centre at zero or as a prescription at
one**, preserving universality.

In particular, if some bases through a collection of centres
forbid setting them all to zero, some subset of at least three
centres already permits such an obstruction, with **every
centre in the subset algebraically constrained over all the
others**. This means at most one free coordinate ratio per
centre once the others are fixed. The obstructing bases for
the subset can be different.

## 1. A fixed sequence of projections

Use the projections of [059f](059f-angles-of-a-failed-filling.md).
For every nonempty product U of projections at old centres,

    zᵀ U z    is nonzero and is not divisible by
    d = zᵀ z                                                       (1)

in the polynomial ring K[z₁,z₂,z₃]. Indeed U has rank two
since every transition is invertible on the preceding plane.
Its kernel is the first centre in order of application and
its image is the final plane. Divisibility would make its
symmetric part a scalar matrix. The scalar must be zero by
evaluation at the kernel. But a skew matrix has image equal
to the perpendicular of its kernel, so the first and last
centres must coincide. It acts on their plane by a nonzero
multiple of a quarter-turn. This gives both walks of 059f
with the same product, obstructing the old assignment.

The quadratic d is irreducible since it has rank three.
Thus products of the nonzero residues in (1), and of nonzero
linear forms, remain nonzero modulo d.

## 2. Prescriptions

When adding a free prescription z, a new obstruction must
use it as an endpoint of a projection chain by 064zh.
If both endpoints are z this is ruled out by (1).
If the other endpoint is old, the equation is a nonzero
linear form in z since projection of the old endpoint
through the old planes cannot vanish.

When adding a free centre z, write P = I − zzᵀ/d. Consider
a chain between old prescriptions with j ≥ 1 uses of P,
removing consecutive repetitions. Between uses of P are
j−1 nonempty products U of old projections. Absorb the
initial and final old projections into the endpoints,
giving nonzero vectors x,y over K. Multiply the chain
product by dʲ. Modulo d the resulting polynomial is

    (−1)ʲ (y·z)(z·x) ∏_U (zᵀ U z),                               (2)

which is nonzero. Thus this chain too cannot give zero at
the free ray. All polynomials used here are homogeneous so
that freedom in an affine chart suffices.

## 3. Checking the stars without prescriptions

It remains to show that adding the centre z cannot prevent
a filling even before imposing the prescriptions. Otherwise
take a contradiction as in [059f §1](059f-angles-of-a-failed-filling.md).
Some pair at z must occur on its walks, since the old stars
can be filled. We can start the contradiction there. All
choices on the two walks imply one another, and so do their
partners by contraposition. The original starting choice and
its partner occur on the same walks, so these two classes
coincide.

Write M,N for the two operators based at z, with symmetric
parts S,T. For M write

    M = P U₁ P U₂ P ⋯ Uⱼ P,

where the U's are nonempty old products. On taking the trace
combine the two outer P's cyclically by P² = P. We get

    dʲ tr M ≡ c_M = (−1)ʲ ∏_U (zᵀ U z)       modulo d.

This residue is nonzero and is the same for the transpose.
Define k,c_N likewise. For a trace of a concatenation the
counts j,k add and the residues multiply. Indeed adjacent
P's combine at each join, and the same calculation with
−zzᵀ gives the product. By expansion this works for the
symmetric parts. In particular

    d^{2j} 2 det S = d^{2j} ((tr S)² − tr(S²)) ≡ 0,
    d^{2k} 2 det T ≡ 0,
    d^{j+k} tr(ST) ≡ c_M c_N ≠ 0              modulo d.

As in 059f the determinants are on the starting plane.
The trace equation in that note, cleared by d^{2(j+k)}, is
therefore a **nonzero homogeneous polynomial** over K. It
cannot hold at the free centre. This proves the theorem.
For the subset assertion, delete centres as long as some
finite obstruction remains possible. At least three are
needed by the coplanar case of 064zh.

## 4. A consequence for selections with one miss

Let k be the smallest number of independent centres for
which some finite list through them and one missed basis F
can be uncolourable. This minimum exists, for example by
the one-miss examples in
[064 §4](../island-skeleton/064-one-failure-generators.md).
Then **no centre of a k-centre example is free over the
coordinates of F and all the other centres**, even when it
blocks no axis and participates in no specified right angle.

Suppose a centre z were free. Consider each assignment of
bits to the other centres together with a choice of one
axis of F for which the ones are independent. Treat the
zero centres as stars and the ones, including the axis, as
prescriptions. This cannot be universal. Otherwise adding z
at zero would still be universal and we could fill the
original list. All listed bases apart from F and the stars
at zero centres are already met by their selected centres.

For each of the finitely many assignments take a finite
list witnessing its failure of universality. Their union
together with F is uncolourable and uses only k−1 centres,
a contradiction. This argument concerns the number of
centres. It does not bound the number of bases or rays in
the combined obstruction.
