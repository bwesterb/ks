# Unequal intervals for three stars

This strengthens [064zt1](064zt1-two-slope-intervals.md).
It gives an **exact test of the strict sector criterion**
in the positive product case of
[064zd](064zd-three-stars-by-inner-products.md). One may
choose the two interval widths independently, subject only
to the projection and width requirements in those two planes.
The test for the third plane then needs just a list of
projected prescriptions and pair products.

## 1. Coordinates

Take three distinct pairwise nonorthogonal real rays
spanning dimension three. Orient the three centres with
all products positive. We can assume one projected product
is negative. Indeed the common normals fail the first test
of 064zd if all three projected products are positive or if
any vanishes. At most one projected product is negative
by comparison on unit representatives.

Call the centre with negative projected product D and
the others A,G. Use orthonormal coordinates in which

    A = (1,0,0),       D = (1,0,n),       G = (t,h,1),
    n,t,h > 0,          V = 1+n²,          q = (1−n t)/h > 0.

To do this put the third direction along the projection
of D at A. Then the third component of G is positive
because the projected product at A is positive. Take
the second direction to give h > 0. The sign at D
gives n t < 1. These are the coordinates of 064zt1
with b = 1, absorbing b into t and n.

Use slopes l equal to last coordinate divided by second
coordinate in each plane. Thus the vectors are

    A_l = (0,1,l),       D_l = (−n l,1,l),       G_l = (−(h+l)/t,1,l).

Projection from G⊥ to A⊥ keeps l, and projection to
D⊥ sends l to

    ψ(l) = ((t+n)l+n h)/(t V).

## 2. Test

Take the prescribed rays X as in
[064s](064s-widening-all-sectors.md) and write P_i for
orthogonal projection to the plane at centre i.

Require that all P_A X, P_D X and P_G X have defined
slopes. Make three lists of these slopes. In the first
two lists also include 0 and −1/q. For each slope l of
the third list include l in the first list and ψ(l)
in the second. Require the following.

1. For the third list, the scaled vectors G_l must have
   positive mutual products. Here we may omit all G_l
   that already belong to A⊥ or D⊥.
2. There must be intervals containing the first two
   lists, respectively,

       [−L₁,U₁],      [−L₂,U₂],

   where

       L₁/V ≤ L₂ ≤ L₁,        U₁/V ≤ U₂ ≤ U₁,       L₂ ≥ 1/q,
       L₁ U₁ < 1,             V L₂ U₂ < 1.                       (1)

These requirements are **necessary and sufficient** for
the strictly acute intervals with all the inclusions of
064s. They imply colourability when the independent
prescriptions meet the bases away from the three stars.

There is no optimisation needed. Given the two lists
with respective minima −a,−b and maxima c,d, use

    L₁ = max(a,b),       L₂ = max(a/V,b),
    U₁ = max(c,d),       U₂ = max(c/V,d).

These choices are componentwise minimal, so (1) is
equivalent to

    ac < 1,        V bd < 1,        ad < 1,        bc < 1.

## 3. Proof

Necessity follows from the intervals at A,D. They
contain the common normal A₀ = D₀, so their second
coordinates are nonzero. The same holds at G by
projection to A. The common normal D_{−1/q} = G_{−1/q}
and its image at A give the required negative entries.
Projection from A to D divides the slope by V, and
projection from D to A keeps the slope. The endpoint
comparisons and strict widths give (1). In G⊥ the
whole interval has nonzero second coordinate, so after
rescaling to one all products are positive.

For sufficiency use the proof of 064zt1. Generate the
interval at G from the two other intervals by projection
and from the third list. All common normals are included.
In particular the A,G normal has slope −h > −1/q.

Here is why its endpoint calculations still work.
In the notation of 064zt1 the maps to G are f₀ from
A and f_n from D. Both have positive denominators and
are increasing since U₂ ≤ U₁ < q. The lower endpoints
map to slopes no lower than themselves, as both are
at most −1/q. The upper endpoints map no higher than
themselves. Thus both images land in the A interval
on projection back to A, using L₁ ≥ L₂ and U₁ ≥ U₂.

For the other projection, the same identities give

    V ψ(f₀(−L₁)) ≥ −L₁,      V ψ(f₀(U₁)) ≤ U₁,
      ψ(f_n(−L₂)) ≥ −L₂,       ψ(f_n(U₂)) ≤ U₂.

For the last inequality use V U₂ < q. Thus the images
land in the D interval on projection there. The added
list entries give these inclusions for the projected
prescriptions too.

Finally, any generator of the third interval has
positive product with every generator from the first
two intervals, by projecting back to the source plane
as in 064zt1. This includes any G_l in A⊥ or D⊥ since
its slope in that plane is already included. The first
check of §2 gives all remaining products. This proves
strict acuteness at G and finishes the test.

## 4. Coplanar extension

The same test applies for h = 0 if n,t > 0 and n t < 1.
Set 1/q = 0 throughout. The three common normals all have
slope zero. The maps f₀,f_n become linear contractions
towards zero, and

    V ψ(f₀(l)) = t(t+n) l/(1+t²),
    ψ(f_n(l)) = (t+n)² l/[(1+t²)V].

These follow by substitution into the formulas in 064zt1
at h = 0. Both multipliers are positive and less than one,
so they give the same endpoint comparisons.
The rest of the proof is unchanged.

In both versions, for a prescription already in A⊥ or
D⊥ one can omit its projection to G from the lists.
Indeed it already comes from the relevant interval and
its return comparisons follow by the same endpoint bounds.
