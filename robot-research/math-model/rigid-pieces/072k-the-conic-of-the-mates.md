# The conic traced by the perpendicular mates

Use a positive definite metric over a subfield K of ℝ. A mark
is a ray outside K in a plane over K. Use û for the mate of u
in its plane, the ray in that plane perpendicular to u. As in
[072i](072i-linked-wings.md) the marked rays and their planes
can be arbitrary. The labels displayed in each pattern are
distinct and all the displayed rays are outside K.

Here are two field bounds that need no KS assumption. The
degree concerns the projective coordinates of **all** the
displayed rays taken together.

* Let x,u,v be a basis and let z be perpendicular to x.
  Suppose u,v,z are marks and û is perpendicular to ẑ.
  Then x,u,v,z,û,ẑ have degree at most **three** over K.
* Let x,u,v and y,p,q be bases. Suppose u,v,p,q are marks
  and y is perpendicular to both û and v̂. Then x,u,v,y,p,q,û,v̂
  have degree at most **four** over K.

## 1. Two mates at the same basis

Along the path v,u,û,ẑ,z all successive vertices are marked
and perpendicular. Starting with u at a homogeneous parameter
[s:t], propagate rank-two linear representatives V,U,Û,Ẑ,Z
as in 072i §1. We need the cubic

    det(U,V,Z) = 0.

If it were an identity, evaluate at one of the nonreal roots
of U·U. Put L equal to the value of U there. As in 072i, Û
is proportional to L, and U,V are independent since their
planes are different. Indeed x would be a K-ray if the
planes agreed.

The vector L is perpendicular to both U and V, so by the
identity it is perpendicular to Z. It is also perpendicular
to Ẑ by the contact of the mates. Independent Z,Ẑ would
force L to be the fixed real plane normal up to scale, which
is impossible. Thus Z,Ẑ are proportional and Z has square
length zero. Two perpendicular null vectors here have to be
proportional. Hence Z is proportional to L.

But u,z also lie in different fixed planes since they have
common normal x outside K. At a nonreal parameter the two
rank-two linear representatives in these planes cannot be
proportional, as the intersection is a real line. This proves
that the cubic is nonzero. The missing axis x is determined
by u,v, giving the degree bound.

## 2. Two mates at the other basis

Let a,b be normals to the planes of u,v. Neither equal nor
perpendicular normals are possible, by [072f §1](072f-three-conics.md).
For the calculation take orthonormal coordinates over the reals
in which

    a = (0,0,1),     b = (h,0,k),     h²+k² = 1,      0 < k < 1.

Let U = (s,t,0). Up to irrelevant scaling,

    V = b × U = (−kt,ks,ht),
    Û = (−t,s,0),    V̂ = (k²s,t,−hks).

The common normal of Û and V̂ is

    Y = (hks²,hkst,t²+k²s²).

Its coordinates are linearly independent binary quadratics.
The unique quadratic relation up to multiples on the image
of Y is

    h X Z − k X² − Y₂²/k = 0,

in coordinates (X,Y₂,Z). This follows by substitution and
the single relation on the three monomials s²,st,t².

For a real symmetric matrix M of a conic, use the test

    det(2M − tr(M) I) = 0.                                        (1)

Every conic coming from a basis y,p,q with p,q in fixed
planes passes the test. In fact for the normals c,d its form
is (c·y)(d·y) − (c·d)(y·y), and 2M − tr(M) I = cdᵀ + dcᵀ
has rank at most two.

The conic traced by Y fails (1). Its matrix has trace
−k−1/k. The middle diagonal entry of 2M − tr(M) I is
k−1/k, and the block on the first and third coordinates is

    [ 1/k−k     h   ]
    [   h     1/k+k ].

This block has determinant 1/k²−1. Neither factor is zero.

Thus substituting the common normal into the relation from
c,d gives a **nonzero binary quartic**. For the actual
construction work in the original metric over K and take
any K-basis of the first plane for U. The same test of
nonidentity applies, since the parametrization merely changes
by an invertible linear substitution and constant factors.
The quartic puts u in degree at most four. The remaining
rays follow by common normals, including p,q from y and
their prescribed contacts.
