# Two local field tests using one parameter

Fix a real subfield K. A **mark** is a ray outside K in a
specified plane defined over K. The normal need not occur
in the configuration. Use any positive definite metric over K.
All displayed ray labels lie outside K and are distinct, apart from
repeated uses of the same symbol.

Two short patterns force small degrees over K without any
KS assumption. Letters declared marks must be outside K.
The conclusions concern the projective coordinates of **all**
displayed rays together.

* **One basis, degree at most three.** Let x,u,v be a basis
  and z another neighbour of x. Let u,p,q,z be a path of
  perpendicularities with p and q in a common K-plane.
  Suppose u,v,z,p,q are marks. The degree is at most three.
* **Two bases, degree at most four.** Let x,u,v and y,p,q
  be disjoint bases with x perpendicular to y. Mark the
  four rays u,v,p,q. Write û for the perpendicular mate
  of u in its K-plane and similarly p̂ for p. Suppose either
  û is perpendicular to p, or û is perpendicular to p̂.
  Then the degree is at most four. These mates are marks
  automatically.

## 1. Linear parametrizations

Along an edge of marks the passage from one to the other is
a projective isomorphism of their two planes over K, by
[049h §1](../fields/049h-linear-relations.md). A singular
pairing would force one mark to be a K-ray. Hence for either
pattern start with a general U linear in homogeneous parameters
[s:t] and use the edges between marks along a tree. This
gives independent linear parametrizations of the individual
planes over K. Each has rank two. It is enough to show that
the required perpendicularities include a nonzero polynomial
equation of the claimed degree at the given parameter.
Additional vertices are determined by taking common normals.

Here are useful facts about these polynomials. Write
N(U) = U·U. This positive definite binary quadratic has two
nonreal conjugate roots. Use either root for evaluation,
keeping the bilinear pairing. This is simply a way of testing
a polynomial identity. One could work modulo the irreducible
quadratic instead.

* At a nonreal parameter a rank-two real linear parametrization
  has a nonzero value which is not a real line up to scale.
  Two such vectors from different real planes are independent
  there. Otherwise they would be on the real intersection line.
* Put L = U at a root of N(U). A vector perpendicular to L
  with square length zero is proportional to L. Indeed the
  bilinear orthogonal complement of a two-dimensional space
  has dimension one, so two independent vectors cannot span
  a totally isotropic plane.
* A perpendicular mate Û in the same fixed plane is then
  proportional to L. It is a nonzero linear vector there.

## 2. One basis

Let h be the fixed normal of the plane of p,q. Propagate
linearly from u along the path to z, and from u to v.
The equations left include

    det(U,V,Z) = 0.

If this cubic were an identity, evaluate at a root of N(U).
The planes of u and v are different since otherwise their
common normal x would be over K. Thus U,V are independent
at this parameter and U·V = 0. Since U is perpendicular
to their span, U·Z vanishes too.

Consequently U·Z is a constant multiple of N(U), since both
roots occur. The constant is nonzero since at the actual
parameter z cannot be perpendicular to u, whose mate in
x⊥ is v. On the other hand, expanding along the orthogonal
frame P,Q,h gives identically

    (U·Z) N(h) = (U·h)(Z·h).

This follows since U is perpendicular to P, and Z to Q.
The right side has a real projective zero, impossible for a
nonzero multiple of N(U). This proves the claimed bound.

## 3. Two bases

Use the linear parametrizations of u,v,û,p,q and, in the
second case, p̂, linked along the indicated edges. Take
X and Y the common normals of U,V and P,Q respectively.
These are quadratic vectors. The planes in each of the
two pairs are different since x,y are outside K. Hence
X and Y are nonzero at every nonreal parameter. It remains
to prove that the quartic X·Y is not identically zero.

Suppose it were. At a root of N(U), we have X proportional
to L since U,V are independent and both are perpendicular
to L. Then Y too is perpendicular to L. The vector Û is
proportional to L.

**First contact, û perpendicular to p.** We have P perpendicular
to L. The planes of p and u are different. Otherwise p would
be u as the mate of û. Hence P is independent of L, so P
has nonzero square length by §1. In particular P and Y are
independent since they are perpendicular. Both are perpendicular
to L and to Q. It follows that Q and L are proportional.
Thus q and u have the same K-plane. But at the actual parameter
both q and û are in this plane perpendicular to p. They must
coincide, since p is not the fixed plane normal. This is
impossible.

**Second contact, û perpendicular to p̂.** The planes of p and u
are different, since otherwise p would equal û. Thus P̂ is
independent of L. Being perpendicular to L, it has nonzero
square length by §1. In particular P and P̂ are independent.

Now P̂ and Y are both perpendicular to L and to P. If they
were proportional, Q would be perpendicular to both P and P̂,
so would lie on the fixed real normal of their plane. This
is impossible at a nonreal parameter. Thus P̂ and Y are
independent, forcing P proportional to L, again impossible
since their real planes are different. This proves the
degree-four bound.

A useful feature in both proofs is that only the starting
mark needs a parameter. The hypothesis on the other planes
makes all other marked rays linear in it, without introducing
square roots.
