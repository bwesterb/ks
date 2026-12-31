# One ray off the prescribed planes costs at most degree four

Let X have **minimum cardinality** among uncolourable systems of
real rays in dimension three. Fix any subfield K of ℝ. One can
also work with a positive definite metric over K. A K-ray is a
direction with a nonzero representative over K. A K-plane is the
kernel of a nonzero linear form over K. It need not have its
normal in X.

Delete the K-rays from the full perpendicularity graph. Take
any remaining connected component C. Its field over K is obtained
by adjoining all within-ray coordinate ratios in C.

**Theorem, by hand.** If all but at most one ray of C lie on
K-planes, **the component field has degree at most four over K**.
If every ray of C lies on a K-plane, the degree is at most two
by [049h](../fields/049h-linear-relations.md).

In particular, if in the entire system only one ray has its
three coordinates linearly independent over K, then the whole
placement is defined over a field obtained by a single extension
of degree at most four followed by square roots. The latter are
square roots of elements of K. We do not claim that a quartic
extension itself can be obtained by square roots.

**Motion consequence.** In any moving frame along a continuous
motion, fix a connected component of the rays whose directions
vary in that frame. Here the edges are the prescribed right
angles. At least **two** of its directions escape every fixed
plane, meaning that each of their trajectories separately spans
three dimensions. This holds in every such component on every
open subinterval. In particular at least two rays there have
**no stationary neighbour**. The first formulation is stronger
because a fixed plane need not come from a labelled neighbour.

The minimum assumption excludes a placement of the prescribed
right angles in which two labels coincide. A colouring of the
smaller image would pull back. This is the use of a limit as
in [note 11](../../for-math-model/011-limits-and-modulo-two.md).
The proof allows extra right angles in a limit.

## 1. One projective parameter

Suppose v is the exception. It has no K-neighbour. Choose a basis
v,y,z through v, possible since a minimum system is ray-critical.
Both y and z belong to C. Call the components of C minus v the
pieces. All their rays lie on K-planes and none are K-rays.

For a ray u in a piece let Lᵤ denote its unique K-plane. By
[049h §1](../fields/049h-linear-relations.md), along any edge
uw of a piece the rule

    u ↦ L_w ∩ u⊥

is a projective isomorphism between the two projective lines
over K. Indeed a rank-one restriction of the pairing would
force u or w to be a K-ray. Along a spanning tree we therefore
have homogeneous linear formulas over K in a root parameter
[s:t]. Each formula gives a nonzero representative at every
real parameter, and runs over the entire line in its plane.

In the piece containing y,z take y as root and include the edge
yz in the tree. Write Y,Z for their linear representatives.
Their common perpendicular gives a homogeneous quadratic vector

    V(s,t) = normal(Y(s,t),Z(s,t)).

Here normal is the cross product followed by the inverse of
the metric matrix. Y,Z remain perpendicular, so V never vanishes
at a real projective parameter.

For every other piece choose a root u adjacent to v. Its plane
has K-normal h. Use

    U(s,t) = normal(V(s,t),h)

and propagate the tree formulas from this root. These are
homogeneous quadratics. U is nonzero at the actual parameter,
since v does not lie on any K-plane. At most finitely many
real parameters have to be avoided to keep all representatives
nonzero. All contacts with K-rays are automatic since they
prescribe the planes being used.

Consequently the parameter generates the whole component field
over K. Conversely it belongs to that field by taking the
coordinates of y in its plane. Every remaining edge gives a
homogeneous polynomial over K of degree at most four. If even
one of them is nonzero we are done, including at a possible
parameter at infinity.

## 2. Why some polynomial is nonzero

Otherwise the formulas work on the whole real projective line
outside a finite set. Keep all other components and K-rays
fixed. Even at an excluded parameter we obtain a placement by
taking a limit along a subsequence, by compactness of the
finite product of real projective planes. The rays with nonzero
representatives there retain the directions in the formulas.
In particular every ray in the piece of y,z sweeps its entire
line, and v always has the displayed direction.

No basis can lie wholly in that piece. The determinant of its
three linear representatives would be a homogeneous cubic
without a real projective zero, impossible by comparing
antipodal parameters on the circle.

Neither y nor z has a K-neighbour. Indeed, if h were such a
neighbour of y, choose the parameter for which Z lies in
L_z ∩ h⊥. As Y also lies in h⊥, v now coincides with h.
The same argument works for z.

Choose a third neighbour w of y, different from v and z.
There is one by minimum degree three, and it lies in the same
piece. It cannot be adjacent to v since y and v already have
common perpendicular z. A basis through w must therefore
consist of w, a K-ray h, and another member u of this piece.
Two K-rays would make w a K-ray as well. We have u ≠ y,
since y has no K-neighbour.

Choose now a parameter for which Y lies in L_y ∩ h⊥. Then
Y and u are both perpendicular to w and h, hence coincide.
This last contradiction proves the field theorem.

There is a refinement if the degree is exactly four. In the
piece of y,z every additional edge test has degree at most two,
and each extra contact with v has degree at most three. Hence
they all hold identically. Some other piece is necessary.
In that other piece either a non-tree contact gives an equation
or some further neighbour of v does. Thus if C minus v is
connected the degree bound drops to **three**.

## 3. Continuous motions

The same proof uses fixed real planes for varying rays. Here
is the detail needed when a trajectory is constant on part of
an interval. Suppose a varying component C has at most one ray
escaping all fixed planes. Among open subintervals with some
variation in C choose one minimizing the positive number of
varying rays in C. Take a connected component of those rays.
New stationary neighbours count as fixed. There is still at
most one exception to lying on fixed planes.

The projective isomorphism argument on an edge of two varying
plane rays works on this interval. In the rank-one case a
product of two fixed linear forms vanishes throughout. One
endpoint can be varied on a smaller open interval where its
factor never vanishes. This follows by continuity, since the
vanishing position is a single direction in its plane. The
other endpoint is then stationary there, against minimality
of the number varying.

With no exceptional ray use the one-parameter proof of 049h §2.
All residual polynomials vanish identically since the root takes
infinitely many distinct values. To recall the contradiction,
a basis cannot have three varying rays by the cubic determinant,
or just one. In a basis with two varying rays and one stationary
ray h, either varying ray has an additional varying neighbour,
since two stationary neighbours would fix it. Sweep that
neighbour into h⊥ to obtain a collision.

With one exceptional v use §§1–2. Again the root y takes
infinitely many values. The quadratic V cannot be constant as
a direction since v varies. Away from the finitely many parameter
values where it is parallel to an auxiliary plane normal,
every other formula is forced by the prescribed edges. Thus
all residual polynomials vanish identically. The same collision
contradiction proves the motion assertion.
