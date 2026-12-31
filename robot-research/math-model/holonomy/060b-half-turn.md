# Cycling a frame by turns about its own axes costs at least 180°

**Theorem.** Start at any orthonormal frame. Rotate about any one
of its **current** axes at each step. End at the original frame
of lines with a cyclic permutation of the three axes. Then

    Σ absolute rotation angles ≥ π.

The bound is sharp, by two quarter-turns about different axes.
In the equality case the motion around the closed loop, after
possibly changing its starting point, consists of **two
quarter-turns**. Consecutive pieces of one uninterrupted turn
are treated as one. In particular a simple cycle of geometrically
distinct unordered frames, changing axes only at vertices and with
every step shorter than a quarter-turn, has strict inequality.

The ordinary angle of the endpoint rotation is only 120°. The
restriction to current axes matters. For related work on optimising
turns around **two** axes see [Yuly Billig, Optimal attitude control
with two rotation axes](https://people.math.carleton.ca/~billig/papers/SO3control2.pdf).
We give the argument for the three-axis problem below, including
the variational step.

## 1. A fixed direction supporting an optimal motion

Let Q be the rotation taking the initial oriented frame, chosen to
be the standard basis, to the current one. Write [u] for the map
z ↦ u × z. The endpoint P is a signed permutation of determinant
one inducing a three-cycle. Allow the more general motions

    Q′ = Q [u],       Q(0) = I,       |u|₁ ≤ 1

with measurable controls. The original turns at speed one use
the six signed coordinate vectors as controls. We minimise time
to P in the larger class. Equivalently a motion with a bounded
control w of arbitrary speed costs ∫|w|₁. Indeed change time by
integrating |w|₁+δ, then let δ decrease to zero.

A minimiser exists. Take a sequence of times approaching the
infimum T and extend the paths by rest on a common bounded time
interval. They are uniformly Lipschitz, so a subsequence converges
uniformly. For h positive each path satisfies

    Q(t)ᵀ (Q(t+h)−Q(t)) ∈ h {[z] : |z|₁ ≤ 1} + O(h²)

by integration, with uniform error. This property passes to the
limit. At almost every t differentiation now gives the required
control, and the limit reaches P at T. The minimiser has |u|₁ = 1
almost everywhere.

We claim that there is a constant vector λ in space such that

    p(t) = Q(t)ᵀ λ,      |p(t)|∞ = 1,      p(t)·u(t) = 1 a.e.      (1)

Here |p|∞ denotes the largest absolute coordinate. In particular
a nonzero control component requires that coordinate of p to be
±1, with matching sign.

To prove this directly, for bounded perturbations h set

    D(h) = ∫₀ᵀ Q(t) h(t) dt.

The endpoint for u+εh, multiplied on the right by Pᵀ, is
I+ε[D(h)]+O(ε²). Indeed the perturbed path times Qᵀ has derivative
ε times the perturbed path times [h] Qᵀ. Its uniform difference
from I is O(ε), proving the expansion on integration.

If D(h)=0, the endpoint can be corrected by a rotation of angle
O(ε²) and hence cost O(ε²), since |w|₁ ≤ √3 |w|₂. Thus u minimises
∫|w|₁ subject to the **linear** condition D(w)=D(u). Otherwise
interpolation toward a cheaper w would save a positive multiple
of ε by convexity, contradicting optimality after correction.

Define a norm on three-space by

    N(z) = inf { ∫|w|₁ : D(w)=z, w bounded }.

Indeed |z|₂ ≤ N(z) ≤ √3 |z|₂, using w(t)=Q(t)ᵀz/T for the upper
bound. Homogeneity and the triangle inequality follow immediately.
Take a supporting functional λ with λ·z ≤ N(z) and equality at D(u).
Then ∫ p·w ≤ ∫|w|₁ for every w, giving |p|∞ ≤ 1 by testing signed
coordinate vectors on intervals. Equality for u implies (1),
using continuity for |p|∞.

Thus p moves on the surface of a cube, has constant Euclidean
length, and satisfies

    p′ = −u × p,              p(T) = Pᵀp(0).                      (2)

## 2. Motion on the cube

Call a time a tie if two or more coordinates of p have absolute
value one. Between ties (1) makes u a single constant signed
coordinate vector. There must be a tie, since one axis alone
cannot induce a three-cycle. We can start the clock there. Extend
Q by Q(t+T)=Q(t)P. The new control on the next period is Pᵀu(t)
and p(t+T)=Pᵀp(t). Both equations are unchanged. Starting at s
use Q(s)ᵀ Q(s+t), still with endpoint P, and Q(s)ᵀλ.

Write |p|₂² = 2+c², with 0 ≤ c ≤ 1. At a tie the absolute
coordinates are 1,1,c. If c = 1, p is constant at a cube vertex.
Equations (1) and (2) give u=p/3 and ordinary angular speed 1/√3.
As P has trace zero, its angle is 2π/3. Hence T ≥ 2π/√3 > π.

Suppose c < 1. Ties occur at a finite set of **positions** of p.
Use a determinant-one signed permutation of the coordinates to
place any one of them at (1,1,c), using the interchangeable first
two positions to get the determinant right. Such a simultaneous
change conjugates P and preserves (1) and (2).

First let 0 < c < 1. Leaving (1,1,c) with u the first coordinate
vector e₁ would immediately make the second coordinate greater
than one. Thus on a non-tie interval starting there u=e₂.
The pair (p₁,p₃) rotates from (1,c) to (c,1). Its first new tie
is reached after

    α = π/2 − 2 atan c.

In particular all open intervals between ties have the same
positive length. There can be only finitely many of them in one
period starting at a tie. No interval of ties is possible. On it
p would be constant and u parallel to p, but u has no component in
the position of c. Consequently T=mα for an integer m.

## 3. The possible return times

Continue with 0 < c < 1 and p(0)=(1,1,c). Write D for the cyclic
coordinate permutation e₁ ↦ e₂ ↦ e₃ ↦ e₁, now unrelated to the
linear map in §1. The first interval takes p to Dp(0). By cyclic
symmetry the controls are e₂,e₃,e₁,e₂,… . If A is rotation about
e₂ by α then

    p(T) = Dᵐp(0),       Q(T) = A (D A D⁻¹) … = (A D)ᵐ D⁻ᵐ.

The only determinant-one signed permutation fixing (1,1,c) is the
identity. By (2) we must have P=D⁻ᵐ. Hence 3 does not divide m,
and (A D)ᵐ = I.

The angle β of A D satisfies

    cos β = −(1+sin α)/2.

This follows on taking the trace, which is −sin α. As α goes
from 0 to π/2 the angle β increases from 2π/3 to π, with

    dβ/dα = √((1+sin α)/(3+sin α)).

The derivative is strictly increasing, so the graph lies strictly
below its chord at the interior values under consideration.
But mβ is a multiple of 2π, strictly greater than 2πm/3. Thus

    2π/3 ≤ m(β−2π/3) < 2mα/3 = 2T/3.

It follows that T > π.

## 4. The boundary case and equality

Finally let c=0. From (1,1,0) either e₁ or e₂ is possible on
departure. Both give a quarter-turn to the next tie. There are
finitely many such intervals. Any remaining intervals consist
of ties, with p constant and u=p/2 by (1) and (2). Their angular
speed is 1/√2.

There must be at least one quarter-turn, since a constant p with
one zero coordinate cannot be fixed by Pᵀ. With just one such
turn and T ≤ π the rest of the path has ordinary angular length
at most π/(2√2). Omitting the rest therefore changes the endpoint
by less than π/2, by the triangle inequality and invariance of
rotation angle under conjugation. This is impossible. The
quarter-turn and P are distinct determinant-one signed permutations
and the distance between any two such rotations is at least π/2.
For example a nonidentity one has trace at most one.

Thus T ≥ π also in this case. Equality requires precisely two
quarter-turn intervals and no other positive time. This proves
the sharp bound for the larger control class and hence for any
finite sequence as stated. For an equality sequence the two
physical pivots must differ, since otherwise the permutation
would fix an axis. The switches therefore occur at actual vertices
of a piecewise axial path. The unordered frames at the two switches
coincide, ruling out equality on a simple cycle.
