# Two horizontal sides force a quartic field

Take a real orthonormal frame X,Y,e and one more horizontal
leaf D in the XY plane, distinct from X and Y. Consider

    P(q) = (e·q)(X·q)(Y·q)(D·q).

This is the only possible missing quartic up to scale and the
quadratic ambiguity when X,Y,D,e are all high, by
[101h](101h-high-rays-force-factors.md). Throughout this note
a basis is level when P sums to zero over its three unit rays.

Let H,J be perpendicular horizontal rays, each distinct from
X,Y,D. A **side** at H or J is a level basis through it avoiding
e. A **pair** of label L ∈ {X,Y,D} consists of the two slots
with nonzero P in a level basis whose third slot is perpendicular
to L. We say a side meets such a pair when they share one of
these slots.

**Hand theorem.** Suppose there is a side at H and one at J
and each meets a pair. Then after naming the rays within X,Y
and H,J suitably, the side at H meets a pair of label X, and
the side at J one of label D. The horizontal angles satisfy

    (D·X)² = (1+√13)/12,          (H·X)² = (1+√13)/6

on unit representatives. All horizontal squared cosines lie
in ℚ(√13). The field of squared cosines of the whole local
configuration, including the two pairs with their blockers,
is precisely

    ℚ(t),      t > 0,      t⁴+3t²−1 = 0.

It has degree four and two nonreal embeddings. In particular
this local pattern is impossible over totally real coordinates.
No KS, order or multiplicity assumption is needed.

## 1. Which pairs can meet a side?

Write X,Y as horizontal coordinate axes. Choose signs and name
H,J so the unit representatives have the forms

    D = (a,b),        M = (−b,a),       a,b > 0,
    H = (u,v),        J = (−v,u),       u,v > 0.

Here M is the horizontal normal to D. Put w = b/a and t = v/u.
Then w ≠ t.

The two nonhorizontal slots on the side at H are e±J up to
scale. Indeed rotate an orthonormal pair in the plane of e,J.
The sum of P is a nonzero constant times

    sin θ cos θ (sin² θ−cos² θ).

The first two factors cannot vanish. Likewise the side at J
uses e±H.

Let U be a unit pair endpoint. For label X the other endpoint
is the normalised projection of X onto U⊥. As in
[101n §2](101n-a-unique-hexagon.md#2-a-repeated-endpoint-forces-a-continuation),
write x = X·U and z = D·U. Since Y·U ≠ 0 and X·Y = 0, the
level test reduces to

    (1−2x²)z + ax = 0.                                          (1)

For label Y interchange X,Y and a,b. At the side through J
these equations are impossible because the horizontal part
of U points along ±H. At the side through H, substituting
U = (e±J)/√2 in (1) gives b u³ = a v(1+u²). Thus the two
possible conditions are

    label X at H       w = t(2+t²),
    label Y at H       w = t³/(1+2t²).                          (2)

They are mutually exclusive.

For label D write the blocker as M+s e. In its perpendicular
plane choose the orthonormal basis

    D,        (e−sM)/√(1+s²).

On a level pair the values of (X·q)(Y·q) must agree, since
the two nonzero values of (e·q)(D·q) are opposite. Their
common value is the average of the values on the displayed
basis, hence

    ab/[2(1+s²)] > 0.

This precludes label D at the side through H. At the side
through J, a contact with (e±H)/√2 has s² = (bu−av)² and
the condition becomes

    (1+(bu−av)²)uv = ab.

After clearing denominators the equation is

    (w−t)[t(2+t²)w−1−2t²] = 0.                                 (3)

All the tests are reversible. The remaining endpoint obtained
by projection has nonzero P since the other endpoint does
and the sum is zero.

## 2. Solving both conditions

Interchange X,Y if necessary to take the first case of (2).
By (3) and w ≠ t,

    t²(2+t²)² = 1+2t²,
    (t²+1)(t⁴+3t²−1) = 0.

Consequently t² = (√13−3)/2 and w² = 1+2t². Taking reciprocals
of 1+w² and 1+t² gives the claimed squared cosines. Since w/t
belongs to K = ℚ(√13), the horizontal rays have representatives
over K in the orthogonal coordinates X,tY, whose Gram matrix
is diagonal over K. Their squared cosines generate K.

To include the other rays use X,Y,√(1+t²)e as coordinate
vectors. Their Gram matrix is over K. The four slots e±H and
e±J have representatives over K(t) in these coordinates,
and so do the projected endpoints and blockers. Conversely
let U = e+εJ and W = e+δH be the slots involved in the two
contacts, without normalising, where ε,δ = ±1. The projection
V of X onto U⊥ is X+(εv/2)U. Its squared cosine with W is

    (2δ+εt)²/[4(2+t²)].

Together with K this recovers t. The norm of t² from K to ℚ
is −1, so t² cannot be a square in K. The two roots over the
other embedding of K are nonreal. This proves the field
assertion.

## 3. Realisation

Take the stated t and w = t(2+t²), use X,Y,e,D,M,H,J as
above, and take both signs in both contacts. This gives
19 distinct rays with 31 perpendicular pairs and nine
geometric bases. All nine are level. The local pattern
therefore occurs even with all geometric constraints imposed.

The small check [two_sides.py](two_sides.py) computes every
pair and basis from these coordinates. It uses integer
polynomials modulo t⁴+3t²−1 and clears the fourth powers of
the lengths in the level equations. Run `python3 -B two_sides.py`
from this directory with assertions enabled to obtain `19 31 9`.
