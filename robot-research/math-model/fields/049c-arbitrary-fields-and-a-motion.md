# Which fields occur, even if every ray is essential?

Write F for the field generated over ℚ by all squared cosines
between pairs of rays, as in [049b](049b-the-field-of-squared-cosines.md).
Use **all** geometric perpendicular pairs and bases. A system is
ray-critical if deleting any ray makes it colourable.

**Theorem.** The possible F of finite real ray-critical KS systems
in dimension three are **exactly the finitely generated subfields
of ℝ**. In fact for each k ≥ 1 a single fixed graph on 28k+22 rays
suffices for every field with k specified generators. In particular
one graph on **50 rays** realizes every real number field, by the
[primitive element theorem](https://stacks.math.columbia.edu/download/book.pdf#page=416).

On **36 rays** we exhibit an exact continuous motion of six rays of
the repository's example, with all 79 perpendicular pairs retained
and no new ones appearing. Its field has unbounded degree even if
we restrict to algebraic positions.

These statements rule out a general rigidity or small-field argument
based just on deletion-criticality. They say nothing conclusive about
rigidity at **minimum cardinality**. A set of minimum order is
ray-critical, but the reverse implication fails.

## 1. Six fixed rays reveal the field

Take the three standard axes eᵢ and the three rays eᵢ+eⱼ, i < j.
Their squared cosines against x give every entry of its projector
Pₓ = xxᵀ/(x·x). The diagonal comes directly from the axes and

    (Pₓ)ᵢⱼ = c(x,eᵢ+eⱼ) − [c(x,eᵢ)+c(x,eⱼ)]/2.

Dividing by a nonzero diagonal entry gives the coordinate ratios.
This is the rational special case of 049b. With these six rays
present we can read every projective ratio back out of F.

Without criticality the theorem is immediate. Start with the integer
[31-ray example](../../experiments/local-minimality/ck31.txt)
containing these six rays, and for each desired generator s add
(1,s,0). The resulting F contains every s and cannot be any larger.
Conversely a finite set gives a finite list of generators.

## 2. A tree with a forced pole

A piece has a specified ray p called its pole. We require that

1. the piece is colourable and always has p = 1,
2. after deleting any nonpole ray there is a colouring with p = 0.

The [integer 25-ray example](../../experiments/forced-rays/always-1-on-25.txt)
with pole e₁ at zero-based index 16 has these properties. It also
contains the six reference rays and e₁−e₂.

Combine two such pieces with poles x and y by adding a new base
a,b,p and just the contacts a perpendicular to x and b perpendicular
to y. Both child poles must be one, so a,b must be zero and p one.
A nonpole deletion within the first child allows x = 0. Put a = 1
and b = p = 0. If x itself was deleted the same choices work by
restricting any colouring of the first child. The second child is
symmetric. If a or b is deleted, choose both child poles and set
the rest of the new base to zero.

With k leaves, such a binary tree has 25k+3(k−1) rays. Join its
pole by a single perpendicular pair to the pole of one more 25-ray
piece, called the anchor. Both poles are forced to one, so this is
uncolourable. After a nonpole deletion give the affected pole zero.
After a pole deletion restrict any colouring of its piece. This
proves ray-criticality and gives 28k+22 rays. The idea of using
forced poles is developed also in
[034d](../skeleton-general/034d-forts-and-counterexamples.md).
Here the rational leaf and recovery of each angle are essential.

## 3. Installing exactly the desired field

Let K = ℚ(s₁,…,sₖ) ⊆ ℝ. Keep the anchor fixed in its given integer
coordinates. Place the root pole as a rational unit vector perpendicular
to e₁. Working from the root down, put a,b in the perpendicular
plane of the parent pole, then choose rational unit child poles
perpendicular to a and b respectively. All frame vectors can be
taken rational. Indeed the reflection with normal e₁−p takes e₁
to a rational unit p, with the identity used when p = e₁. It gives
a rational orthonormal basis of the perpendicular plane. Relative to
it we can use the circle

    C(t) = (1−t²)/(1+t²),        S(t) = 2t/(1+t²)

at infinitely many rational t. When picking a ray on a circle, each
previous ray other than the prescribed normal forbids only finitely
many positions by equality or perpendicularity. The same holds for
an orthogonal pair rotated together on the circle. Hence there are
no unwanted contacts or coincidences among these choices.

At the ith leaf the pole p is now fixed. Choose rational orthonormal
q,r spanning its perpendicular plane. Send the 25-ray coordinates to
the orthonormal frame

    p,    v = C(t)q+S(t)r,    w = −S(t)q+C(t)r

with t = sᵢ+m for a suitable integer m. For each nonpole of the
leaf its projection in the moving plane is nonzero. Its dot product
with any previous ray other than p is a nonconstant sinusoid plus a
constant as the frame rotates. Accidental perpendicularities and
coincidences therefore exclude only finitely many t. Install the
leaves in turn, retaining precisely the contacts specified in §2.

All homogeneous entries belong to K, so F ⊆ K. Conversely the leaf
includes the rays p+v and p−v. By §1 their projectors have entries
in F. Since p is a rational unit vector,

    (P_{p+v} − P_{p−v}) p = v.

Thus C(t) = v·q and S(t) = v·r lie in F and
sᵢ = S(t)/(1+C(t)) − m lies in F. This holds for every generator,
so F = K. All choices of generators yield the same labelled graph
at a fixed tree shape. This proves the theorem.

## 4. A motion with the full graph on 36 rays

Start from [moving36-whole.txt](../../experiments/rigidity/moving36-whole.txt)
in [round 30](../../notebook/30-rigidity-and-loose-bases.md). Use
zero-based row numbers, omitting the comment. Leave 30 rays fixed,
including the six of §1 and the following three.

    A = (2,1,1) at 26,   B = (2,−1,0) at 32,   D = (1,−1,1) at 5.

Write X(t) = (t,−2t−1,1). Set the indicated triples in order to

    27,31,34       x = X(t),     y = B × x,     z = x × y,
    30,35,29       u = X(s),     v = D × u,     w = u × v.

Here x and u are perpendicular to A, y to B and v to D. These
four pairs, the six pairs in the displayed triples and **one**
additional perpendicularity z,w are exactly the eleven pairs
involving any moving ray. The one remaining equation is

    z·w = (15t²−4t+2)s² + (21t²+16t+4)s + 12t²+14t+8 = 0.      (1)

At t = 4/5, s = −8/5 we recover the integer example. The derivative
in s there is 84/25. Thus one real root s varies continuously with
t on an open interval about 4/5. Shrink the interval so no two
rays coincide, no vector vanishes and no nonedge becomes a right
angle. All these conditions hold initially and there are only
finitely many. This proves an actual motion preserving the graph.
The changing ratio of ray 27 can be detected against the fixed six
rays, so a common orthogonal transformation cannot explain it.

By §1 the field on this interval is precisely ℚ(t,s). We can choose
t transcendental, or algebraic of arbitrarily high degree, and (1)
adjoins at most a square root. For example take t = 4/5 + 2^(1/d)/m
for large positive integers m. Its degree is d by Eisenstein. Thus
there is no bound on the degrees of the number fields even at this
single ray-critical graph.

## Checks

Run `python3 -B critical.py`. The [checker](critical.py) uses the
colouring code of 034d. It verifies the 25-ray piece including all
nonpole deletions, a 50-ray placement with just the designated
cross pair, and all single deletions of the 50 and 36 ray systems.
For the motion it also checks the fixed reference rays, the eleven
incident pairs, the initial point and (1) by polynomial interpolation.
It uses only Python 3 and integer arithmetic.
