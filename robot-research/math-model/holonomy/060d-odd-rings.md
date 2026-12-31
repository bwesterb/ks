# The exact turning budget on an odd orthogonality ring

Let r₀,…,rₘ₋₁ be unit representatives of real rays, consecutive ones
perpendicular cyclically, m odd and m ≥ 3. Repetitions are allowed.
Write

    tᵢ = |rᵢ₋₁ · rᵢ₊₁|,        αᵢ = acos tᵢ,        0 ≤ αᵢ ≤ π/2.

Here the frame of the edge rᵢ₋₁,rᵢ turns about rᵢ until rᵢ₋₁
goes to rᵢ₊₁ as a line. The complementary third slot goes to
the new third slot. This is map A of
[060c](060c-cycling-pentagons.md), even when it costs more than 45°.

**Theorem.** The following three sharp bounds hold.

    Σ acos((1+tᵢ)/2) ≥ π,                                    (1)
    Σ αᵢ ≥ m acos(2 cos(π/m)−1) > π√2,                        (2)
    Σ tᵢ ≤ m (2 cos(π/m)−1).                                (3)

For (2) and (3) equality at fixed m forces the regular ring, up to
orthogonal transformation and choice of representatives. In degrees
the minimum total turn at lengths 3, 5, 7, 9 is respectively 270,
259.136…, 256.791…, 255.885… . The infimum as the length varies
is 180√2 degrees.

When the product of the **signed** diagonal dot products is
negative, the stronger bound Σ αᵢ ≥ 3π/2 holds. This extra case
matters because it may be impossible to choose representatives with
all the diagonal dot products positive. The product sign is invariant
under reorienting any of the representatives.

The proof of (1) with nonnegative product is very short. The negative
case takes a two-axis rotation argument. For background on optimal
rotations with two controls see
[Yuly Billig](https://arxiv.org/abs/1409.3102). Below we prove the
specific estimate we need, including the case of finitely many turns.
I have not checked priority for these inequalities.

## 1. A path from a point to its antipode

The diagonals with step two form a single cycle since m is odd.
If their product is positive, orient the representatives to make
all the diagonal dot products positive. If one dot product is zero,
cut the cycle there and orient along the remaining path so all are
nonnegative.

Put zᵢ = (rᵢ₋₁−rᵢ)/√2. These are unit vectors and

    zᵢ · zᵢ₊₁ = −(1+tᵢ)/2.

Thus the vectors (−1)ⁱ zᵢ go from z₀ to −z₀ over m steps of the
lengths in (1). The triangle inequality on the unit sphere proves (1).

## 2. Negative product means a quarter-turn

Use the frame with its first two axes rₘ₋₁,r₀ and third axis their
oriented normal. Make the m turns of lengths αᵢ, always transporting
the incoming ray to the outgoing ray and choosing the representative
with positive dot product with its predecessor. The turns alternate
between the first two **current** axes. In moving coordinates the
endpoint is therefore a product of rotations alternately about the
first two coordinate axes.

The first two lines are interchanged after one lap. After two laps
the initial first vector returns with a sign equal to the product
sign. Indeed on every other step it stays fixed, and on the remaining
steps its changes follow the entire step-two cycle once. Thus when the
product is negative the endpoint P after one lap is a signed exchange
squaring to minus the identity on the first two axes. It is a quarter-turn
about the third axis.

We show in §3 that this costs at least 3π/2 using only the first two
axes. On [0,π/2] the function

    f(a) = acos((1+cos a)/2),      f′(a) = cos(a/2)/√(1+cos²(a/2))

is strictly concave, with the right derivative at zero understood.
Hence f(a) ≥ 2a/3 by the chord. The cost bound therefore proves (1)
also in this case.

## 3. A quarter-turn about the unused axis costs at least three

Fix P, a quarter-turn about the third axis. Among products of a fixed
odd number m of alternating rotations about axes one and two, with
product P, minimise the sum T of absolute angles. Either starting
axis is allowed. Each angle may be taken in [−π,π], so if there is
such a product a minimiser exists. Three quarter-turns suffice, by
conjugation. A single factor is impossible.

A zero turn can be removed and its neighbours combined, giving
two fewer factors at no extra cost. This works cyclically. If
A₁…Aₘ = P, move A₁ to the end as P⁻¹A₁P, which exchanges the
two axes and retains the cost and alternation. Thus we can argue
by induction on odd m. A turn of size π already leaves at least
π/2 to pay, since deleting it leaves a product at distance π
from P and hence at distance at least π/2 from the identity.
Use the ordinary rotation angle as distance, invariant under
left and right multiplication.

Consider a minimiser with all angles nonzero and of size below π.
Write each turn as a positive angle around a signed coordinate
vector uᵢ, one of ±e₁, ±e₂. Write Qᵢ for the product *before*
that turn. Varying the angle differentiates the endpoint, after
multiplication on the right by Pᵀ, in the infinitesimal rotation
direction Qᵢ uᵢ. These vectors span three-space. Indeed the first
and third axes, viewed in coordinates just before the second
turn, are along one line and its rotation by that turn, while
the second axis is perpendicular to both. The Lagrange multiplier
rule now gives a vector λ such that

    λ · Qᵢ uᵢ = 1        for each i.

Let p = Qᵀ λ at any switch, Q the product so far. The previous
axis and the next axis are different, so p has both first and
second coordinates of absolute value one. This includes the
initial and final switches since P exchanges the axes and m is
odd. The sign of either coordinate specifies the sign of its
turn. The third coordinate has constant absolute value c.

By a determinant-one signed permutation preserving the third
line we can start at p=(1,1,c) with c ≥ 0, possibly exchanging
the two starting axes. The endpoint remains a quarter-turn in
one direction or the other. We have c > 0 since for c=0 no turn of
size strictly between 0 and π can end at another such switch.

During a turn p is rotated by the inverse of that turn. There
are exactly two possibilities from (1,1,c).

* Turning about e₁ gives the next switch at (1,1,−c) after
  2 atan c. Indeed the second coordinate is cos a + c sin a.
  The next turn must be about e₂. By symmetry this returns to
  (1,1,c), and the pattern continues. An odd number of these
  turns reverses the third coordinate, impossible for Pᵀp.
* Turning about e₂ gives the next switch at (−1,1,c) after
  a = 2 atan(1/c). Now the first coordinate is cos a − c sin a.
  This next position is Dp with D the positive quarter-turn
  around e₃. The next axis is −e₁ = De₂. Thus the turns have
  the same length and their axes follow e₂, De₂, D²e₂, … .

In the second case Pᵀp = Dᵐp at the starting p, so P = D⁻ᵐ.
Putting A equal to the turn about e₂ by a, we have

    P = A (D A D⁻¹) … = (A D)ᵐ D⁻ᵐ,       (A D)ᵐ = I.

The angle β of A D satisfies cos β = −sin²(a/2) by the trace.
Hence π/2 < β < π and mβ is a multiple of 2π. Since m is odd,

    m(β − π/2) ≥ π/2.

For a ≤ π/2 use β − π/2 ≤ a/3. Indeed β has increasing
derivative sin(a/2)/√(1+sin²(a/2)), and its values at 0 and
π/2 are π/2 and 2π/3. Thus ma ≥ 3π/2. For a > π/2 this already
follows from m ≥ 3. This completes the proof.

## 4. Sharpness and equality

Apply Jensen's inequality to f in §2 to get (2) from (1). The
strict bound follows from f(a) < a/√2 for a > 0. Likewise
t ↦ acos((1+t)/2) is strictly concave on [0,1], giving (3).
The inverse of f has derivative √2 at zero, giving the limit
in (2).

To attain all three take c=cos(π/m), φ=π−π/m and

    rᵢ = (cos(iφ), sin(iφ), √c)/√(1+c).

This closes since m is odd. Adjacent dot products are zero and
every step-two dot product equals 2c−1.

Equality in either (2) at fixed m or (3) requires all tᵢ equal
and equality in (1). For m ≥ 5 the negative-product case gives
strict inequality in the chord estimate when all αᵢ have their
required common value strictly between 0 and π/2. Thus use §1.
An antipodal path of length π with equal nonzero steps, each
less than π, lies on a great semicircle. This fixes all zᵢ up to
orthogonal transformation, hence fixes all differences rᵢ₋₁−rᵢ.
These differences span a plane. Given one configuration, the only
possible change with the same differences is translation, and unit
length requires this translation perpendicular to all differences.
The two possible common heights above that plane are related by
reflection. For m=3 the claim follows from orthogonality directly.

## 5. Use in a KS problem

These constraints apply to every odd closed walk, including both
odd walks of a [two-choice contradiction](../odd-walks/003-two-choices.md).
They use only the overlaps between neighbours of a ray. For example
if an odd ring has length m, somewhere along it two neighbours of
one pivot have absolute dot product at most 2 cos(π/m)−1.

The inequality on a sum of angles also survives *overlapping*
rings. Put nonnegative weights on the rings and add (1), charging
the same wedge of rays only according to its total weight. No
choice of signs needs to be shared between the rings. A large
angle proves a local price, and does not by itself give a ray
bound of 31.
