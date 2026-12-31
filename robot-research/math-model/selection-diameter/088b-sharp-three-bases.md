# The exact cap threshold for three real bases

For a unit pole h write c(v) = (h·v)² using unit representatives.
Put

    K(t) = √(1−t) + √(t(1−2t)),        0 ≤ t ≤ 1/2,
    t₀ = 0.1600220052… ,
    D = 1/(2+2K(t₀)²) = 0.1958156390… ,

where t₀ is the unique root in (0,1/4) of
1−10t+26t²−16t³ = 0.

**Theorem, hand proof.** Given any three real orthogonal bases
in dimension three, an independent set meeting all three exists
using only rays with c ≥ D. The constant is best possible.

Thus if an independent selection misses at most three bases
and fits in the **open** cap sin² ρ < D about some pole, it can
be extended. Indeed no ray of squared height at least D can be
perpendicular to one in this cap. At equality for the radius
there is an obstruction even to extension of a given selection.

This sharpens the m = 3 row of
[027e](../zero-arcs/027e-propagating-margins.md)
from 9/46, replacing its certificate by a two-variable estimate.
The diameter result [088c](088c-three-missing-bases.md)
uses a different consequence of the same estimate.

## 1. Two perpendicular choices with a common blocker

Take two perpendicular unit rays y,z. Suppose x differs from
both. In the basis at y suppose one of the other slots is
perpendicular to x. The remaining slot v is the direction
of the projection of x onto y⊥. Similarly get w at z.

Put P = 1−c(x) and Q = c(v)+c(w). Complete y,z with n.
Write g = x·n and t = g²/(1+g²). Then

    √c(x) ≤ √((1−t)Q) + √(t(1−2t)P).                 (1)

Indeed the two unnormalised projections add to x+g n,
and the sum of their squared lengths is 1+g². Hence

    |h·(x+g n)| ≤ √((1+g²)Q).

On the other hand x+g n = (1+g²)x + g(n−g x), and
|h·(n−g x)| ≤ √((1−g²)P). Combine and divide by 1+g².

We record two consequences. If P,Q ≤ 2d then

    1 ≤ 2d (1+K(t)²).                               (2)

For arbitrary P,Q there is also the bound

    P+Q ≥ 3−√5.                                     (3)

For (3) put A = (3+√5)/4. By Cauchy the square of the
right side of (1) is at most (A−1)P + A Q since

    t(1−2t)/(A−1) + (1−t)/A ≤ 1.

After clearing denominators the required difference is
2At²−t+(A−1)² = 2A(t−1/(4A))². Now add P to both sides.

## 2. Three bases

Mark a slot available when its height c is at least D.
Two observations simplify the proof.

* K attains its maximum at t₀. On (0,1/4) its derivative
  vanishes at the stated cubic, by squaring the equation
  (1−4t)√(1−t) = √(t(1−2t)). The left side decreases
  and the right side increases there. On [1/4,1/2] K
  decreases. We have 9/46 < D < 1/5. For the upper
  bound take t = 1/6. For the lower bound use Cauchy,
  K² ≤ 15(1−t)/11 + 15t(1−2t)/4 ≤ 15/11+(105/44)²/30
  < 14/9.
* If each of at most three bases has at least two available
  slots, there is an independent choice. A shared available
  slot meets two bases at once and is compatible with a
  choice at the third. Otherwise restrict to two available
  slots per basis. There is at most one perpendicular pair
  across any two such pairs. Two contacts at the same end
  would make that end the third slot of the other basis,
  again shared and available. Two disjoint contacts give
  a square, impossible by uniqueness of the common
  perpendicular. The union bound on random choices gives
  failure probability at most 3/4.

No basis can be wholly unavailable since its three heights
sum to one. Hence if selection is impossible some basis
forces a single x. Select it. We have 1−c(x) < 2D.
Remove all bases met and forbid rays perpendicular to x.
In each remaining basis at most one slot is perpendicular
to x, with height below 2D. All previously unavailable
slots have height below D. Thus no basis is fully blocked.

By [088 §1](088-two-missing-bases.md) the only failure
left is two bases with single available choices y ⟂ z.
The four other slots in them have total height at least
one. If only one slot or none is lost to x, this sum is
below 5D < 1. So each basis loses a slot to x. The two
remaining blocked slots v,w were unavailable originally.
We obtain P,Q < 2D, contradicting (2) at some d < D.

## 3. A sharp configuration

Take y,z,n orthonormal. Put

    e = (y+z)/√2,       f = (y−z)/√2,
    g = √(t₀/(1−t₀)),   b = √(1−g²),
    x = b e + g n,      a = g e − b n,
    h = √(1−2D) x + √(2D) a.

Use the first basis x,(a+f)/√2,(a−f)/√2.
In the second basis take y, the normal to x and y, and
the projection direction v of §1. Do likewise at z.

The two slots other than x in the first basis have
height D. So do v,w. Indeed the two unnormalised
projections have equal lengths and equal dot products
with h. The projection of h off x is opposite n−g x
and √(1−2D) = √(2D)K(t₀), giving equality in (1)
with P = Q = 2D. Equivalently

    h·v = h·w = ((1+g²)√(1−2D)−g b√(2D))/√(2(1+g²))
              = √D,

with signs chosen along the projections. Requiring c > D
forces x, then forces y and z, which are perpendicular.

For the extension example take the four indicated slots
of height D. For each one, project h to its perpendicular
plane and choose the resulting ray. The four rays have
squared height 1−D and are pairwise nonorthogonal since
D < 1/2. They block precisely what is needed to prevent
extension to the three indicated bases.
