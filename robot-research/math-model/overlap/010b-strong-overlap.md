# A nearly sharp cut for two pentagons sharing a diagonal

The proof and checker in [010](010-overlap-cut.md) check out. The same
hypotheses and numbering give a stronger inequality.

    4 D(A) + (29/8) D(B) + w₀(B) + w₂(B) ≤ 1.

The example of 010 violates this by 1/3. The first coefficient cannot
increase, even if the second drops to zero. With first coefficient 4,
the best second coefficient is between 3.625 and 3.629. These are local
claims for two rings with a common diagonal. The effect on whole-graph
searches has not been measured.

## Proof

Use [005's parametrisation](../pentagon-cuts/005-pentagon-convex-hull.md)
on B. Put x = x₀, s = 1/√x > 1, p = s²−1, q = z₁ > 0. Then

    z = (p, q, (1+q)/p, (1+p+q)/(pq), (1+p)/q),
    wᵢ = D zᵢ,     1/D = 3 + Σz = (p+1)/p · (p+2+q+(p+1)/q).

Here D denotes D(B). From [001](../pentagon-loss/001-pentagon-loss.md),
D(A) ≤ H(x) = (s−1)/(s²(s+1)), attained when A is symmetric at the
specified diagonal. For k=29/8, it therefore suffices to show

    (1 − 4H(x))/D − z₀ − z₂ − k ≥ 0.

On expanding, the left side becomes

    1/p + 8s/(s+1)² − 1 − k + Uq + V/q,
    U = (s−1)(s+3)/(s+1)²,
    V = s²/p · (s² − 4(s−1)/(s+1)).

Both U,V are positive. Indeed s³+s²−4s+4 is positive and increasing
for s ≥ 1. Thus Uq+V/q ≥ 2√(UV). Multiplying by p(s+1)² reduces
the desired inequality to

    2p s √((s+3)(s³+s²−4s+4)) ≥ R(s),
    R(s) = ((k+1)(s+1)²−8s)(s²−1) − (s+1)².

For 1 ≤ s ≤ 7/6, R is increasing and R(7/6)<0. The bracket preceding
s²−1 is increasing and at least 21/2, so the derivative exceeds
21s−2(s+1). For s ≥ 7/6 it suffices to show

    G(s) = 4p² s²(s+3)(s³+s²−4s+4) − R(s)² > 0.

[check_010b.py](check_010b.py) verifies this in rational arithmetic.
It verifies the coefficients of 64G(1+t) by interpolation at eleven
integers. For t between successive points 1/6, 1/2, 3/5, 2/3,
it substitutes t=(a+bz)/(1+z) for each pair of endpoints a,b.
All coefficients after multiplying by (1+z)¹⁰ are positive.
For t ≥ 2/3 a translation suffices. Limits handle collapsed rays.

## Sharpness

At fixed x we can let B approach u=1, v=x in 001's coordinates,
so D(B) tends to zero and w₀+w₂ tends to x. Take A symmetric.
The coefficient of D(A) is at most (1−x)/H(x), tending to 4 as x→1.

With coefficient 4, take s=319/200 and q=257/100 on B, with A again
symmetric. Then (1−4H(x))/D−z₀−z₂ = 11165185853/3076701200 < 3.629.
The two rings can be positioned together by matching their shared
ordered pair of lines, which have the same angle. The common middle
ray is their unique normal. If an accidental coincidence occurs, varying
one parameter and taking limits gives the same bound.

## How to generalise

For a fixed diagonal, every affine expression on the five ring diagonals
is a ratio of two quadratics in q, with denominator positive for q>0.
Thus minimising it at fixed p needs at most a quadratic equation and the
two limits. For a family of rings sharing just the same diagonal and its
middle vertex, and a linear objective on their ring entries, do those
minimisations independently and add. Only the common p>0 remains to
optimise. With additional cross-edges this relaxation still gives valid
lower bounds.
