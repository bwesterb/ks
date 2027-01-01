# A discriminant for the one-arrow type

**Hand proof.** This replaces the bounded check of
[064zm2](064zm2-two-negative-ratios.md) in type 17.
It suffices to read 064zm2 through the statement of
inequality (3). Keep the notation there, including

    K = k² = 1−p²,       c = q/r,       G = r J,       d = u/J,
    P = p+d,             W = 1−p c−c G(1+d c),
    J² = G W/P,          r/J = P/W,

    X = 1+2p d+d²,       Y = p+2d+p d²,       U = 1+p d−p d² P.

In particular 0 < c < p < 1, W > 0, G > p, 0 < d < 1.
We prove

    (p−c)(X P+d Y G W) < [K W+P G(1−p c)][U+K d² G W/P].        (1)

All decimals below stand for exact rationals.

## 1. The AD test forces p < 1/2

By 064zm2 (1), with the original r,q,

    (G−p) M₀ (1−q J) ≥ m₀ K(q+J)²,
    M₀ = K+(r−p q)²/(1+q²),      m₀ = (p+r q)/(1+q²).

Put l = (J+q)/(1−q J). This gives

    [(r−p q)l−(p+r q)] M₀ ≥ (p+r q) K l².

The discriminant condition is

    (r−p q)² [1+(r−p q)²/(K(1+q²))] ≥ 4(p+r q)².               (2)

Recall R,S of [064zm](064zm-one-arrow-on-a-conic.md), so

    r = S−p R,      q = p S−R,       0 < R < p S,
    4p R S ≤ 1.

The last bound follows from S = r+F₀, p R = F₀ and
4F₀(r+F₀) ≤ 1 by the discriminant of F₀(1+t²) = t−r.

For fixed p,S increase R to min(p S, 1/(4p S)).
This preserves (2), since r−p q = K S stays fixed
while r,q decrease and stay nonnegative. If 2p S < 1
we now have q = 0 and can increase S to 1/(2p)
along R = p S, preserving (2) again. Thus in checking
this necessary inequality we may use

    z = (2p S)² ≥ 1,        R = 1/(4p S),
    q = (z−1)/(2√z),        r = (z−p²)/(2p√z).

After substitution (2) becomes

    K² z³[1+K z²/(p²(z+1)²)] ≥ [z²+(3p²−1)z+p²]².

For p ≥ 1/2 the left side is largest and the right
side smallest at 1/2. There, after multiplication by
16(z+1)² and writing x = z−1, the right minus left is

    1+9x+69x²+163x³+171x⁴+84x⁵+16x⁶ > 0.

This proves p < 1/2.

## 2. Two more bounds

After exchanging D,E the positive ratios in 064zm §2
are 1/u and 1/J. Use the exact comparison there,
before relaxing it to d³ < p. Failure requires

    K d² J² ≤ Z = p/d+p²−d²−p d.                                 (3)

Indeed multiply the required nonpositive quantity
K+j²+pij−pi³/j−p²i² there by u². Since Z increases
in p and decreases in d for 0 < d < 1, we have
d < 3/4 by substitution at p = 1/2, d = 3/4.
In particular U > 1 since d P < 1.

Write g = G/p > 1. The original AD inequality also
gives

    g−1 ≥ K G W²/[P(K W+P G)].                                 (4)

Use M₀ ≤ K+r², m₀ ≥ p, (q+J)² ≥ J² and
1−q J < 1, then substitute J² = G W/P and r² = G P/W.

## 3. Comparing two ratios

We seek the strict inequality

    [K W+P G(1−p c)]/[P(p−c)] > φ(J²),
    φ(x) = (X+d Y x)/(U+K d² x).

It is equivalent to (1). The left side equals

    [K(1−p c)/(p−c)+G(1+d(1−p c−K c²)/(p−c))]/P.

This is at least g+K/(p P)+1.8 c. Indeed the derivative
of the first term including division by P is
K²/[P(p−c)²] ≥ 1.8, and the second term is increasing
since the derivative of its last quotient has numerator
K(1−2p c+c²) > 0.

On the other side φ is increasing by

    Y U−K d X = (1−d²)P(1+p d)².

Since W ≤ 1 we have J² ≤ g p/P. Also

    ∂φ(g p/P)/∂g = p d(1−d²)(1+p d)²/(U+K d² g p/P)² < 0.4,

using d(1−d²) ≤ 2/(3√3) < 0.4, U > 1 and
1+p d < 11/8. Thus failure of (1) requires

    1.8 c + 0.6(g−1) ≤ −B(p,d),
    B(p,d) = 1+K/(p P)−φ(p/P).                                 (5)

### Monotonicity

B decreases with either p or d. Indeed φ(p/P)
is a ratio of polynomials with positive denominator.
In increasing powers of d the two coefficient lists are

    p,     1+3p²,       5p,          1+p²,     0
    p,     1+p²,        2p K,        −2p²,     −p.

In increasing powers of p they are

    d+d³,        1+5d²,          3d+d³,     0
    d,           1+2d²−d⁴,       d−2d³,     −2d².

In either display, writing A and B₁ for the first and
second lists, Aᵢ B₁ⱼ ≥ Aⱼ B₁ᵢ for i > j, so the ratio
is increasing by differentiation. To check the second
display, the second ratio (1+5d²)/(1+2d²−d⁴)
is between 1+d² and 3. The next is greater than 3
when its denominator is positive.

## 4. Two refinements

These bounds follow by substitution into B.

| p | d | Lower bound for B |
|---:|---:|---:|
| 0.46 | 0.75 | 0.01 |
| 0.50 | 0.68 | 0.01 |
| 0.50 | 0.75 | −0.32 |
| 0.50 | 0.71 | −0.13 |
| 0.50 | 0.70 | −0.08 |

By (5) and monotonicity we must have p > 0.46
and d > 0.68. The third row gives c < 0.18 and
g < 1.6. Thus G < 0.8 and W > 0.74. If d ≥ 0.71,
we contradict (3) since

    K d² J² > 0.75 · 0.71² · 0.46 · 0.74/1.25 > Z(0.50,0.71),

where Z(p,d) is as in (3).

Now d < 0.71. The fourth row gives c < 0.075,
g < 1.25, so G < 0.625 and W > 0.91. If d ≥ 0.70
we again contradict (3) since

    K d² J² > 0.75 · 0.70² · 0.46 · 0.91/1.21 > Z(0.50,0.70).

Hence d < 0.70 and the last row gives g−1 < 2/15.
But (4) is increasing in K,G,W and decreasing in P,
so

    g−1 > 0.75 · 0.46 · 0.91²/[1.20(0.75 · 0.91+1.20 · 0.46)]
        > 2/15.

This proves (1), so the three intervals of 064zm2 §2
suffice and the hand proof is complete.
