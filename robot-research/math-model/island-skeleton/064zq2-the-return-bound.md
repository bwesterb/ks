# Bounding the coefficient of a return through E

This supplies the last scalar bound for
[064zq1 §2](064zq1-dropping-both-and-an-interior.md).
All parameters are real. Use the ACD row, in particular

    J > 0,    0 < d < p < 1,     k² = 1−p²,
    a = (p−d)/k²,       b = (1−pd)/k² > 1,      i = d J,
    η = a J,             y = s J,                 r,s > 0,
    k² S = r+ps,         R = s+pS,                4pRS ≤ 1.

**Lemma.** Under

    η = S(1+y)/(1+s²),        r(1+bJ²) ≤ η,       y(b+i²) ≤ η i,

we have **η < 1**.

## 1. Two necessary inequalities

Suppose η ≥ 1. Since 4p(s+pS)S ≤ 1,

    2p S ≤ √(1+s²)−s = 1/(√(1+s²)+s).

Also y ≤ η/(2√b) < η/2. Thus

    2p(1+s) < 1/η + y/η ≤ 3/2.                                 (1)

Using k² S = r+ps, the two upper bounds in the lemma
now give

    k² ≤ (1+y)[1/(1+bJ²)+p d/(b+i²)].                           (2)

If p ≥ 2/3, (1) gives p < 3/4 and s < 1/8.
But y > 1/3 since 1+y = η(1+s²)/S > 2p.
Thus J > 8/3. The right of (2) is at most

    (1+J/8)[1/(1+J²)+p/(2J)] < 12/73+3/16 < 7/16 < k²,

a contradiction.

## 2. A positive polynomial

Let p < 2/3. Since a+d = p b, we have

    1+y ≤ 1+d a J²/(b+i²) = b(1+p d J²)/(b+i²).

Substitution into (2) gives

    k²(b+i²)²(1+bJ²)
        ≤ b(1+p d J²)[b+i²+p d(1+bJ²)].                        (3)

Use nonnegative variables u = d/a, x = η²−1 and
z = 4−9p². Write

    h = (4−z)/9 = p²,       H = 1+u,       M = 1−h+u,      l = 1+x.

Then a = p/M, b = H/M, i² = u² l and J² = l M²/h.
Multiplying (3) by h M² puts the difference of the
left side and right side in the form

    (1−h)(H+u² l M)²(h+H l M)
         − h H(1+u l M)[H+u² l M+u(h+H l M)].

All coefficients in x,z,u are nonnegative and the
constant is positive. For checking the expansion, here
are the coefficients after multiplication by 9⁴.
The row j,m lists the coefficients of xʲ zᵐ uⁱ for
i = 0 through 8 in order.

    j m
    0 0     729  2592  2916  3204   9270  13252  12528   9720   3645
    0 1    1458  5265  9477 13554  14310  11462   7290   3159    729
    0 2       0   162   729  1188   1404   1095    567    243      0
    0 3       0     0     0    36     45     29     27      0      0
    0 4       0     0     0     0      0      1      0      0      0
    1 0    2025  6480  6858  9864  22324  30504  34506  29160  10935
    1 1     810  3321  9396 19251  25718  25449  19035   9477   2187
    1 2      81   405  1215  2376   3201   2745   1782    729      0
    1 3       0     0    27    99    110    105     81      0      0
    1 4       0     0     0     0      1      3      0      0      0
    2 0       0     0  1350  6660  13679  21252  31428  29160  10935
    2 1       0     0  1215  5697  11908  16512  16200   9477   2187
    2 2       0     0   324  1188   1947   2205   1863    729      0
    2 3       0     0    27    63     85    123     81      0      0
    2 4       0     0     0     0      2      3      0      0      0
    3 0       0     0     0     0    625   4000   9450   9720   3645
    3 1       0     0     0     0    500   2525   4455   3159    729
    3 2       0     0     0     0    150    555    648    243      0
    3 3       0     0     0     0     20     47     27      0      0
    3 4       0     0     0     0      1      1      0      0      0

This contradicts (3) and proves the lemma.
