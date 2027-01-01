# When the last two blockers have negative overlap

This is the case g < 0 in [the type 13 tables](064zzd2-tables-for-the-repeated-interior.md).
We retain their notation, so B·C = b g. We prove that the system
is colourable by hand.

Write

    d = −T,    e = −g = d−u,    m = −1/a,    r = −ρ = K e.

As in [064zz](064zz-the-cycle-forces-a-negative-product.md)
we have m > u, e = (m−u)/(1+m²), u < n < d < m,
d e ≤ 1/4, m e < 1 and q > V. Also

    δ > 1,       0 < H = U−u P e(1+1/m²) < U < Z,

since u e(1+1/m²) = u(m−u)/m² ≤ 1/4.

## 1. Two changes

In the C,E table all entries are nonnegative if s < 0.
Suppose s > 0. No entry exceeds Z since u n < U using
u r < 1/4. In column E, subtract the A entry from those of
B and D respectively. We obtain

    Z(U−u n)/U + u N Z/(U s),       n Z(q/s−u)/U.

Thus for s ≥ Q the smallest entry is −P e/s at D.
This passes since R P e/s ≤ K e u/q < 1.
For 0 < s < Q the minimum is at A in column E.
Testing it against Z shows failure requires

    Δ Z s² − R J d Z s + U J ≤ 0,

using U+R u n Z = Δ N. Hence

    s < R J d/Δ ≤ R q d,                                       (1)

as J = q+n u < q Δ.

Next use the B,D table. Here h = (m−n)/(1+m w)
is in (0,1/w). The test passes for

    s > s_D = V(1+w r)/(V w−r).

Indeed s_D−r = (V+r²)/(V w−r) > 1/w. Both E entries
are then negative and exceed −w and −V w respectively.
The largest positive entries in B,D are 1/n and h,
the entries −n,−r in D are also greater than −V w,
and the table gives the claim. Consequently

    s ≤ s_D < (1+w r)/(w−r) < q/(u+R n),                       (2)

using w r = R n e.

## 2. A bound for the larger slope

Put X = 1+d w and v = u/d in (0,1). We show

    s d < q Z/X.                                                 (3)

If R < 3(1−v), then R d² < 3 d e ≤ 3/4. Use (1)
and X = Z+u e < Z+1/4.

Otherwise n/d = (R+v)/(1+R) ≥ 3/4 and
R+v² ≥ 3(1−v)+v² ≥ 1. Since Z = 1+(R+v²)d²,

    X/Z = 1+v(1−v)d²/Z < 1+(1−v),
    (u+R n)/d ≥ v+9(1−v)/4 > 1+(1−v).

Now (2) gives (3) again.

As a result

    e(Q s+V) < X(Q−s).                                         (4)

Indeed the required upper bound on s is

    (X Q−e V)/(X+e Q) = (X q−u e V)/(u X+e q)
                       ≥ q Z/(d X),

since V < q < X and X−u e = Z.

## 3. Drop A,C,D

Keep B,E,f_A. Reflect both the first and last coordinates
so D = (1,0,b n), C = (b d,u,−1), B = (−1,b,0).
Use [064zzd1](064zzd1-three-stars-with-negative-product.md)
with G = C and parameters c = n, t = d, h = u there.
The interval sizes in that lemma are

    M₀ = e/X,       N₀ = max(m,(Q s+V)/(Q−s)).

We have M₀ N₀ < 1 by m e < 1 and (4), and N₀ ≥ m > n > u.

The slopes for B,E,f_A are

             A                       D
    B        0                       n/V
    E        (s+u)/(u(Q−s))          (s Q+V)/(V(Q−s))
    f_A      m                       m/V.

These fit since s < Q and q,V > 1. At C the projection
of B has slope −e/X, that of E is the common normal with
D, and f_A projects from the first interval. Thus there
is only one extra generator. The lemma fills all three
stars and proves the claim.
