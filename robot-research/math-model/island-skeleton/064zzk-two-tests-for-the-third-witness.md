# Two tests for the third witness

**Hand proof.** This replaces the 1,683-box calculation in
[064zk](064zk-the-third-witness-uses-both.md), type 4.
Use that note through the A,B,E test in §7. Here we finish
the case of small λ with y positive, for the entire range
K > 3. Then continue with §9 there.

The idea is to choose between A,C,E and B,C,D according
to the parameter t of the first axis. Together they need only
two simple inequalities. When either inequality in the
A,B,E test fails, both new inequalities hold.

## 1. Notation and bounds

Recall the five independent rays meeting all required
bases except F. In the case at hand they are

    A = (1,0,0),    B = (1,b,0),     C = (1,0,c),
    D = (1,b,cV),   E = (1,−bp,cy).

The axes of F perpendicular to A,B are respectively

    f_A = (0,t,1),     f_B = (1,−1/b,t/b),     t+1/t = bc.

Use

    B₀ = b²,      H = 1+B₀,      K = c²,        J = 1+K,
    w = b/c,      λ = B₀/K,      Λ = Jλ,        L = 1−V,
    u = KV,       h = 1+u,       N = H+uV,      δ = 1−B₀p,
    j = B₀/H,     m = 1−j,       q = j/u,
    r = (1+Ky)/(1−y),      p = L(1−y)/Λ.

Here b,c,t > 0, K > 3, B₀ K ≥ 4, 0 < y < V < 1 and
0 < δ < 1. From 064zk §7, including (7), we can assume

    B₀ ≤ u(1−jV),        H y/(1+p) ≤ B₀/u,
    L r² + LK(1+L²/Λ) ≤ h r,                                     (1)
    (u+V)(1+m uV)/[h(1−(m−q)V)] ≤ r ≤ u(1+jV)/[V(u−j)].

In particular B₀ < u and q < m. We also have

    u > 4/3,        K < 2u²,        B₀/u < B₀ N/(H+u).              (2)

Indeed, for K ≥ 18/5 use the discriminant in (1). Writing
s = √K > 17/9 gives

    u/s ≥ (2s−1)/(s+2) > 5/7.

For K < 18/5 we have B₀ > 10/9, j > 10/19, hence

    u(1−25u/171) > 10/9.

Its left side increases up to u = 27/20 and is still
too small there. This proves the first two bounds in (2).
For the third use

    uN−H−u = u³/K + B₀(u−1)−1 > 0,

since u³+4u−4 > 2u² for u ≥ 4/3 by differentiation.

## 2. Two sufficient inequalities

Set

    ξ = L/Λ,      a = L/(r−1) = λp/y,
    M = [1+u(r−1−ξ)/(K+r²+Kξ)]/J.

We claim that the system admits a colouring if

    a < Λ,          M V < λ.                                     (3)

We apply [064zu](064zu-unequal-intervals.md) twice.
In each application retain the other two selections and
prescribe an axis of F freed by a dropped blocker. Write
the three centres in the order used in 064zu. In an
orthonormal frame their representatives have the form

    (1,0,0),      (1,0,n),      (t₀,h₀,1),       n t₀ < 1,

with positive n,t₀,h₀. Write W = 1+n². For each prescription
P take two numbers α,β such that the slopes of its first
two projections in 064zu are

    d α,       d β/W

for a common d > 0. Below, P_x,P_y,P_z always refer to
the original coordinates. Include the same numbers for P′, the
projection of P to the third plane. This is unnecessary for
the prescribed axis, which already belongs to the first
plane. Include zeros. The common normal of the last two
planes will occur as one of the P′ by CDE.

Check that the two remaining P′, normalised to positive
second coordinate, have positive product. For the two
lists check that products of α entries exceed −1/d² and
products involving β exceed −W/d². This gives exactly the
four comparisons in 064zu §2.

### When wt ≤ M, drop B,D,C

Prescribe A,E and f_B. Use frame directions

    B/√H,      (b,−1,0)/√H,       (0,0,1).

Here n = cV/√H, t₀ = 1/(c√H), h₀ = w/√H,
n t₀ = V/H and W = N/H. Take d = √H/w and use

    α = w P_z/(b P_x−P_y),
    β = w [P_z−cV(P_x+b P_y)/H]/(b P_x−P_y).

The second coordinates are positive. Substitution gives

| P | α | β |
|---|---:|---:|
| A | 0 | −V/H |
| E | y/(1+p) | (y−Vδ/H)/(1+p) |
| f_B | wt/H | wt/H |
| A′ | −1/K | −1/K−V/H |
| E′ | −λ/(H−V) | −λN/[H(H−V)] |

Here E′ lies in the D plane by CDE and A′·E′ = K(1−y)/J > 0.
The column minima are on A′ since H−V > B₀ and V² < V.
Both maxima are at most R/H for

    R = max(H y/(1+p), wt) ≤ B₀/u < B₀ N/(H+u)

by (1)–(3). Since N < H+u, this implies both required bounds

    R/(KH) < λ/H,       (1/K+V/H) R/H < Wλ/H.

### When wt > M, drop A,E,C

Prescribe B,D and f_A. Put Z = B₀p²+Ky². Use frame directions

    A,       (0,cy,bp)/√Z,       (0,−bp,cy)/√Z.

Here n = √Z, t₀ = √Z/(Ky), h₀ = a/w and W = 1+Z. We have

    n t₀ = Z/(Ky) = y+p a < 1

by a < Λ and pΛ = L(1−y). Take d = 1/w. In variables
x = b P_x/P_y and z = w P_z/P_y the entries are

    α = φ(z) = (z−a)/(1+a z/λ),      β = α−Z x/[Ky(1+a z/λ)].

| P | x | z |
|---|---:|---:|
| B | 1 | 0 |
| D | 1 | V |
| f_A | 0 | w/t |
| B′ | K/J | −1/J |
| D′ | KL/J | −L/J |

The denominators and second coordinates are positive by
a < Λ. Here D′ lies in the E plane by CDE, and
B′·D′ = B₀+KL/J > 0.

Both column minima occur at B′. For α this follows from
monotonicity. For β compare B′ with D′ directly, and with
B by

    (1−a/Λ)[β(B)−β(B′)] = [1−Z/(Ky)]/J + (a/Λ)[a+Z/(Ky)] > 0.

The remaining entries are no smaller than β(B). At B′,

    α(B′) = φ(−1/J),        β(B′)/W = φ(−M)

by substitution. We have M > 1/J since ξ < r−1. Also
a M < λ by a/Λ = ξ/(r−1) and ξ u < K+r²+Kξ.

Both column maxima are bounded by max(0,φ(Q)), with
Q = max(V,w/t), since β ≤ α. Now M Q < λ by (3)
and wt > M. Consequently

    λ + φ(−M)φ(Q) = (1+a²/λ)(λ−M Q)/[(1−a M/λ)(1+a Q/λ)] > 0.

All the required products follow, proving (3).

## 3. If the A,B,E test fails

By (8) of 064zk at least one of the following must hold
or we already have a colouring.

    H L ≤ λ(r−1),                                                (4)
    (Λ+HL)r ≥ (B₀+V)h + K(HV−λ)(Λ+L²)/(λr).                      (5)

First we show a < Λ. For (4) use a ≤ λ/H.
For (5) eliminate h using the second line of (1). After
multiplying by r and cancelling Λ+L² this gives

    r² ≥ K[(B₀+V)L/Λ + u/j−1] > K u/B₀.                          (6)

Here we used u > 1. Also u/j−1 > u since B₀ < u.
Thus r > 2/B₀ by B₀ K ≥ 4, and r² > K u > 4 by (2).
Hence r−1 > 1/B₀ > ξ.

### A consequence of M V ≥ λ

Suppose now that M V ≥ λ. As K > 3 gives
K+r² > 6(r−1), we have M < (1+u/6)/J. Thus

    u/4 ≥ V/B₀ > (1+V/u)/(1+u/6).

The first inequality uses B₀ K ≥ 4. This forces u > 8/3.
Since V < 1 we also have

    B₀ < (1+u/6)/(1+1/u),        j < u(u+6)/(u²+12u+6) < g,
    g = 2u/(2u+5).

The last inequality uses 7u > 18.

Now (5) is impossible. Indeed (6) and the upper bound
on r in (1) would give

    1/(1+u/6) < V/B₀ < [(1+jV)/(u−j)]²
                        < [(1+g)/(u−g)]² < 4/u²,

contrary to u > 8/3.

It remains to consider (4). Combining it with the upper
bound on r gives

    (1−V)(1−2q) ≤ V q(j+q).

Since q < g/u = 2/(2u+5), we have

    4 q(j+q)+2q < 16(u+1)/(2u+5)² + 4/(2u+5) < 1,

using 4u²−4u−11 > 0. Thus V > 4/5.

But the two bounds on r in (1) require

    (u+V)(1+m uV)(u−j)V ≤ u(1+u)(1+jV)[1−(m−q)V].

On the left decrease V to 4/5 and increase j to g,
taking m = 1−g. On the right increase 1+jV to 1+g
and the bracket to 1−(1−g−g/u)·4/5. The left minus
right after these relaxations is still

    u(40u³+42u²−87u−85)/[25(2u+5)²] > 0

since u > 8/3. This contradiction proves M V < λ
and finishes the hand proof.
