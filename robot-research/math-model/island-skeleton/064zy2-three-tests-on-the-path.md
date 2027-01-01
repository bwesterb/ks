# Three tests for the last positive case on the path

This finishes [064zy1](064zy1-positive-parameter-on-the-path.md)
with an exact check on 518 boxes. In the notation of
[064zy](064zy-the-path-with-different-interiors.md), assume

    T > 0,       Δ > 0,       n ≥ u V.

Thus n > u. Put

    λ = l/b = n+T J/Δ,      h = n+R λ,       Q = W+R M λ²,
    x = h−M n = R T J/Δ,    G = M n−w,       e = 1+w n.

These parameters except possibly e are positive.
Here D = (x/b,h,1) and Q is its squared length.

## 1. Two necessary inequalities

### Dropping B,C,D

Keep A,E and f_C. It suffices that

    B₀ = (M n−u)Q−M λ(1+n u) > 0.                              (1)

To see this apply [064zu](064zu-unequal-intervals.md)
in the order B,C,D after interchanging the last two
coordinates. Its parameters become

    n₀ = b,       t₀ = x/(b h),       h₀ = 1/h,
    V₀ = M,       1/q₀ = 1/(M n).

In particular n₀ t₀ = x/h < 1. Slopes in these
coordinates are the original y coordinate divided by
the original z coordinate. The B,C lists start with
0, −1/(M n), and the following entries.

| Prescription | B | C |
|:---|---:|---:|
| A | u | w/M |
| E | 0 | −1/(M n) |
| f_C | −1/a | −1/a |

We show that every entry, including returns from D, is
strictly above −1/u and at most u, u/M respectively.
This gives all four endpoint products of 064zu. For
the table use a > u and 1+u w = Δ > 0.

Write c = G/J as in AD. The projection of A to D
is a positive multiple of

    c L A−Z(0,1,−u).

It returns the slopes

    (L u c−Z)/(L c+Z u),       (L w c−Z)/[M(L c+Z u)].

The first is in (−1/u,u) and the second is between
−1/u and w/M since M+u w > 0 and Δ > 0.

Put δ = λ/Q. The projection of E to D is

    E−b δ D,

with last coordinate b(n−δ) > 0 by (1). Its
returns are

    −h δ/(n−δ),       −(1+M n δ)/[M(n−δ)].

The second is greater than −1/u by (1) and smaller
than the first since R M λ δ < 1. Both are negative.

The projections at D of A,E have positive mutual
product, by taking the product of c L A−Z(0,1,−u)
with E. The projection of f_C already comes from C.
Thus (1) proves the stated test.

### Dropping C,D

Use CD of 064zy, where s = 1/(R M λ) > 0.
As in 064zy1 §3, α_A < α_F < α_B and
n α_A > −P whenever w < 0. Here α_A = −e/G.
In the second column β_A > α_A and

    β_B−β_A = W[1+M(n−u)s]/G > 0.

Thus the only further comparison needed for w < 0 is

    (P+R W s²)G > e(n+W s).

Since P G−n e = −P w W, this is equivalent to

    C₀ = G−M λ(1+w h) > 0.                                      (2)

If w ≥ 0 then C₀ < 0 directly. Consequently we may
assume B₀ ≤ 0 and C₀ ≤ 0.

## 2. A sufficient condition for AD

Put

    A₀ = Δ−R n g,
    D₀ = q[Δ(1+L c²/Z)+R β_E],

where β_E is the second entry of E in AD. We claim
that **A₀ > 0 and D₀ > 0 suffice**.

Indeed A₀ > 0 implies q > 0. Now α_C = Z/Δ > 1
is largest over both columns. The smallest entry of
the first column is α_E, and in the second β_E is
strictly below α_E and below β_B = −T c, by the
alternative formula in 064zy. The two comparisons
against α_C are exactly the stated inequalities,
using Δ q−R n u Z = L A₀.

## 3. Bounded variables

Use the following four positive variables.

    d = 1/M,       v = u/n,       y = M n/h,       t = h²/(1+u h).

The first three are strictly below one. Set

    K = 1−d,       m = d v,        X₁ = 1−y,       k = 1−m y,
    N = 1−d y,     p = 1−m y t,
    Y = 1−m y X₁ t,       L₁ = 1−m y k t.

Useful identities are

    p = 1/(1+u h),       Y = p J,       L₁ = p L,
    u = m y h,           n = d y h,     x = X₁ h,    M λ = h N/K,
    c = (h−u)p,          R T = x L₁,    Δ = L Y.

In particular 0 < p ≤ Y,L₁ ≤ 1.

### The inequalities

Define the following four polynomials, each nonpositive
in the remaining case.

    B = y(1−m)[K p+(1−2d y+d y²)t]−N(1−m y N t)
    C = t X₁ k N p−Y(N−K k p)
    H = m(p+d K y² t)−d p
    F = 4 d X₁ t L₁(d X₁ L₁+m y K)−K² p.

The first two are B₀,C₀ each multiplied by K p/h.
For C one may use 1+w h = J−x(h−u)p. The other
two inequalities express u V ≤ n and 4g T ≤ 1.

Use also

    A = L₁ Y−y t(K m y+d X₁ L₁)
    D = (Y−t X₁ k p−y N t)(K+d t X₁² L₁)
        +Y(1−d y X₁ t)k² t K p.

Here A = p A₀, and D = (K+d t X₁² L₁)D₀/L².
To check the latter, use q = L(1−n x p) and substitute
the AD formula for q β_E. This gives

    (q Δ+R q β_E)/L² = p J−p² x(h−u)−R n M λ p
                      = Y−t X₁ k p−y N t,
    L c²/Z = k² t K p/(K+d t X₁² L₁).

The symbols A,B,C,D,F in this calculation denote only
polynomials.

### Why t < 4

If d X₁ ≥ K/2, the two positive terms of F give

    m y t ≤ K/(4d X₁) ≤ 1/2,       t ≤ p/L₁² ≤ 1/p ≤ 2,

since L₁ ≥ p. Thus take d X₁ < K/2. From B ≤ 0
and K+d X₁² ≥ N² we get

    t y N ≤ 1,       t y(1−m) ≤ N/K < 3/2.

If d ≥ 2/3 then y > 3/4 and the last bound together
with t y m < 1 gives t < 4. For d < 2/3 and y ≥ 1/3,
we have y N ≥ 7/27 by concavity in y, again sufficient.
Finally if y < 1/3 then d X₁ < K/2 gives d < 3/7,
so N,k > 6/7 and m y t < 1/2. By C ≤ 0 we have
t X₁ k p ≤ Y ≤ 1, hence t < 7/2.

## 4. Exact coefficient check

The remaining implication is purely polynomial.

    0 < d,v,y,t/4 < 1     and     B,C,H,F ≤ 0
    imply     A > 0 and D > 0.

Run [path_tests.py](path_tests.py) with standard Python.

    python3 path_tests.py
    518 boxes, maximum depth 25
    {'AD': 110, 'B': 124, 'C': 97, 'F': 138, 'H': 49}

The script uses integers only. It substitutes a/(1+a)
independently for each of the four variables d,v,y,t/4
and clears positive denominators. A polynomial with
nonnegative coefficients and at least one positive
coefficient is strictly positive on the whole open box.
The script stops on a box when it proves one of B,C,H,F
positive or both A,D positive.

To subdivide one coordinate a in (0,∞) it substitutes

    33b/(65+32b),       (32+65b)/33,         b > 0,

clearing the denominators to the stored degree. These
ranges overlap, so the open boxes cover the original,
including every internal division point. The coefficient
formulas in the script are just binomial expansion.
The script raises an exception on an unresolved box.
This proves the implication and finishes the last case
of 064zy1.
