# Opposite signs on the two witnesses pointing to B

This finishes [064zw](064zw-the-same-blocker-and-different-interiors.md).
Take t > 0 and v = −r with r > 0. Thus

    n = 1+t²,      m = 1+r²,      μ = (w−t)(1+r w)/(1+w²),
    M = n m/μ,     z = d/e,       V = 1+M z,       W = 1+M/z,
    U = 1+M z/n,   G = 1+M/(z m),     F₀ = (1+t w)/(t−w).

Since μ > 0, either w > t or w < −1/r.

## 1. Two comparisons

Start with AD in 064zw §2. For z > t, we have
P = z m+r−t = m(z−t)+r(1+r t) > 0. Thus the only
possible negative entry is −F₀. If F₀ ≤ 0 this works.

If F₀ > 0, write w = −h. Then

    1/r < h < 1/t,         0 < F₀ = (1−t h)/(t+h) < 1/h < r.

Within the first column F₀(1+r t) < P, leaving
F₀ < z−t to check. The largest positive entry
of the second column is

    t+(V+t²)/(z−t) = (V+t z)/(z−t).

Since V > U, failure requires

    F₀(V+t z) ≥ V(z−t).                                       (1)

### CE

The CE table uses

    P′ = n/z+r−t,        Q′ = 1/z+r,        X = (w−r)/(1+r w).

It gives

| Ray | C | E |
|:---|---:|---:|
| B | 0 | −r |
| A | G(1+r t)/P′ | −r+(W+r²)/P′ |
| D | G/Q′ | −r+(W+r²)/Q′ |
| f_C | X | X |

Suppose P′ > r. In both applications below, X satisfies

    −r < X < W/r,

and if X < 0 we also have

    (−X)(1+r t) < P′.

Then CE works unless

    r G(1+r t) ≥ W P′.                                        (2)

Indeed the first column passes by Q′ > r and the
conditional comparison for X. The negative entries
are of magnitude at most r, and in the second column
all positive entries are strictly below W/r.

## 2. Positive F₀

In this case P′ > r and the tests at CE suffice.
Put

    z₀ = t+F₀ = n/(t+h),
    ε = max(0,1−z₀/z).

By (1), if ε > 0 then

    ε ≤ F₀ t/V < F₀ t/(M z₀)
      = (1−t h)t(t+h)(r h−1)/[m(1+h²)n²].

In particular

    ε < h²/(1+h²),      ε < (1−t h)/4.

Use t(t+h) < n and r/m < 1/r < h for the first,
then 4r h ≤ m(1+h²) for the second.
Thus P′ ≥ r+h−ε(t+h) > r, and

    X = (r+h)/(r h−1) > 0,        r X < W,

since z < z₀(1+h²).

To contradict (2), observe that G/W increases with z.
At z₀ we have

    G₀ = h(r+h)/(r h−1),
    W₀ = [r²(1+h²)+r h+h²]/(r h−1).

Consequently G/W ≤ G₀/[W₀(1−ε)]. Indeed if z > z₀
we have G ≤ G₀ and W ≥ W₀(1−ε). Also

    1 − r G₀(1+r t)/[W₀(r+h)]
      = [r²(1+h²−t h)+h²]/[r²(1+h²)+r h+h²]
      ≥ (2/3)(1−t h) > 2 ε

by 2r h ≤ r²+h². Hence r G(1+r t)/W < (1−ε)(r+h)
≤ P′, using t < r. This settles positive F₀.

## 3. Nonpositive F₀

Here z ≤ t by §1. Thus P′ ≥ r+1/t. For w > t,

    −r < X < 1/r,       −X < 1/t,

as required. For w = −h < −1/r,

    X = (r+h)/(r h−1) > 0,      r X < W,

since z ≤ t < (1+h²)n/(t+h). For the strict sign use
1+h²+t² h²−t h > 0. So if CE fails we have (2).
It follows that

    r t > 1,         z > n/(t m).                               (3)

Indeed G < W, so r(1+r t) > P′ ≥ r+1/t gives both bounds.

If t > r, use BD. Its first column has largest entry
1/t and least −r, since w > t or w < −1/r. All
positive entries in either column are at most 1/t.
We need only check

    r+z m < t V.

This follows from t M > m. Indeed t > 1 by (3),
and μ < r when w > t by r t > 1. When w = −h we
have μ < r(1+t/2) < t n, as needed.

Thus take r ≥ t. We record

    r M > m,      0 ≤ −F₀ < M+t,       P = z m+r−t > r+1/t.        (4)

For the first use μ < r n, immediate for w > t,
and for w = −h by (1+h²)n−h(h+t) > 0.
For the second, −F₀ < t if w < 0, while for w > t

    −F₀ = t+n/(w−t) < t+M

by m(1+w²) > 1+r w. The last bound is (3).

## 4. Dropping A,D,E

Prescribe B,C and f_A. Apply
[064zu](064zu-unequal-intervals.md) with centres in order
**D,A,E**, using the orthonormal directions

    D/√V,       −N/√(V+t²),        K/√[V(V+t²)],

where N,K are from 064zw §2. The parameters of 064zu are

    n₀ = d t/√(V+t²),       t₀ = √(V+t²)/(d t+V e),
    h₀ = (t e−d)√V/(d t+V e),        V₀ = V/U,
    1/q₀ = (t−z)/√V.

Here h₀ ≥ 0, with equality only at z = t. In that case
use the coplanar extension of 064zu.

### The two lists

Multiply all slopes by **−√V**, reversing the order of
the endpoints. In the first plane D this gives exactly
the β column of AD, in the second plane A the α column.
Use only B,C and f_A from that table. They give

| Ray | D | A |
|:---|---:|---:|
| B | t | 0 |
| C | t+(V+t²)/P | U(1+r t)/P |
| f_A | −F₀ | −F₀ |

Include 0 and t−z in both lists. The projection of f_A
to E already comes from A. For B,C their projections to E
have positive products with N. Indeed the projected
vectors are positive multiples of

    (e,0,−1),        (e,−W/r,−1)

respectively. They have positive mutual product. Their
images back at D,A give the following further entries,
by applying the same transverse ratios as before.

| Source | D | A |
|:---|---:|---:|
| B via E | (M t−V)/(M+t) | −U/(M+t) |
| C via E | [r(M t−V)+t W]/[r(M+t)+W] | U(t W−r)/[r(M+t)+W] |

### Bounds

The first table is nonnegative. Put H = M+t.
All entries of both tables are **strictly below H**.
For f_A use (4). For the first table at C we have

    U(1+r t)/P < U t < H,
    t+(V+t²)/P ≤ t+(n+M z)/(z m) < 2t+M/m < H.

For these use z ≤ t, P > r+1/t, P ≥ z m, and (3).
The first comparison in the second line may be equality
if r = t. The last strict inequality uses r ≥ t and
r M > m. For the second table its entries are bounded
above by t at D and U t at A.

The lower bounds are −1/H at D and −U/H at A. Indeed
M t−V ≥ −1 since z ≤ t, and each entry in the second
row of the second table exceeds the one above it.

Thus after returning to the slopes of 064zu the lower
endpoints are greater than −H/√V, and the upper endpoints
are at most

    1/(H√V) in D,         U/(H√V) in A.

The four endpoint products of 064zu are therefore
strictly below one, including the comparison within
A which carries factor V₀ = V/U. This verifies 064zu
and finishes the proof for type 16.
