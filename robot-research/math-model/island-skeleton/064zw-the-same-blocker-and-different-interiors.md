# Two witnesses pointing to the same blocker

**Hand theorem.** Type 16 of [064q](064q-witness-types.md)
is impossible. Suppose five pairwise nonorthogonal rays in
real dimension three meet all listed bases except F, with
all perpendicularities imposed. If A,B,C block different
axes, D,E block none, and we have the projected right angles

    ABD,    BDE,    CBE,

the system is colourable. As usual ABD means perpendicular
projections of B,D onto A⊥. No size bound is needed.

**Corollary.** In an uncolourable family as in 064q, draw an
arrow from A to B if ABD or ABE holds. Then **every indegree
is at most one**, even for projected right angles without
listed bases. Indeed if A,C both point to B with the same
interior, use [064zs](064zs-two-uses-of-the-same-pair.md).
Otherwise take ABD and CBE. A witness at B cannot use A,D
or C,E by strict descent in 064q. It cannot use A,C by
the exclusion of types 0 through 7. A use of A,E or C,D
gives [type 8](064zl-a-return-to-the-first-interior.md),
also impossible. The last choice D,E is type 16.

## 1. Parameters

Use BDE as in [064zs §1](064zs-two-uses-of-the-same-pair.md),
now choosing both d,e positive. Write

    B = (1,0,0),    D = (1,d,0),    E = (1,0,e),
    A = (1,a,a t),  C = (1,c v,c),
    n = 1+t²,       m = 1+v²,       a = d/n,    c = e/m.

Indeed on representatives with first coordinate one,
ABD means that the sum of squares of the last two
coordinates of A is d times the second coordinate.
Similarly CBE gives the formula at C. Neither t nor v
can vanish, by distinctness from D and E. Use axes

    f_B = (0,1,w),     f_A = (a(t−w),w,−1),     f_C = (c(1−v w),w,−1)

at B,A,C respectively. Here w is finite and nonzero by
interiority of D,E. The two outer axes are perpendicular, so

    μ = (t−w)(v w−1)/(1+w²) > 0,       M = d e = n m/μ.

In particular M ≥ √(n m) by Cauchy. Further put

    z = d/e,         V = 1+d² = 1+M z,      W = 1+e² = 1+M/z,
    U = 1+a d,       G = 1+c e.

The **interchange** of A,C and D,E swaps t,v and d,e
while replacing w,z by their reciprocals. Use this to
assume t > w when w < 0 and to assume t > 0 > v for
opposite signs. These choices agree when both apply.

## 2. Two tables

As in 064zs, write AD for the two-star test dropping A,D
and prescribing B,C,E and f_A. Thus all other bases are
already met. For AD put

    P = z m−t−v,      Q = z−t,        F₀ = (1+t w)/(t−w).

When P,Q are nonzero use common normal N = (d,−1,−t)
and transverse vectors J = (0,−t,1), K = (d t,−t,V).
The entries in the table are the ratios of the transverse
products to the normal products, with the first column
multiplied by U.

| Ray | α at A | β at D |
|:---|---:|---:|
| B | 0 | t |
| C | U(1−t v)/P | t+(V+t²)/P |
| E | U/Q | t+(V+t²)/Q |
| f_A | −F₀ | −F₀ |

Products must exceed −U within the first column and
−V otherwise. This uses [064m §2](064m-five-for-one-miss.md)
with the lengths and products of N,J,K. In particular
V+t² = n U.

For BD use common normal (0,0,1) and transverse vectors
(0,1,0),(−d,1,0). Products must exceed −1 within B
and −V otherwise.

| Ray | B | D |
|:---|---:|---:|
| A | 1/t | −t |
| C | v | v−z m |
| E | 0 | −z |
| f_B | 1/w | 1/w |

CE and BE use these tables after the interchange.

## 3. Both t,v positive

Here w > 0. First suppose t < w, so v < 1/w.
If z > (t+v)/m, then P > 0 and Q > 0 since
(t+v)/m > t. Thus AD works with nonnegative
columns. The interchanged test works if z < n/(t+v),
and these ranges overlap since

    n m−(t+v)² = (1−t v)² > 0.

### Both above the thresholds

We now have t > w, v > 1/w. Interchange to take z ≥ 1.
For BD the largest entry is v. Its products with −t and
−z pass since M ≥ √(n m). Thus unless BD works we have

    v > M/m = n/μ.

We will use

    v > 2√(1+w²),        v² > 2t.

Indeed v(v w−1) > n(1+w²)/(t−w). Use first
n/(t−w) > 4w, then n/(t−w) > t and 1+w² ≥ 2w.

### Dropping B,C,D

Prescribe A,E and f_B. Use
[064zu](064zu-unequal-intervals.md) with the three centres
in order **B,C,D**. Replace the last two coordinate
directions by

    (0,1,−v)/√m,     (0,v,1)/√m.

The parameters of 064zu, using subscript 0, become

    n₀ = c√m,      t₀ = √m/(d v),      h₀ = 1/v,
    V₀ = G,        q₀ = v−1/z.

Define

    L = (v+w)/(v w−1),       K₀ = max(1/q₀,L/G).

Then 1/q₀ < L since (1+v²)/(v+w) > 1 ≥ 1/z.
We use lower endpoints −L and −K₀ and **equal** upper
endpoints, chosen nonnegative and strictly below
1/(G K₀). This gives all the inequalities in 064zu.

In the B and C planes we have the slopes below. In
the C column the displayed entries are multiplied by G.

| Ray | B | G times slope in C |
|:---|---:|---:|
| A | −(t+v)/(t v−1) | (n/z−t−v)/(t v−1) |
| E | −1/v | 0 |
| f_B | −L | −L |

The lower bounds hold since t > w. For A in the second
column we check the displayed entry is less than
1/K₀ = min(q₀,G/L). The comparison with q₀ reduces to

    (t+v)/z < 1+v²,

true since v² > 2t and v > 2. For G/L use
G = 1+n/(z μ) and

    μ L < tv−1,

since (1+w²)(tv−1)−(t−w)(v+w) = (1+t w)(v w−1) > 0.

### Returning from D

At D the projections of A,E have **original** second
coordinate divided by last coordinate equal respectively
to −δ with δ = t/V, z/V. In both cases vδ < 1 since
M > max(tv,v) and z ≥ 1. In the new coordinates the
slope l and return to C have the forms

    l = (−1+vδ)/(v+δ),       G ψ(l) = [−1+(v+M)δ]/(v+δ).

Both exceed −1/v, and l < 0. The respective entries
on return to C, scaled by G, satisfy

    [t(v+M)−V]/(v V+t) < t/(v z) < min(q₀,G/L),
    (v z−1)/(v V+z) < 1/M < min(q₀,G/L).

For the first line use t/v < v/2 < q₀ and
μ L < t v < n v/t. For the second use q₀ > 1
and μ L < tv < n m.

Thus equal upper endpoints below 1/(G K₀) can cover
all the indicated slopes. The two projections to D
have negative second coordinates in the new frame
before rescaling and their product is

    1+a t e−U/V > 0.

The projection of f_B at D is already from the
B interval. This verifies 064zu.

## 4. Both t,v negative

Write t = −s, v = −r with s,r > 0. Thus
P = z m+s+r > Q = z+s. For AD the B,C,E rows have
the following bounds.

* In the second column the minimum is −s, and the
  maximum is

      −s+(V+s²)/Q = (V−s z)/Q < V/Q.

* In the first column the positive entries are at most
  U/Q. The only possible negative is U(1−s r)/P.

### Positive w

Interchange to assume s ≥ r. Then

    μ = (s+w)(1+r w)/(1+w²) > r.

Hence the possible negative in the first column exceeds
−s by

    s P − U(s r−1) = n+z m[s−(s r−1)/μ] > 0.

The common entry for f_A is (1−s w)/(s+w), between
−s and 1/s. Since Q > s, AD passes.

### Negative w

Put h = −w. Recall t > w, so s < h and r h > 1.
Now μ = (h−s)(r h−1)/(1+h²). The BE columns from §2 are

    B    −1/r,      −s,             0,       −h,
    E      r,       −s−n/z,        −1/z,     −h.

These are in order C,A,D,f_B. The largest entry is r.
Thus BE works if r h < W and r(s+n/z) < W.

It suffices for both to have z < M/(r h−1).
For the second comparison use

    M−r n > 0,
    (M−r n)(r h−1)−M(sr−1)
        = r n(h+r)²/(r h−1) > 0.

If sr ≤ 1 only the first line is needed. So assume

    z ≥ M/(r h−1) > n/(h−s).

The last strict sign uses (1+h²)m > (r h−1)².
Use AD. The common entry for f_A is −(1+s h)/(h−s),
of magnitude s+n/(h−s) < Q. Thus it remains to
check U(sr−1) < P Q. In fact

    P Q−U(sr−1) = z m[Q−(sr−1)/μ]+(s+r)z+n.

The bracket is positive, since

    [μ(s+M/(r h−1))−(s r−1)] (1+h²)(r h−1)
       = (h+r)[h r(h−s)+h s²+r s²+r+s] > 0.

This finishes both negative signs by the bounds at
the start of the section.

## 5. Opposite signs

See [064zw1](064zw1-two-uses-with-opposite-signs.md).
That proof ends with a second application of 064zu.
