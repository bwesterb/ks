# Ten out of thirty with seventy-four right angles

**Theorem, computer-assisted constants.** Among thirty distinct real
rays in dimension three, each in a basis of the family, there are
ten mutually nonorthogonal rays provided the family has at most
**74 perpendicular pairs**.

The case of at most 73 is [077](077-ten-on-thirty.md). Here take
exactly 74. For a uniform random pole we construct an independent
set of expected size greater than **9.000179**. Whether such a set
can hit all the bases is a separate question.

The main change from 077 is to give each angle its own price.
One price works at every occurrence of the angle, no matter what
is at the other end of the edge. This makes it possible to use the
angle sum around a ray, keep track of the bases through it, and
charge the number of neighbour pairs locally. The check involves
lists around just **one** ray at a time.

## 1. The deficit in the first average

A winner beats all its perpendicular neighbours in absolute inner
product with the pole. As in 077 §1 the winning probability at x is

    1 − Σ f(t),     f(t) = (2/π) asin(sin(t/2)/√2),

where t ranges over the angular gaps between consecutive neighbours
in the projective circle normal to x. At each x choose one basis
through x. Its two other members split the circle into two halves
of length 90°. Angles in derivatives are in radians. Put

    G(k) = k f(π/(2k)),        Δ = G(3)−G(2).

For a half with k gaps we have

    Σ f(t) ≤ G(k) ≤ G(2) + (k−2) Δ

by concavity and integrality. There are 60 halves and 148 gaps.
Using the affine bound gives a first expectation of at least

    30 − 32 G(2) − 28 G(3) = 9 − ε,     ε < 0.006614264.

Use **millionths** for the rest of the accounting. We will recover
at least 6794, counting both slack and additions to the winners.

One half of length k = 1 already gives this much slack. Each gap
above three in a half gives at least the slack at k = 4 by
concavity. Four such excess gaps suffice. In a half with k = 2,
one gap at most 10° gives enough by itself, using

    G(2) − f(10°) − f(80°).

Hence use k ≥ 2, at most three excess gaps in total and both
gaps above 10° whenever k = 2.

Label both gaps in a half with k = 2 **long**, with target g = 45°.
Label all gaps in any other half **short**, with target g = 30°.
In either case credit each gap t with

    P(t,g) = f(g) + (t−g) f′(g) − f(t)

in probability units. This gives the entire slack for k = 2,3.
For k ≥ 4 we can also credit **1245 millionths per excess gap**,
since the additional amount per gap is Δ − f(30°) + (π/6)f′(30°).

## 2. A two-variable bound and two one-variable prices

At a perpendicular pair xy compare either of the gaps at y on the
circle normal to x with either gap at x on the circle normal to y.
Use only comparisons of a long A at x with a short B at y, naming
the ends accordingly. Let A′ be the other gap at y on x's circle.
If A′ < 10° skip this comparison. We keep its accounting below.

As in [077 §2](077-ten-on-thirty.md) orient the axes and write

    p ∼ x + (1+h)y + t z.

Here z is the common normal. Both gaps go towards z. Take angles
b ≥ B and a ≤ min(A,2B,67.5°), with 18° ≤ b < a. Use the region

    0 < h < D,        W + h csc b < t < U − h cot a,
    W = tan(b/2),     U = tan(a/2),
    D = sec(10°) − 1 + W tan(10°).

We may add x to the winners. Indeed y alone beats x among its
neighbours. In the direction of A the next neighbour loses to x
by the upper bound on t, first at a and then at A. On the other
side the new cutoff gives

    −1 < (1+h)cos A′ − t sin A′ < 1

since A′ ≥ 10°, t > W and t < 1. These two neighbours bound the
remaining arc. The neighbour w of y across B beats y by the lower
bound on t, first at b and then at B since atan t < a/2 ≤ B.
Thus y is no winner. The simultaneous-addition argument of 077
applies unchanged. If y were itself added, w would be its sole
stronger neighbour. The gap facing the projection at w would be
the short gap B, whereas adding y requires a long gap there.
The unique stronger neighbour and signs determine the comparison
for each added ray.

The following estimate prices one region. Set

    d = (U−W)/(cot a+csc b),     m = U−d cot a,
    J = 2 + 2d/3 + d²/6 + (U²+W²+m²+UW+Um+Wm)/6.

Before clipping at D the triangle has vertices (0,W), (0,U),
(d,m) in the (h,t) chart. J is the uniform planar mean of
1+(1+h)²+t². By Jensen applied to the spherical density, and
subtracting an upper bound on the clipped mass, the probability
is at least

    (U−W)d/(4π) · [ J^(−3/2)
        − (1−D/d)₊² (2+2D+W²)^(−3/2) ].                       (1)

Indeed the discarded corner is a similar triangle of linear scale
(1−D/d)₊ and the squared norm there is at least 2+2D+W².

Divide [0°,90°] into 900 closed bins of width one tenth of a degree,
indexed from zero. For A in bin i, B in bin j use

    a = min(i,2j,675)/10 degrees,     b = max(j+1,180)/10 degrees.

Let Hᵢⱼ be (1) rounded down with a floor at zero, using zero also
when a ≤ b. Choose a vector sⱼ and form

    uᵢ = minⱼ(Hᵢⱼ − sⱼ),     vⱼ = minᵢ(Hᵢⱼ − uᵢ).

This gives uᵢ+vⱼ ≤ Hᵢⱼ. Credit the two gaps separately with uᵢ
and vⱼ for this comparison. For skipped comparisons replace uᵢ
by −max v, keeping vⱼ unchanged. The two credits then sum to at
most zero. A gap participates in at most four comparisons.

The choice of s only affects efficiency of the bound. The exact
values are given by the seed in [seventy_four.py](seventy_four.py).
They approximate a line of slope −16 millionths per degree near
30°. The script stores prices in billionths, including the minimum
of P on each bin, taken at the endpoint nearest the target.

## 3. Transferring credit along edges and bases

Let R(x) be the credit accumulated at x by §§1–2, in millionths.
Use the following three classes, also coded by minimum degree.

| Class | Code | Sizes of the two halves |
|---|---:|---|
| A | 4 | 2,2 |
| B | 5 | 2,b with b ≥ 3 |
| C | 6 | a,b with b ≥ a ≥ 3 |

Write e(x) for the degree minus this code. It counts the excess
gaps at x. At a neighbour's position on the circle around x call
the two incident labels LL, LS or SS. This gives five possible
types for the x end of an edge, in order

    A-LL, B-LL, B-LS, B-SS, C-SS.

The LS positions are precisely the two ends of the chosen diameter
in class B. Thus an LS end requires that the edge belong to a basis.

The following transfers sum to zero. Their integer coefficients
are a certificate found by linear programming. Verification needs
only the local inequalities below.

* For each edge subtract from R(x) the entry in the row of its
  x type and column of its other type in a skew-symmetric matrix.
  With the five types in the given order, the upper triangles in
  row order, excluding the diagonal, are

      outside a basis       0   0 473 590     0 388 567     0   0   233
      in a basis           73 430 431 552   371 288 583     0 322   321

* For each geometric basis of class multiset L subtract at x

      c · (3 [x has class A] − multiplicity of A in L)

  with c = −116, 15, −95, 96 for AAB, AAC, ABB, ACC respectively.
  For BCC use class B instead of A and c = 30. Use zero elsewhere.

Finally add 58 at x for every **ordered** pair of distinct
neighbours of x whose first member is C and second is B or C.
Also add 58 for every edge from x to C outside any basis if
x itself is B or C. If b,c count the B,C vertices, the total
addition is at most

    58 c(b+c−1).                                               (2)

Two distinct rays have at most one common perpendicular. A pair
outside any basis but joined by an edge has none in the family.
The edge rule counts the reverse orientation of such a pair.

Call the adjusted credit R′. The local inequality is

    R′(x) ≥ 1000 e(x) + { −8 for A, 312 for B, 1529 for C }.   (3)


## 4. Checking (3)

Here are the details to reproduce the local check. Run

    python3 -B seventy_four.py

in this folder with assertions enabled. It uses only Python's
standard library and [fixed-point enclosures](../enclosures.py).
All comparisons for the certificate use integers.

Fix the two half lengths a,b in numbers of gaps. Start the cyclic
list of neighbours at position 0, with the other chosen mate at a.
List all additional mate pairs in this circle. Each joins the
interior of the first half to the interior of the second, preserving
order since the map is rotation by 90°. For lengths 2,3 and a
second pair use reflection to take it as (1,3).

For each position assign any of the five types at the **far** end,
requiring LS only at paired positions. With r pairs on the circle
keep only assignments with sum of neighbour codes at most 29+2r.
Indeed

    Σ_{y perpendicular to x} deg(y) ≤ 29+2r.

The second neighbours via distinct y are disjoint by uniqueness
of the common perpendicular. They meet the immediate neighbours
in precisely the 2r paired positions. This proves the bound.

For an actual gap the number of different-label comparisons at
one endpoint is the number of short labels at the far end if
the gap is long, or the number of long labels there if short.
Sum the two endpoint counts. This determines all the coefficients
of u,v before the skipped comparisons. The following minimisations
give lower bounds for the local total.

* For a long half its two bin indices can always be chosen to
  sum to 899. For a three-gap short half their sum can be taken
  in {897,898,899}. For longer short halves simply minimise
  separately over each gap and keep the 1245 per excess gap.
* In class B also allow either or both short gaps adjacent to the
  long half to be below 10°. Restrict any so designated to the
  first 100 bins. At that endpoint of the long half replace all
  its u credits as in §2. These are the only possible skips.
  In the unrestricted case include all bins for the ordinary
  credit. Taking the minimum includes the correct designation.
* For lengths 2,3 with the additional pair (1,3), write tᵢ for
  the gap after position i. Then t₀ = t₂ and t₃+t₄ = t₁.
  Use the same bin for t₀,t₂, complementary to that of t₁.
  If t₁ is in bin j we can take the bin sum for t₃,t₄ to be
  j or j−1. For example take floors for these two and t₁ and
  choose the complementary bin at t₀,t₂. The bins are closed
  so exact grid values cause no exception.

The script computes the two-gap minima by bin sum and combines
them with the remaining gap. The following are the results after
the transfers and pair credits. Values in the last column are
lower bounds **in millionths** on R′ itself, before subtracting
1000 e(x).

| a,b | Local lists | Minimum |
|---|---:|---:|
| 2,2 | 1,025 | −7.314 |
| 2,3 | 4,100 | 312.308 |
| 2,4 | 34,830 | 1330.043 |
| 2,5 | 32,079 | 2664.489 |
| 2,6 | 105 | 4198.402 |
| 3,3 | 60,325 | 1529.136 |
| 3,4 | 163,290 | 2781.836 |
| 3,5 | 9,456 | 4219.903 |
| 3,6 | 0 | impossible |
| 4,4 | 44,968 | 4034.536 |
| 4,5 | 108 | 5472.603 |

This proves (3). No choice of a second neighbourhood, graph
isomorphism test or feasibility test for real coordinates enters.

## 5. Summing

Let a,b,c now be the class counts. Put e = Σ e(x). Counting
vertices and degrees gives

    a = 2+c+e,      b = 28−2c−e,      0 ≤ e ≤ 3.

By (2) and (3) the total credit before transfers is at least

    −8a + 312b + 1529c + 1000e − 58c(b+c−1).

Its minimum for nonnegative integer counts is **6794**, at
a,b,c = 8,16,6 with e = 0. This pays the deficit of §1 with
more than 179 millionths to spare. The independent set therefore
has at least ten members for some pole.
