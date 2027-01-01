# Two witnesses using the same blocker and interior

**Hand theorem.** Type 15 of [064q](064q-witness-types.md)
is impossible. Suppose five pairwise nonorthogonal rays in
real dimension three meet all listed bases except F, with
all perpendicularities imposed. If A,B,C block different
axes, D,E block none, and we have the projected right angles

    ABD,    BDE,    CBD,

the system is colourable. Here ABD says that B and D have
perpendicular projections to A⊥. As in 064q no witness
basis has to be listed for an angle used in this theorem.

**Corollary.** In an uncolourable family, fix a blocker B
and interior D. At most one other blocker sees B,D project
perpendicularly. Indeed suppose ABD and CBD. Choose a witness
at B. BAD and BCD are impossible by strict descent in 064q.
BAC is also excluded there. BAE and BCE give
[type 9](064zn-a-return-to-the-second-interior.md), after
exchanging A,C as needed and then A,B and D,E. The last
option BDE is excluded below.

## 1. Coordinates

By BDE choose orthonormal coordinates with

    B = (1,0,0),    D = (1,d,0),    E = (1,0,e),    d > 0.

The three first coordinates can be taken to be one since
B,D,E are pairwise nonorthogonal. Here e is nonzero and
may have either sign. Now ABD means A = (1,a,b) satisfies
a²+b² = d a, so a > 0. Likewise for C. Write

    A = (1,a,a t),    C = (1,c,c v),    a = d/(1+t²),    c = d/(1+v²).

Both t and v are nonzero since otherwise a blocker is D.
Write f_A,f_B,f_C for the respective axes of F. Since
D,E are interior, the last two coordinates of f_B are nonzero.
Thus we may use

    f_B = (0,1,w),     f_A = (a(t−w),w,−1),     f_C = (c(v−w),w,−1).

The last two axes are perpendicular, so (t−w)(w−v) > 0.
Interchanging A,C as needed we have

    v < w < t,       d² = (1+w²)(1+t²)(1+v²)/[(t−w)(w−v)].        (1)

If t,v have the same sign we can take 0 < v < w < t.
For opposite signs we may take e positive. These choices
use the reflection negating the last coordinate followed
by exchange of A,C.

### A two-star test

To drop C,D keep A,B,E and f_C. Use the test of
[064m §2](064m-five-for-one-miss.md). Put

    V = 1+d²,      G = 1+c d = (V+v²)/(1+v²),    H = (V+t v)/(t−v).

With common normal (d,−1,−v) and transverse directions
(0,−v,1) and (d v,−v,V), form the ratios of the transverse
products to the normal products. Multiply the first column
by G. For d ≠ v e this gives

| Ray | C | D |
|:---|---:|---:|
| B | 0 | v |
| A | G/t | H |
| E | G e/(d−v e) | (v d+V e)/(d−v e) |
| f_C | (1+v w)/(w−v) | same |

The thresholds for products are −G within C and −V
otherwise. This follows by the lengths and the inner
product of the two transverse vectors. We need all
products strictly above threshold. A useful comparison
from (1) is

    H−(1+v w)/(w−v)
        = (1+v²)(1+t w)²/[(t−v)(w−v)(t−w)] ≥ 0.               (2)

## 2. Like signs

Here 0 < v < w < t. If e < 0, drop B,E. The two
columns on A,C,D,f_B have entries

    B    t,       v,       0,       w,
    E    t−e/a,   v−e/c,   −e/d,    w.

Use common normal (0,1,0) and transverse vectors
(0,0,1),(−e,0,1). The columns are nonnegative.
If 0 < e < d/v use C,D. Both columns of §1 are
nonnegative.

Suppose e ≥ d/v. For B,D, on A,C,E,f_B we have

    B    1/t,    1/v,    0,       1/w,
    D    −t,     −v,     −d/e,    1/w.

Here the normal is (0,0,1), and the transverse vectors
are (0,1,0),(−d,1,0). All products involving D must
exceed −V. Since the largest entry is 1/v and least
is −t we can assume

    t/v ≥ V.

From (1), d² > 4(1+v²) and d² > 2t(1+v²), using
(1+w²)/(w−v) > 2. In particular v < 1/2.

### Dropping A,B,E

Prescribe C,D and f_B. Use
[064zt1](064zt1-two-slope-intervals.md) with the three
centres in order **B,A,E**. Replace the last two coordinate
directions by

    (0,−t,1)/m,       (0,1,t)/m,           m = √(1+t²).

The parameters of that lemma, with subscript 0, are

    b₀ = 1,      n₀ = a m,       V₀ = 1+a d,
    t₀ = m/(e t),       h₀ = 1/t,       q₀ = t−d/e ≥ t−v.

Use the bounds

    L = (1+t w)/(t−w),       U = v.

Here L > 1/q₀ and L U < 1. Indeed v < t/d², so

    v L < t(1+t w)(w−v)/[(1+w²)(1+t²)(1+v²)] < 1.

In B the prescribed slopes in order C,D,f_B are

    −(1+t v)/(t−v),     −1/t,     −L,

all in [−L,0]. In A they are −v/V₀, 0, −L/V₀. They fit since v < w < L.
The image of f_B at E is already from the B interval.

At E, in the original coordinates, the projections
of C and D have last coordinate divided by second
coordinate equal to −δ, with respective values

    δ = (e/c−v)/(1+e²),        δ = e/[d(1+e²)].

Both are positive and less than (1+v²)/(d e).
Thus tδ < 1 by the bounds on d above. The new
slopes and returns in the notation of 064zt1 are

    l = (−1+tδ)/(t+δ),       V₀ ψ(l) = [−1+(t+d e)δ]/(t+δ).

Both expressions exceed −1/t, and l < 0. For the other
endpoint,

    V₀ ψ(l) < v²/t + (1+v²)/(d e) < v

since v/t < 1/d², e ≥ d/v and d² > 4(1+v²).
Finally both projections have negative second coordinate
in the new chart before rescaling, with mutual product
c d+e(e−c v)/(1+e²) > 0. This verifies 064zt1.

## 3. Opposite signs

Now v = −r with r > 0, t > 0, e > 0. Write

    m = √(1+t²),        n = √(1+r²),      U = 1+a d.

Useful consequences of (1) are

    d² ≥ m n > r t,           d ≥ 2m n/(t+r).

Use t−w ≤ m√(1+w²) and r+w ≤ n√(1+w²) for the first,
then (t−w)(w+r) ≤ (t+r)²/4 for the second.

Return to the C,D test. The negative entries have
magnitude at most r. Indeed if the row for f_C is
negative, its magnitude is less than w < t and less
than r. Thus within C all products pass, by
e/(d+r e) < 1/r. All positive entries except possibly
G/t are strictly below V/r. This uses (2) and
0 < H = (V−tr)/(t+r) < V/r. Hence we can assume

    r G ≥ t V,        r > t,      a > c.

Now H < G/t, so

    −1/t < w < 1/r,

by the identity

    H−G/t = r(1+t²)(r w−1)(1+t w)/[t(r+t)(r+w)(t−w)].

In particular A·C = (1+t w)(1−r w)/[(t−w)(w+r)] > 0.
We divide according to C·E = 1−c r e. It cannot vanish.

## 4. Positive product at C,E

Suppose c r e < 1. Drop B,C,E and prescribe A,D,f_B.
Use 064zt1 again, this time with centres in order
**E,B,C**. Put W = 1+e². Use the orthonormal directions

    (1,0,e)/√W,      (0,1,0),     (e,0,−1)/√W.

The parameters become

    b₀ = 1,      n₀ = e,      V₀ = W,
    t₀ = (1−c r e)/(e+c r),     h₀ = c√W/(e+c r),     q₀ = r√W.

Let λ be the last coordinate divided by the second
for the projection of A to C⊥ in the original coordinates.
By direct projection,

    λ = (G+r t)/(r G−t),          λ > max(t,1/r),      1+w λ > 0.

Indeed the projected second coordinate is positive by
a > c and A·C < G. Subtracting t from the slope gives
a positive difference since A·C > 0. For the last sign,

    (t−w)(r G−t)(1+w λ) = (1+t w)(1+t w+r(t−w)).

Also λ < 2a. To see this use r G ≥ t V and the two
bounds on d in §3 to get

    λ = [1+t n²/(r G−t)]/r ≤ (1+n²/d²)/r,
    λ/a ≤ [m²/(r d)](1+n²/d²) < m/n + m n/d² < 2.

Thus we may use the interval parameters

    L = λ/√W,       U₀ = max(e/d, e/a−t, −W w)/√W.

Indeed L > 1/q₀ and L U₀ < 1 since a < d, 2e ≤ W and
1+w λ > 0.

In the E and B planes the prescribed slopes in order
A,D,f_B are

    E      (e/a−t)/√W,      e/(d√W),      −w/√W,
    B      −t/√W,           0,            −w/√W.

They lie in [−L,U₀] and [−L,U₀/W] respectively.
In the C plane, f_B projects from the B interval, and
D projects to the common normal with B by CBD. For
the projection of A at C we have

    l = [e c(rλ−1)−λ]/√W,     ψ(l) = −λ/√W.

Here −L ≤ l < 0 since rλ > 1 and c r e < 1. These
are all the checks of 064zt1.

## 5. Negative product at C,E

Finally suppose c r e > 1. Drop A,D,E and prescribe
B,C,f_A. In the spanning case use the test of
[064zd](064zd-three-stars-by-inner-products.md).
We first build the sectors with B,C alone and then
include f_A.

Write P_i for projection to the plane at i and
X_i = P_i X. Use the following set of vectors,

    Q = {(x,y,z) : x > 0,  −x/d ≤ y < d x,  z ≤ 0}.

Any two members have strictly positive product. For
X = B,C, all six vectors X_i belong to Q.

* B_A and C_A are positive multiples of

      (1,−1/d,−t/d),       (1,(t U/r−1)/d,−(t+U/r)/d)

  respectively. Use t < r and U < V.
* B_D and C_D have positive first coordinate, second
  equal to −1/d times the first, and last 0 and −c r
  respectively. Use G < V.
* B_E has first coordinate e²/(1+e²), second zero
  and last −e/(1+e²). C_E has first coordinate greater
  than one since C·E < 0, second c, and negative last
  coordinate.

### Common normals

Use the following orientations.

    AD     (1,−1/d,−t/d)
    DE     (1,−1/d,−1/e)
    AE     (1,t/e−1/a,−1/e)

Each has positive product with B and C by c < a < d.
The first two belong to Q. The last has second
coordinate below d since d e > (1+r²)/r > t. Thus
it has positive product with the first two and also
with B_D and C_D. This proves the first two sign
checks of 064zd, using self-adjointness for the
projections of common normals.

### Products with at most three projections

All three pair products of the centres A,D,E are
positive. Hence 064zd calls for products involving
at most three different projections, each used once.
For X,Y from B,C, products with one or two projections
are positive since the six vectors X_i belong to Q.
For three projections we check X_i·P_j Y_k for
distinct i,j,k. We may reverse the order.

* If the middle letter is D, then P_D preserves Q.
  Indeed its new first coordinate is d(d x−y)/V > 0
  and the last is unchanged.
* For middle letter A, project B_E and C_E to A.
  Both results have positive first coordinate x,
  second coordinate y < a x and negative last
  coordinate. Thus both have positive product with
  B_D and C_D.

  For B_E the new first coordinate is

      [e²(U−1)+a t e]/[U(1+e²)] > 0,

  and the last is

      −e(1+a²+a t e)/[U(1+e²)] < 0.

  For C_E write C_E = (x₀,c,−x₀/e), with x₀ > 1.
  Then A·C_E > 0 by A·C > 0 and E·C < 0.
  Also A·C_E < U x₀ by c < a. This gives both
  signs. The inequality for the second coordinate
  holds already at E and y−a x is unchanged at A.
* For middle letter E first take C_D. Projection
  to E increases its first coordinate since

      E·C_D = E·C−G/V < 0.

  Its second coordinate is unchanged and the last
  remains negative, so the result belongs to Q.
  The projection of B_D to E instead has signs
  (+,−,−), giving positive product with B_A. For
  C_A use

      E·B_D = 1−1/V > 0,        E·C_A < 0,

  the latter by A·C > 0 and E·C < 0. Thus the product
  is even larger after projection to E.

### The possible coplanar case

If A,D,E are coplanar, the same checks suffice. Orient
a unit common normal J so B,C have positive products
with it, as above. In plane i use J and the unit
vector in direction J × i. Projection to plane j
keeps the J component and multiplies the other component
by the positive overlap of the two unit centres, less
than one.

Hence all words of projections give positive products
in the test. Indeed one can erase any loop of plane
indices. The loop only contracts the transverse
component, moving a positive product toward the
positive contribution from J. A path without a
loop is covered by the preceding checks. In each
plane take the cone spanned by J and all such simple
arrivals. These cones are invariant under projections
by the loop observation, and their generators have
positive products by reversing one word onto the other.
Thus they too give strictly acute intervals.

### Restoring the axis

The orientation of f_A from §1 is between B_A and C_A
in the A plane. To check this, use the transverse
ratio in the table of §1, now at A with first column
multiplied by U. The values for B,C,f_A are respectively

    0,       −U/r,       −(1+t w)/(t−w).

All three common-normal products have the same sign,
and 0 < (1+t w)/(t−w) < U/r. Indeed

    U/r − (1+t w)/(t−w)
        = (1−r w)(1+t w+r(t−w))/[r(r+w)(t−w)] > 0.

Thus f_A already belongs to one of the intervals.
By projection invariance all its projections are
included. Now [064s](064s-widening-all-sectors.md)
provides the filling also with this prescription,
finishing the proof.
