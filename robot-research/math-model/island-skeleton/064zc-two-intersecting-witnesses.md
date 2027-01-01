# A witness meeting two others with different interior blockers

**Hand theorem.** In [064q](064q-witness-types.md),
type 1 is impossible. Take five independent real rays
meeting all listed bases except F, with three blockers
A,B,C on distinct axes of F and two interiors D,E.
Suppose the following projected right angles hold.

    ABC,     BAD,     CAE.

Then the system is colourable with all perpendicularities
respected. We prove this with two or three stars and no
size bound.

## 1. Coordinates and two tests

Since all selections are nonorthogonal to A, use representatives
with first coordinate one, along A. By ABC, BAD and CAE
respectively we can write

    A = (1,0,0),    B = (1,b,0),    C = (1,0,c),
    D = (1,b,d),    E = (1,e,c),

where b,c > 0 and d,e ≠ 0. For example, in the projection
onto B⊥ the component of D along (−b,1,0) must vanish.
The axes of F blocked by A,B,C take the form

    f_A = (0,t,1),   f_B = (1,−1/b,t/b),   f_C = (1,1/(ct),−1/c),
    bc = t+1/t,     t > 0.

Indeed f_A has both last components nonzero by the unique
blockers. Now use perpendicularity for the remaining axes.
Exchanging the last two coordinates swaps B,C and D,E and
replaces t by 1/t.

Put

    H = 1+b²,     J = 1+c²,
    w = b/c,      U = b/d,      V = e/c.

Dropping centres means prescribing the remaining selected
rays and the indicated axis. We use
[064m §2](064m-five-for-one-miss.md) to fill two dropped
stars. Write α,β for ratios of transverse to common normal
components on unit directions.

**Drop A,B.** Use common normal (0,0,1) and transverse
directions (0,1,0) and (−b,1,0).

| Ray | α | √H β |
|:---|---:|---:|
| C | 0 | −w |
| D | U | 0 |
| E | V | V−w |
| f_A | t | t |
| f_B | −1/t | −H/t |

First-column products must exceed −1 and products involving
the rescaled second column must exceed −H, since the unit
transverse directions have product 1/√H. A sufficient
condition is

    P = max(0,U,V),    L = max(0,−U,−V,w/H,(w−V)/H),
    PL < 1.                                                       (1)

Indeed among C,D,E the positive entries are at most P and
the negative magnitudes are at most L in the first column
and HL in the second. Use f_A when t ≤ P and f_B otherwise.
For A,C use (1) with

    U′ = 1/V,     V′ = 1/U,     w′ = 1/w,     H′ = J.

**Drop C,E and use f_C**, when d ≠ c. Use common normal
(−c,0,1) and transverse directions (0,1,0) and (−e,J,−ec).
Write N = J+e². The unit transverse directions have product
√(J/N), so the first-column products below must exceed −J
and products involving the second column must exceed −N.

| Ray | √J α | √N β |
|:---|---:|---:|
| A | 0 | V |
| B | −Jw | V−Jw |
| D | Jb/(d−c) | V+J(b−Vd)/(d−c) |
| f_C | −1/t | −1/t |

## 2. Positive d,e

By exchange take b ≤ c, so c² ≥ bc ≥ 2. The A,B and A,C
tests work respectively if

    max(U,V) < H/w,       min(U,V) > 1/(Jw).

Thus two cases remain.

If U ≥ H/w and V ≤ 1/(Jw), we have

    d/c ≤ b²/(Hc²) < 1/2,       de ≤ bc/(HJ),       JwV ≤ 1.

Use C,E. The first column is nonpositive. Both columns
are between −Jw/(1−d/c) and V, using Vd < b and
1/t < bc < Jw. Their opposite signs give products at
least −2, strictly above −N.

This leaves the case

    0 < U ≤ 1/(Jw),       V ≥ H/w,      b ≤ c.                    (2)

## 3. Negative signs

When d,e are both negative, (1) works with P = 0.
By exchange it remains to take d < 0 < e.

If e < b use B,D by exchanging coordinates in the C,E
table. Both columns are nonpositive. Indeed in the notation
of that table the new d is between 0 and c, and V is
negative.

If e = b, drop A,B,E and use f_B. Choose noncentral
slots in the following right-angle sectors.

    A(q) = (0,q,1)         q ≤ 0
    B(q) = (−bq,q,1)       q ≤ 0
    E(q) = (−c−bq,q,1)     q ≤ −bc/H.

In each case use the finite endpoint for a boundary pair.
The infinite endpoint is perpendicular to the indicated
finite endpoint, so every pair can be met this way.
All finite choices in different planes have positive
products, since the B to E product is

    B(q)·E(z) = 1+q(Hz+bc) ≥ 1.

Products with C,f_B are positive, and those with D are
negative by d < 0. Within a sector a perpendicularity
can only occur between endpoints. This gives a colouring.

Now suppose e > b. We can use C,E if

    JwV < J+e².                                                   (3)

Indeed the first column is nonpositive. In the second,
the D entry is between V−Jw and −c²V by d < 0. Thus
all entries are between −max(Jw,c²V) and V, and
c²V² = e² < N.

If (3) fails then w ≥ 2c/√J by the arithmetic-geometric
mean bound. In particular w > 1. For c² > 1/3 use the
displayed bound, otherwise use bc ≥ 2. So b² > 2.

When d > −be/c we have −1/(UV) < 1. Apply (1) after
exchange. The additional comparison needed is

    1/(wV)−1/(UV) < J,

which holds since 1/(wV) = c²/(be) < c².
This leaves the case

    d ≤ −be/c,      e > b > c.                                  (4)

## 4. Three stars for the two remaining cases

In both (2),(4) we have e > b. In (2) this uses
e ≥ Hc²/b ≥ bJ. Drop A,B,E and prescribe C,D,f_B.
Use slopes with last coordinate one.

    A(q) = (0,q,1),     B(q) = (−bq,q,1),      E(q) = (−c−eq,q,1).

The common normals AB, AE, BE occur at 0, −c/e,
−c/(e−b). We give a general interval test and then
check its inequalities.

Define

    M = max(bc,c/(e−b)),      R(q) = [(1+be)q+bc]/H.

Use the intervals

    A [−M,Q],       B [−M,Q/H]

for some Q ≥ 0 with MQ < 1 and −M ≤ U ≤ Q.
The projections of C,D,f_B at A,B belong by §1,
using 1/t < bc and w/H < bc.
For E take the interval spanned by the projections of
the A and B intervals together with those of C,D.
The latter two have slopes

    q_C = −J/(ce),
    q_D = [bJ−e(1+cd)]/[d(1+e²)−c(1+be)].

The conditions we need are that these are finite and

    q_D < 0,        R(q_C), R(q_D) in [−M,Q/H].                  (5)

### Checking the test

Projections to A keep the slope. A to B divides it by H
and E to B applies R. The maps to E from A,B are

    P(q) = [Jq−ec]/[1+e²−ecq],
    W(q) = [(J+be)q−ec]/[1+e²−c(e−b)q].

Both increase with positive denominators on [−M,Q] by
Q < (e−b)/c. The common normals are inside, and the
projections between A and B lie inside. The projected
f_B belongs to the E interval as f_B lies in the B
interval. The A and B widths are below 90° by MQ < 1.

Immediate return projections to A or B from E stay inside
by [064s §3](064s-widening-all-sectors.md), contracting
toward the common normal. For the other returns,

* W(q)−q has the sign of (cq−e)((e−b)q+c). Thus W maps
  the B interval into the A interval by evaluating at
  the endpoints.
* R(P(q))−q/H has the sign of (c+eq)(b+cq−e). It is
  nonnegative at −M and nonpositive at Q, so R after P
  maps the A interval into the B interval.
* For C,D the slopes q_C,q_D are negative and at least
  −M by (5), since R fixes −c/(e−b) and has slope above
  one.

Thus all projections stay inside. For the E width, if
either endpoint comes from projection of an A or B
endpoint, take its product with the opposite endpoint
by projecting the latter back. It is positive by the
width in A or B. All these projections preserve positive
last components by the denominators above. If both endpoints
come from C,D, then E(q_C) is a positive multiple of
the projection of C, and C·E(q_D) = −e q_D > 0.
This verifies [064s](064s-widening-all-sectors.md).

### Checking (5)

Use the identities

    H R(q_C) = −(J+be)/(ce),
    H R(q_D) = (b−e)(1+be+cd)/[d(1+e²)−c(1+be)].

In both cases R(q_C) is between −1 and 0. In (2) use
e ≥ bJ and in (4) use e > b and J < H, giving the
magnitude bound 2/(bc) ≤ 1.

In (2) take Q = U. We have c/(e−b) ≤ 1/(bc),
so M = bc and MQ ≤ c²/J < 1. Since de ≥ HJbc ≥ 3bc
and be ≥ Hc² ≥ 2,

    c(1+be) ≤ 3bce/2 ≤ de²/2.

Hence q_D is finite and negative by e ≥ bJ. Also R(q_D)
is negative with magnitude at most

    (3b/d+2c/e)/H ≤ (3+2b²/H)/(Hbc) ≤ 3/(bc) < M,

as b/d < 1/(bc) and c/e ≤ b²/(Hbc).

In (4) take Q = max(0,H R(q_D)). Here −U ≤ c/e < 1
and q_D < 0 since cd ≤ −be and be > 2.
If R(q_D) is negative, its magnitude is bounded by

    ec/[H(1+e²)] < 1.

Otherwise use 1+be+cd ≤ 1 and the lower bound
be(1+e²)/c on the denominator magnitude. This gives

    Q ≤ (e−b)c/[be(1+e²)].

Multiplying by either bc or c/(e−b) gives a number
below one because e > b > c and be > 2. This
establishes MQ < 1 and completes both cases.
