# The two mutually blocking witnesses of type 5

Take real rays in dimension three with all perpendicularities
and a list of orthogonal triples.

**Hand theorem.** Suppose five independent rays meet all
but one listed basis F. Suppose A,B,C each block just one
axis of F, all different, and D,E block none. If the
following three projected right angles hold, the system is
colourable.

    ABC,     BCD,     CBE.

Here ABC means the projections of B,C onto A⊥ are
perpendicular. This excludes type 5 of
[064q](064q-witness-types.md), without any bound on the size
of the system. The first section gives common coordinates
for all of types 0 through 7. The main constructions use
[064s](064s-widening-all-sectors.md) to choose compatible
sectors in three planes.

## 1. Coordinates for the types with ABC

Use unit vectors B,C with p = B·C positive and write
k = √(1−p²). In coordinates based on B, the direction
Y of the projection of C onto B⊥, and a common normal Z,

    B = (1,0,0),    C = (p,k,0),    Y = (0,1,0),    Z = (0,0,1).

The corresponding unit direction for C is Y′ = (k,−p,0).
By ABC, A cannot lie in the plane of B,C. Write

    A = (a,r,−1),      s = A·Y′ = ka−pr.

The right angle gives p(1+r²) = akr. Thus rs = p and
we can take both r,s positive by the choice of sign of Z.
Write H = 1+r², so a = sH/k.

For the axes blocked respectively by A,B,C we have

    f_A = (f,1,t),      f_B = (0,−t,1),      f_C = (k,−p,−pt).

Indeed f_B cannot be Y or Z. Either choice would force
f_A to be B or C, incompatible with A. Solve the remaining
perpendicularities to get

    f = p(1+t²)/k = (t−r)/a,     t > r.
    k² = (1+s²)r/t + p²H t/r.                                   (1)

Exchanging B,C swaps r,s and replaces t by T = 1/(pt).
In particular T > s. We will use

    p ≤ 1/3,          p²H < k²,          p²(1+s²) < k².           (2)

The last two follow from (1) and exchange. For the first,
the right hand side of (1) is at least
2p√(H(1+s²)) ≥ 2p(1+p). In particular we also have

    a²−a²/H = p²H/k² ≤ k²/[4(1+s²)] < 1/4.

For any further selected ray R consider the two ratios

    i(R) = (R·Y)/(R·Z),       j(R) = (R·Y′)/(R·Z).

These can be infinite. The witness conditions of 064q
are simple in these coordinates.

| Condition | Ratio test |
|:---|:---|
| BAD | i(D) = 1/r |
| BCD | i(D) = 0 |
| BDE | i(D)i(E) = −1 |
| CAD | j(D) = 1/s |
| CBD | j(D) = 0 |
| CDE | j(D)j(E) = −1 |

A product equal to −1 here allows perpendicular directions
of ratios zero and infinity. To see the table, in B⊥ use
Y,Z as coordinate directions. The ratios of A,C are −r
and infinity. The other column follows by exchange.

For type 5 this gives the representatives

    D = B+kyZ,          E = C+kxZ

with real nonzero x,y. Neither centre can equal Z since
it would then be perpendicular to both B,C. Exchange of
B,C also exchanges x,y.

## 2. Two-centre tests

On dropping B,D prescribe A,C,E,f_B. Write d = ky and
J = 1+d². The common normal is Y. The two directions
perpendicular to it in the respective planes are

    Z,      (−d,0,1)/√J.

They have inner product 1/√J. The ratios of components
along these directions to the Y components are as follows,
with the second column rescaled.

| Prescription | α | √J β |
|:---|---:|---:|
| A | −1/r | −(1+ad)/r |
| C | 0 | −py |
| E | x | x−py |
| f_B | −1/t | −1/t |

By [064m §2](064m-five-for-one-miss.md) we can extend if
all products from the first column are above −1 and all
products using the rescaled second column at least once
are above −J. In particular x < 0 < y works at once since
every entry is nonpositive. Exchange deals with y < 0 < x.

Another test drops B,C and prescribes A,D,E,f_B. Take
Z as common normal and Y,Y′ as the two directions.
The products within each column must exceed −1 and the
products between columns, multiplied by −p, must exceed −1.

| Prescription | First | Second |
|:---|---:|---:|
| A | −r | −s |
| D | 0 | 1/y |
| E | 1/x | 0 |
| f_B | −t | pt |

## 3. Slopes for three centres

In two of the remaining cases we will drop A,B,D together.
Use these representatives for the three planes.

    A(q) = ((q−r)/a,1,q),      B(q) = (0,1,q),      D(q) = (−dq,1,q).

The common normals for AB, BD, AD occur at q equal to
r, 0 and r/(1+ad) respectively. For projections the
following table gives the output slope from input slope q.

| From and to | Output |
|:---|:---|
| A or D to B | q |
| B to D | q/J |
| A to D | [(1−d/a)q+rd/a]/J |
| B to A | B₀(q) = [r+(a²+r²)q]/[1+a²+rq] |
| D to A | D₀(q) = [r+(a²+r²−ad)q]/[1+a²+r(1+ad)q] |

The projections of C have slopes r,0,−py/J in A,B,D
respectively. Those of E have slopes

    q_E = r+a²x/(1+μ+rx),       x,       (x−py)/J,       μ = a²/H.

These formulas follow by subtracting the component along
each centre. The fourth prescription is f_A or f_B.
It lies in its own plane with slope t or −1/t respectively.

We give closed intervals of slopes in each plane. To apply
064s we need the common normals and prescribed projections
inside, the projections between planes inside, and a
positive inner product between the two endpoints in each
plane. Since the middle coordinate is one, the last check
means the closed interval has angular width below 90°.

## 4. Positive x,y above both thresholds

First let x ≥ r and y ≥ s, with at least one inequality
strict. Drop A,B,C and prescribe D,E,f_A. Put

    U = Y+rZ,       V = Y′+sZ,       L = Z−rY,       M = Z−sY′.

Take the following pairs of orthogonal endpoints and choose
a slot in the closed sector they span at every required pair.

| Plane | Endpoints |
|:---|:---|
| A⊥ | U,V |
| B⊥ | U,L |
| C⊥ | V,M |

The products of the four endpoints are nonnegative.
In particular U·V = 0 and L·M = 1−p². All products
with the prescriptions are positive except that
L·E = k(x−r) and M·D = k(y−s) can vanish. For f_A
use f_A·L = t−r and f_A·M = t(1−pst), both positive.

Within one plane choices from different pairs cannot
conflict. Across planes only endpoint choices can conflict.
If y > s, at boundary pairs choose U,U,M respectively.
If x > r instead one can choose V,L,V. These choices
also avoid the possible zeros with prescriptions. This
proves colourability, as each right-angle sector contains
a slot of every pair.

## 5. All remaining positive x,y

By exchange we may take 0 < x ≤ r, with equality only if
y = s. If d ≥ a then x < r since ks < a. Use the first
test of §2. The first column is between −1/r and x and
both columns lie between −(1+ad)/r and x. The tests
follow by x < r and 1+ad ≤ J.

Assume 0 < d < a and use §3 with f_A. Put

    l = py/J,       Q = max(t,q_E).

Since a²−μ < 1/4, we have r < q_E < r+x ≤ 2r.
Also lQ < 1. Indeed
l ≤ p/(2k) gives 2lr < 1 by (2). Also y < a/k and
(1) give

    lt ≤ pyt < pstH/k² < 1.

Use the intervals

| Plane | Slopes |
|:---|:---|
| A⊥ | [B₀(−l),Q] |
| B⊥ | [−l,Q] |
| D⊥ | [−l,Q/J] |

On [−l,Q], B₀(q) lies between q and r since 1+rq > 0.
The denominator of D₀ is positive there since d < a
and rl < 1. The function D₀ increases since the sign
of its derivative is that of a−d. For q ≤ 0 we have
D₀(q) ≥ B₀(q), and for q ≥ 0 the reverse comparison
holds. In particular D₀(0) = B₀(0). Thus both maps take
the respective intervals into the A interval.

In projecting from A to D we use a convex combination
of q and r divided by J. All remaining projections in
§3 now lie in the stated intervals. The common normals
are also included. In particular B₀(−l) ≤ D₀(−l),
and the AD common normal lies in the D interval since

    rJ/(1+ad) ≤ r < Q.

It therefore lies in the A interval by projection.
For B,D the endpoint checks reduce to lQ < 1.
For A the lower endpoint is the projection of B(−l),
up to positive rescaling, and B(−l)·A(Q) = 1−lQ > 0.
This proves the claim by 064s.

## 6. Negative x,y

Write x = −X, y = −Y₀, with X,Y₀ > 0. Put

    U = rX,      V = sY₀.

By exchange take U ≤ V. In the first test of §2 all
first-column entries are nonpositive. Both columns have
negative magnitudes at most max(1,U)/r and their positive
entries are at most r times

    max(V,(HV−1)/r²).

Thus if V ≤ 1 the product of these bounds is at most one,
strictly below J. If V > 1 and UV ≤ 1, use the exchanged
test, where the product of the bounds is at most VU ≤ 1.

Suppose V > 1, UV > 1 and U > p². Apply the second
test of §2. The first column is nonpositive. The only
positive entry in the second column is pt. The same-column
bounds follow from pst < 1 and pt/Y₀ = pst/V < 1.
For mixed products we need only

    p max(t,1/X) max(s,1/Y₀) < 1,

which also uses ps/X = p²/U < 1 and p/(XY₀) = p²/(UV) < 1.
Thus it remains to consider

    U ≤ p²,            V > 1/U ≥ 1/p².                            (3)

## 7. A second construction with three intervals

Here d = −kY₀ is negative. Put

    b = −ad = VH,      w = −d/a = k²V/(s²H),      J = 1+bw.

Drop A,B,D and prescribe C,E,f_B. With §3 define

    M = max(X,1/t,r/(b−1)),       N = [(1+w)M+wr]/J,
    P = pY₀/J = rV/J,             Q = D₀(P).

Take the intervals

| Plane | Slopes |
|:---|:---|
| A⊥ | [−M,Q] |
| B⊥ | [−M,Q] |
| D⊥ | [−N,P] |

The main bound is

    rM < (1/V+w)/(1+w) < 1.                                    (4)

The first strict comparison is equivalent to JNP < 1.
For X all we need is
rX = U ≤ p² < 1/(1+s²) by (2). For 1/t use (1) to
get r/t < 1/(1+s²) too. But w > 1/s² by k²V > H
from (2),(3). Finally r²/(b−1) < 1/V by b = VH and
V > 1. This proves (4).

### Checking the projections

The A and D intervals contain the AD common normal at

    q₀ = −r/(b−1).

Indeed −M ≤ q₀. Projection from A to D has positive
slope as a function of q, fixes q₀ and maps −M to −N.
Also N ≤ M since M(b−1) ≥ r.

The denominator of D₀(q) is positive throughout [−N,P].
At P use

    r(b−1)P < r²b²/(HJ) < r²a²/H < a².

The map increases. We have Q > P since the numerator of
D₀(P)−P over this denominator is

    r + (r²+b−1)P + r(b−1)P² > 0.

Also Q > r since the numerator of D₀(P)−r is

    (a²+bH)P−ra² = ra²(V−1)/J > 0.

Projecting from A to D and back sends −M between −M and
q₀. Indeed the starting ray A(−M) has positive product
with the common normal A(q₀). In the chart about that
normal the two projections multiply slopes by the squared
unit overlap of the two centres, strictly between zero
and one. Thus D₀(−N) ≥ −M. In the other direction
D(P) has positive product with D(q₀) since

    1+JPq₀ = 1−r²V/(b−1) > 0.

So the image of Q under projection to D lies between q₀
and P. This shows mutual containment of the A,D projections.
Since the latter image is [Q+w(Q−r)]/J we have Q/J ≤ P.

The other projections between planes follow by §3.
For B to A use B₀(q) between q and r by rM < 1,
and for B to D use M/J ≤ N. For D to B we have N ≤ M
and P < Q. All common normals are included. For prescribed
projections note

    q_E = r−a²X/(1+μ−rX) > r−X > −M

and q_E < r, since a²−μ+rX < 1/4+p² < 1.
In D the slopes from C,E are P,P−X/J.
The remaining checks follow immediately from M ≥ X,1/t.

### Checking the widths

For D the inner product of the endpoints is 1−JNP > 0.
For A, the upper endpoint is the projection of D(P),
up to positive rescaling. Its product with the lower
endpoint has the sign of

    A(−M)·D(P) = 1−[M+w(M+r)]P = 1−JNP > 0.

For B the product 1−MQ is even larger than
A(−M)·A(Q) since Q > r. Hence all three intervals
qualify for 064s. This finishes the proof.
