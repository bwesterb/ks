# Four bases and a prescribed arc

**Hand theorem.** Prescribe any finite set S of real rays in
dimension three to have value one, all in a closed arc of angular
width w < π/2 on a projective line. Given at most four orthogonal
triples, require an independent selection containing S and meeting
each listed triple. Write p = cos w.

* If p > p₄, an extension always exists.
* At p = p₄ failure requires both endpoints in S. The four triples
  already obstruct those two alone. Their geometry is unique up to
  orthogonal maps and relabelling.

Here 0.557875 < p₄ < 0.557876 is the sharp constant of
[027f](../zero-arcs/027f-two-terminals.md). This extends
[101s](101s-three-bases-and-a-prescribed-arc.md) by one triple
and gives a hand proof for the two-terminal problem in 027f too.
The auxiliary estimates in
[101u](101u-four-remaining-configurations.md) use elementary
inequalities. No list generator or matrix certificates are needed.

## 1. Two kinds of first steps

Use unit vectors with the arc endpoints A,B oriented so A·B = p.
Take p₄ ≤ p < 1 throughout, since a singleton fits in an arbitrarily
short arc. Put

    R² = s = (1−p²)/p² < 20/9.

When two already selected rays C,D block two different slots of
a still unmet triple, the third slot Z satisfies

    L(C,D;Z) = (C·Z)(D·Z) − C·D = 0.

Write K(C,D) for the corresponding weak inequality L ≥ 0, using
unit representatives with C·D positive. Orient an output towards
both causes. As in 101s, if both causes are in S the output belongs
to K(A,B). If only one cause is in S it can be replaced by A or B
so that the inequality holds, by linearity in that cause.

Each time a triple with just one available slot occurs, select that
slot. Delete met triples. The hand lemma
[027e §1](../zero-arcs/027e-propagating-margins.md#1-four-contexts-with-two-available-rays-apiece-suffice)
finishes when all remaining triples have at least two available
slots. By 101s, forcing two slots in succession and then finding
a completely blocked triple is already impossible using only three
triples. The same applies earlier. Hence a failure requires four
triples. Two successive forced slots U,V leave two triples, each
with one available slot, say W,X, with W perpendicular to X.
Indeed a triple with two available slots can always be met after
one more choice, since a ray blocking two slots belongs to the triple.

Thus U belongs to K(A,B). Up to exchanging A,B there are two cases.

* D, for direct, has V in K(A,B).
* N, for nested, has V in K(A,U).

Label each of W,X by a pair of earlier causes whose K contains it.
Use the following numbers.

| Label | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| Pair | AB | AU | BU | AV | BV | UV |

For example N04 has W in K(A,B) and X in K(B,V). The two final
labels can be interchanged along with W,X.

## 2. Tools for the weak inequality

For U in K(A,B), both U·A and U·B are at least p. The unit bisector
P of A,B satisfies

    (U·P)² ≥ 2p/(1+p).

Two such outputs therefore have dot product at least (3p−1)/(1+p),
strictly greater than 1/3 for p > 1/2. More generally K(C,D) is
independent whenever C·D > 1/3.

**Disk and boundary.** Use A as pole. Represent a ray not
perpendicular to A by A+Y with Y perpendicular to A, suppressing normalisation. Call Y its
slope. If B has slope Y, membership in K(A,B) says precisely that
the slope Z of the output satisfies

    |Z|² ≤ Y·Z.

This is the closed disk of diameter from 0 to Y. Suppose U occurs
as a cause in at most two further inequalities, all other vectors
fixed. Each imposes a linear half-plane condition on U's slope,
since its representative is rescaled by a positive factor. Starting
at any feasible U we may **move U to the boundary** of its disk.
Indeed two closed half-planes through the origin admit a common
nonzero direction, so a line in such a direction keeps both
inequalities until it hits the circle.

At the boundary use U as pole. The slopes of A,B are perpendicular
with lengths a,b. By L(A,B;U) = 0,

    a²+b²+a²b² = s,        ab ≤ 1/p−1 < 4/5.                   (1)

Zero slopes are allowed. Without boundary equality the product
bound still holds, since

    1+ab ≤ √((1+a²)(1+b²)) = 1/((A·U)(B·U)) ≤ 1/p.

These formulas also apply to any pair of causes in place of
A,B, replacing p by their dot product.

In N we also have V·B > 1/3. To prove this one bound, retain only
U in K(A,B) and V in K(A,U), and move U to the boundary, keeping
V fixed. At U the slope of V lies in the disk of diameter the
slope of A. Its length is at most a and its component along the
slope of B at least −a/2. Hence

    V·B ≥ p(1−ab/2) > 3p/5 > 1/3.

Together with the bisector bound this proves that in D and N all
six pairs have dot product above 1/3. Repeated final labels are
impossible.

**Chains.** At a fixed pole each step Y to Z with |Z|² ≤ Y·Z
shortens length by a factor at most the cosine of its turn angle.
A zero slope stays zero. Two chains starting at the same slope
of length at most R, with at most five steps in total, give outputs
of **positive** dot product. Otherwise the two final slopes have
dot product at most −1. Follow one chain, turn to the negative
of the other final slope, then follow that negated chain backwards.
The total turn is at least π. Multiplying the cosines, including
the middle turn, and padding with zero angles to six terms gives

    1 ≤ R² cos⁶(π/6) = 27s/64 < 1

by concavity of log cos. Chains starting at two slopes whose lengths
have product below one also have compatible outputs, by contraction
alone. In particular at U one may start opposite chains at A,B.

For two single steps starting from slopes Y,Z making angle φ,
the same reasoning uses three turns totalling at least π−φ.
Perpendicular outputs require 1 ≤ |Y||Z| c³ with
c = cos((π−φ)/3). Since 3c³ = 3c−c³−cos φ ≤ 2−cos φ,

    2|Y||Z| − Y·Z ≥ 3.                                       (2)

**Symmetric test.** Write T(C,D,E) when some ray in K(C,D)
is perpendicular to E. Assume all three pair products are
positive. On the plane perpendicular to E, the maximum product
of the dot products with C,D over a unit vector is

    (C·D − xy + √((1−x²)(1−y²)))/2,     x = C·E, y = D·E,

by diagonalising the symmetric product of the two projections.
Thus T is equivalent to

    (C·D)² + x² + y² + 2(C·D)xy ≤ 1.

In particular it is symmetric. The inequality says that 2I minus
the Gram matrix of C,D,E has nonnegative determinant. Its smaller
principal minors are nonnegative too. Hence T requires for every
unit vector P

    (C·P)²+(D·P)²+(E·P)² ≤ 2.                               (3)

## 3. Exhausting the labels

In D exchange U,V or A,B freely. This gives six possibilities
for distinct labels.

| D labels up to symmetry | Reason |
|---|---|
| 01, 13 | Same start B at pole A, at most four steps |
| 12 | Opposite starts A,B at pole U |
| 05 | T(U,V,W) contradicts (3) at the bisector of A,B, since 6p/(1+p) > 2 |
| 15 | [101u §1](101u-four-remaining-configurations.md#1-d15) |
| 14 | The sharp case of §4 below |

In N use all fifteen pairs.

| N labels | Reason |
|---|---|
| 01, 03, 13 | Same start B at pole A, at most five steps |
| 02 | Same start A at pole B |
| 15 | Same start A at pole U |
| 12, 25 | Opposite starts A,B at pole U |
| 35 | Opposite starts A,U at pole V |
| 04, 05, 24 | Symmetry of T, detailed below |
| 14 | Bisector test below |
| 23, 34, 45 | [101u §§2–3](101u-four-remaining-configurations.md#2-n23) |

For N04 and N05, W belongs to K(A,B), so V·W > 0 by the
chain estimate at A. For N24 it is positive by starting at A,B
with pole U. The symmetric test now gives the following reductions.

* N04 gives T(B,V,W), hence an output from B,W perpendicular to
  V. Treat U,W as the two direct outputs to obtain D14.
* N05 gives T(U,V,W), hence an output from U,W perpendicular to
  V. With U,W direct this is D15.
* N24 gives T(B,V,W), hence an output from B,W perpendicular to
  V. Exchange A,B and use W as the nested output in place of V.
  This is N23.

For N14, both V,W belong to K(A,U), and T(B,V,W) holds. At the
unit bisector of A,U, with t = A·U and B·U ≥ p/t, the left side
of (3) is at least

    4t/(1+t) + p²(1+t)/(2t²) > 2,

since 4t²(1−t)/(1+t)² ≤ t(1−t) ≤ 1/4 < p².

## 4. Opposite two-step chains

We include the last argument of 027f to track when weak
inequalities can be sharp. In D14, W comes from B in two steps
with pole A. X comes from A in two steps with pole B. Write

    q = √(1−p²),       e = (B−p A)/q,       e′ = (A−p B)/q.

Represent W,X by A+R l n and B+R l′ n′ respectively, with unit
directions n,n′ perpendicular to their poles. Set u = n·e,
u′ = n′·e′. The first chain gives

    0 ≤ l ≤ (1+u)/2.

The bound is automatic at l = 0. Otherwise, for intermediate
unit slope direction m,

    l ≤ (e·m)(m·n) ≤ (1+e·n)/2.

The upper bound follows by taking the top eigenvalue of the
symmetric product of e,n. It is attained at m parallel to e+n
when this sum is nonzero. The same applies with primes.

Since e·e′ = −p and the two planes share a common normal g to A,B,

    n·n′ ≥ −p u u′ − √(1−u²)√(1−u′²).

Using twice the inequality 2ab ≤ a²+b² after multiplying by l l′,
the dot product of the displayed representatives is at least
the mean of the corresponding two values of

    f(l,u) = p + 2 q R l u − R² l²(1−(1−p)u²).

For fixed u this is strictly concave in l. At zero its value
is p. At the other endpoint t = (1+u)/2 its value is R² Hₚ(t),
where

    Hₚ(t) = p³/(1−p²) + 4(1−p)(t⁴−t³) + 3pt² − 2pt.

For p ≥ 0.557875 the second t derivative is at least 9p−3 > 0.
The p derivative is at least p²(3−p²)/(1−p²)²−1/3 > 0.
Thus the minimum on [0,1] increases strictly with p. It vanishes
at a unique p₄ between 0.557875 and 0.557876. The bracket follows
by direct rational substitution. At the lower end Hₚ(0.4634)
is below −10⁻⁶. At the upper end Hₚ(0.4633991) exceeds 5·10⁻⁷
and the absolute t derivative there is below 10⁻⁷, so the tangent
is positive throughout [0,1].

This proves the strict extension claim. At equality both l and
l′ must be the same unique minimiser t in (0,1). In particular
each of the four disk inequalities must be an equality. Up to
reflecting across the plane of A,B the final directions are

    n = u e + √(1−u²) g,    n′ = u e′ − √(1−u²) g,    u = 2t−1.

The intermediate slope directions are fixed by e+n and e′+n′.
Conversely these directions with maximal lengths give perpendicular
outputs. Complete each forcing triple by taking the projections
of its two causes onto the plane perpendicular to its output.
Equality of L to zero makes these nonzero projections perpendicular,
so this gives the sharp example.

## 5. Which prescribed rays are used at equality?

Only D14 and its equivalent N04 survive, with no boundary move
used in either. For a direct output differing from A,B, equality
in K(A,B) forces the two original prescribed causes to be A,B,
as in [101s §1](101s-three-bases-and-a-prescribed-arc.md#1-the-endpoint-inequality).
Indeed both diagonal terms in the bilinear expansion of L are
strictly negative. For a second step with prescribed cause replaced
by A and other cause U, equality forces the actual prescribed cause
to be A. Otherwise L(B,U;W) would vanish as well. This is impossible
since W is outside the plane of A,B and differs from U, so the
projections of A,B span the plane perpendicular to W. Likewise
for the step at B. The intermediate and final slopes have distinct
lengths R√t and Rt, and the final directions have nonzero
transverse components.

For N04 the first direct outputs are U,W, with V coming from A,U.
Apply the preceding equality argument to the equivalent D14.
In T(B,W,V) the maximising product on the plane perpendicular to
V must equal B·W, since every feasible output in that plane must
attain equality in K(B,W). Thus the symmetric test is an equality.
Consequently the original X also attains equality in K(B,V).

To apply the same prescribed-cause argument to X, first note
X differs from B,V since it is perpendicular to W. It is outside
the plane of A,B. Otherwise L(B,V;X) = 0 would make the in-plane
projection of V parallel to X, thus perpendicular to the in-plane
projection of W. But W, the intermediate output at B, has in-plane
part proportional to

    B + Rt e′ = (1−t)B + (t/p)A,

with positive dot product against V. So the prescribed cause was B.
In the last triple B,V,W now block distinct slots. Read this same
triple with B,W as the causes, giving an output perpendicular to
V. This is exactly the sharp D14 configuration, proving uniqueness.
