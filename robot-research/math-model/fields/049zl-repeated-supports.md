# Repeated supports at the two remaining bases

Consider the six-vertex exception of
[049zk](049zk-four-placements.md). The following hand result
treats the case of at least one repeated support, which is
outside the matching-cut hypothesis of
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md).

Use unit representatives p,q,t, with p distinct from q and
from t. Allow \(q=t\). Ask for two orthonormal bases
\((x,u,v),(y,w,z)\) with
\[
  x\perp y,\quad p\perp u,\quad q\perp v,\quad
  p\perp w,\quad t\perp z .
\]
Thus p is used on both sides. Take the support rays
pairwise nonorthogonal, as holds automatically if all are
forced to one in a colourable set. For the contact test
allow coincidences among old and new rays. Any actual
placement of the cut must pass the test.

Orient q,t to give \(A=p\cdot q>0,\ B=p\cdot t>0\).
Put \(C=q\cdot t\).

**Exact contact test.** If \(C<0\), the contacts are always
possible. For \(C>0\) put
\[
       \eta=\sqrt{C/(AB)},\qquad
       R=\frac{\det(p,q,t)}{2\sqrt{ABC}} .
\]
The contacts are possible exactly when
\[
                         \eta^2+6\sqrt3\,|R|\ \ge\ 9 .           \tag{1}
\]
At equality the pair of directions \(x,y\) is unique if
\(R\ne0\), and there are two pairs if \(R=0\).

In particular, when **both supports repeat** the exact
condition is \(|p\cdot q|\le1/3\). With three coplanar
supports and all inner products positive the condition
is \(C\ge9AB\).

In a minimum-cardinality uncolourable system, \(C<0\)
for three distinct supports is excluded by
[057zzq §5](../large-stars/057zzq-four-angles.md), since a
single new basis would suffice. The same argument excludes
any coincidence of new rays with one another or with old
rays. In a merely ray-critical system we keep the distinction
between a contact test and a distinct placement.

## 1. The repeated parameter in the matrix test

We specialise [057zzz](../large-stars/057zzz-two-basis-matrix.md)
directly. The bridge directions have the parametrisation
\[
    x=a^2p+b^2q+ab(p\times q)/\sqrt A,\qquad
    y=c^2p+d^2t+cd(p\times t)/\sqrt B .
\]
Each is read projectively. For example, existence of u,v is
equivalent to orthogonality of the projections of p,q into
\(x^\perp\). This gives
\((x\cdot p)(x\cdot q)=A(x\cdot x)\).
Writing \(x=\alpha p+\beta q+\gamma(p\times q)\)
reduces this to \(\alpha\beta=A\gamma^2\), giving the formula.
If either projection vanishes the other still permits the
choice of u,v.

For \(C<0\) set \(x=q\) and vary y from p to t along
the displayed curve. The dot product changes sign, proving
existence. Assume henceforth \(C>0\).

Set
\[
           h=(ac,ad\sqrt B,bc\sqrt A,bd\sqrt C).
\]
Its possible values up to scale are exactly the nonzero
vectors with \(h_1h_4=\eta h_2h_3\), by the rank-one
condition on the unscaled two by two array. Expansion gives
\[
 x\cdot y=\sum_i h_i^2+(\eta^2-1)h_2h_3
                             +2R(h_2-h_3)h_4 .                  \tag{2}
\]
In particular set \(h_4=1,\ h_2=-e/\sqrt3,\ h_3=e/\sqrt3\),
\(h_1=-\eta/3\), with e the sign of R or one when R vanishes.
The right side equals
\[
                  \frac{2}{9}(9-\eta^2-6\sqrt3\,|R|).
\]
Under (1) this is nonpositive. At \(x=y=p\) the dot product
is positive. The projective parameters vary continuously
between these choices, giving equality somewhere.

## 2. Necessity and equality

Take \(L=\eta/3,\ M=\eta^2/6-1/2\), so
\(2\eta L+2M=\eta^2-1\).
Replace the middle term of (2) by
\(2L h_1h_4+2M h_2h_3\). For \(\eta<3\) complete squares,
giving
\[
\begin{aligned}
 &(h_1+Lh_4)^2+\tfrac{1+M}{2}(h_2+h_3)^2\\
 &\quad+\tfrac{1-M}{2}
        \left(h_2-h_3+\tfrac{2R}{1-M}h_4\right)^2
       +\left(1-L^2-\tfrac{2R^2}{1-M}\right)h_4^2 .
\end{aligned}
\]
Here \(1-M=(9-\eta^2)/6\), \(1-L^2=(9-\eta^2)/9\).
If (1) fails the expression is positive definite, proving
necessity. At equality it has a one-dimensional kernel,
giving just the displayed h from §1 and hence one pair x,y.
If \(\eta=3\) and (1) is equality, then \(R=0\).
The expression is now
\((h_1+h_4)^2+(h_2+h_3)^2\).
A zero on the rank-one cone has \(h_4\ne0\). Rescale to
\(h_4=1\), giving \(h_1=-1,\ h_2=-h_3=\pm1/\sqrt3\).
These give distinct pairs of bridge directions.

For \(q=t\), condition (1) reads \(1/A^2\ge9\), proving
the assertion for two repeated supports.

## 3. Field consequence without minimum cardinality

The quadratic approximation argument of
[057zzr](../large-stars/057zzr-two-bases-over-a-field.md)
also works here, even at a cut with repeated supports and
assuming only ray-criticality. More generally, for **any**
of the six-vertex exceptions of 049zk, keep the old set Q
fixed over a real subfield F. Then

* each isolated placement of the six vertices has degree
  at most two over F, and there are at most two such placements,
* each nonisolated placement is approximable by placements
  of degree at most two, retaining the entire graph.

Indeed let U,V be the two triangle conic matrices over F
as in 057zzr §1, rescaled to signature \((+,-,-)\).
A parametrisation \(X(a,b)\) of the first conic over F is
given in 057zzr §2 by taking lines through p. For a given
first bridge direction \(X(a,b)\), the second conic meets
its perpendicular plane exactly when
\[
                D(a,b)=X(a,b)^T V^{-1}X(a,b)\le0 .
\]
This follows from the sign of the determinant of the
restricted form and the presence of a negative direction
in every plane.

The difference here is that the binary quartic D might
vanish identically. In that case the second bridge
direction is always \(V^{-1}X(a,b)\), so all placements
have nearby parameters over F with all positions over F.
This uses openness of distinctness and of all the required
noncontacts at the given placement. The remaining four
slots are obtained by projection since the actual bridge
directions are distinct from the old rays.

Otherwise an isolated solution must be a multiple root
of D. At a strict inequality the two solutions in the
moving plane vary continuously, and at an endpoint both
converge to the unique solution there. As in 057zzr, a
multiple root has degree at most two. The other positions
follow over the same field. Approximation on any arc of
strict inequality uses parameters over F, then a single
quadratic step in the perpendicular plane.

In particular, at equality in (1) with \(R\ne0\), any
actual placement is already **over F**. A degree-two root
would have a distinct real conjugate giving another pair
of real bridge directions, contradicting uniqueness in §2.
For an uncolourable system one can therefore always choose
the six positions with at most a quadratic extension,
even when the given positions are not algebraic over F.

## 4. An application at the Yu–Oh set

Suppose Q contains the thirteen Yu–Oh rays Y. In the
six-vertex exception of 049zk, **at least one of the
forced supports lies outside Y**, including when there are
no repetitions.

To see this, each colouring of Y selects, up to a common
signed permutation, a subset of the four directions
\[
         a=(1,0,0),\quad b=(1,1,0),\quad
         c=(1,0,1),\quad d=(1,1,1).
\]
Indeed the three axes and the two unblocked plane pairs
require a,b,c and only the body diagonal d can be added.
Thus four forced supports in Y, counted with repetition,
must all come from these four directions.

For four distinct supports use [057zzq §1](../large-stars/057zzq-four-angles.md).
The sum of their squared cosines to any direction is at
most three. At \((2,1,1)\) the sum is \(55/18\).
For two distinct supports the smallest possible absolute
overlap among the four directions is \(1/2\), exceeding
the bound \(1/3\) of (1). For three distinct supports,
normalising the displayed vectors gives

| Triple | Maximum \(\eta^2\) over the repeated support | \(\lvert R\rvert\) |
|:---|---:|---:|
| a,b,c | 2 | \(1/2\) |
| a,b,d or a,c,d | 2 | \(1/(2\sqrt2)\) |
| b,c,d | 2 | \(1/4\) |

All three rows violate (1). This proves the assertion.
