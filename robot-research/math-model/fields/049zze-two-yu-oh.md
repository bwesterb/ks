# Two Yu–Oh copies in a covered family

All rays are distinct real lines in dimension three. A family is
covered if each ray belongs to a perpendicular triple of its own
rays. A colouring here is a KS colouring. Write Y for the thirteen
Yu–Oh rays, represented by the nonzero sign triples in
\(\{-1,0,1\}^3\) up to sign.

**Theorem, partly computer-assisted.** Suppose a covered
uncolourable family X of at most 31 rays contains two distinct
copies of Y. Then the copies **intersect in three rays**.
There is just one possible relative position up to orthogonal
transformation and interchange. The copies are \(A=Y,\ B=RY\)
where

\[
 R=\frac12
 \begin{pmatrix}
 -\sqrt2 & 1 & -1\\
 -\sqrt2 & -1 & 1\\
 0 & \sqrt2 & \sqrt2
 \end{pmatrix}.
\]

The union U has 23 rays. The four rays of U uncovered inside U
are the pairs

\[
   P=(1,-1,\pm1),\qquad D=(1,-3\pm2\sqrt2,0).
\]

Let S be the four common normals of a member of P and a member
of D. Then \(|X|\ge30+|X\cap S|\). In particular \(|X\cap S|\le1\).
The result reduces the question to this one position and these
small extension budgets.

Consequently two **disjoint** copies of Y are impossible
through 31. By [049zzd](049zzd-uncovered-fifteen.md), if X
contains two disjoint failures of proper three-colouring, they
contain minimal failures of sizes

    13 + (15, 16, 17, 18)
    15 + (15, 16).

The proof uses coverage of X only for the eight body diagonal
occurrences of its two copies. No criticality is assumed.

## 1. Why the relative position has only finitely many choices

Use \(C\) for the twelve signed permutations of \((1,1,2)\) up to
sign and \(Z=Y\cup C\). Attach subscripts A and B to refer to
the two copies. The following facts follow directly by taking
cross products and dot products.

1. The four body diagonals, those with three nonzero coordinates,
   are the only rays of Y on no basis in Y. An exterior ray is
   perpendicular to at most one body, since the common
   normal of two bodies lies in Y.
2. An exterior ray perpendicular to two members of Y belongs to
   C. Each member of C is perpendicular to just two members of Y,
   a body and a face diagonal, themselves perpendicular. No two
   members of C are perpendicular.
3. Every ray of Z has at least two perpendicular neighbours in Z.

Write \(t=|A\cap B|\), so there are at most \(5+t\) exterior rays
outside \(U=A\cup B\). Call a coincidence a member of
\(Z_A\cap Z_B\). We first prove that at least one of the
following two descriptions applies.

* There is a coincidence a and a perpendicular pair
  \(p\in Z_A,\ q\in Z_B\) with both rays distinct from a.
* The copies have a common signed permutation of \((1,2,3)\)
  in their respective coordinates. Perpendicular to this ray
  there are \(p\in C_A\) and a body \(q\in B\) with
  \(p\perp q\).

### At least one coincidence

With two or more, choose a and take the second coincidence as
p. Fact 3 supplies q. Suppose now there is exactly one, a.
Disregard bodies already covered by bases of U. A basis of U
using both copies requires a coincidence, since two members
of one copy have their common normal in its Z.

* For \(a\in A\cap B\) there is no crossing basis beyond the
  two internal families. If a is a body of both, reserve one
  exterior ray for it. This exterior ray cannot touch any
  further body by fact 1. Six bodies remain with at most five
  exterior rays. Otherwise at least seven bodies distinct
  from a remain with at most six exterior rays.
* For \(a\in A\cap C_B\) or the reverse, the one crossing
  basis at a covers at most two bodies. At least six bodies
  distinct from a remain with at most five exterior rays.
* For \(a\in C_A\cap C_B\) discard a from the exterior pool
  if present, and in that event also discard the two bodies
  it can meet. Again at least six bodies remain, with at most
  five exterior rays.

In every case assign a covering basis to each remaining body.
If d assigned bases use two exterior rays, counted once per
body assignment, the total demand is the number of bodies
plus d. Each exterior ray meets at most one body per copy.
Hence **more than d** exterior rays are assigned on both
sides. At most d can occur on assignments using two exterior
rays on both sides, by counting their two incidences.

Take a ray x assigned to bodies \(y\in A,\ z\in B\), with a
basis \(x,y,u\) and \(u\in U\), exchanging sides if needed.
If \(u\in A\), then \(x\in C_A\) and \(x\perp z\) gives the
required pair. For \(u\in B\), either \(u=z\), giving
\(y\perp z\), or \(x\in C_B\), giving \(y\perp x\).
The discarded labels ensure both rays are distinct from a.

### No coincidence

Now \(t=0\). All eight bodies require coverage, and there are at
most five exterior rays. For each body choose a basis using one
exterior ray if possible, otherwise two. Say the assignment is
single or double accordingly. Each copy has at most one double.

If a ray x serves two bodies \(y\in A,\ z\in B\) and y has a
single assignment \(x,y,u\), consider first \(u\in B\). For
\(u\ne z\), x meets two members of B. By fact 2 the other
member z is the common normal of x and u, forcing \(y=z\).
Thus \(u=z\), giving \(y\perp z\) and also a single assignment
available at z. In the other case \(u\in A\), we have
\(x\in C_A\). We obtain the following rules.

* Two singles sharing x require \(y\perp z\). Otherwise
  \(x\in C_A\cap C_B\).
* A single at y sharing x with a double at z requires
  \(x\in C_A\). The double can therefore share at most one
  of its two rays with singles by fact 2.

If there are no doubles, at least three singles on each side
are matched by shared rays. With one double there are at least
four shared rays, so the same conclusion holds. With a double
on each side all five rays are shared, at most one between the
doubles by uniqueness of the common normal. Thus either three
singles are matched or there is exactly one ray shared between
the doubles and one of each kind shared between a single and a
double.

Three matched singles are impossible here. Every permutation of
the four body rays is induced by a signed permutation of the
coordinates. After relabelling and choosing the overall sign,
a proper rotation L takes the first three body rays to rays
perpendicular to themselves. For a unit direction v of its
axis and the cosine c of its angle this gives

\[
   0=c+(1-c)(v\cdot u_i)^2,\quad i=1,2,3,
\]

where \(u_i\) are the corresponding unit body vectors, oriented
as three vertices of a regular tetrahedron. Thus their three
axis projections have equal absolute value. There are four
possible axis lines by solving the independent linear system
with the four relative sign choices. The three coordinate axes
and the fourth body ray all work, hence exhaust them. But L
fixes its axis, giving a coincidence.

In the last case let x be the ray shared by doubled bodies
\(y\in A,\ z\in B\). Their bases are \(x,y,f\) and \(x,z,h\)
where \(f\in C_B,\ h\in C_A\). In A coordinates,
\(x=y\times h\) up to scale. This is either a face diagonal or
a signed permutation of \((1,2,3)\), by taking \(y=(1,1,1)\)
and the twelve possibilities for h. A face diagonal is
excluded since x is exterior. The same holds in B coordinates.
The pair \(h\perp z\) gives the second description.

## 2. Exact enumeration of the relative positions

Run [two_yu_oh.py](two_yu_oh.py) with Python 3 and assertions
enabled. Only the standard library is needed.

In coordinates of A write z for the aligned ray, p for the
contact ray. In B write v for the aligned ray, q for the
contact ray. In the first description take one z of each
norm type in Z, and for p take representatives under the
stabiliser of z in the signed permutation group. Do the
same independently in B and allow interchange. In the second
description take \(z=v=(1,2,3)\), using all appropriate p,q.

Here are explicit formulae for the matrices. Seek a similarity
L scaled so that \(Lv=z\), allowing either orientation. Put

\[
 \begin{aligned}
 a&=z^2,\ d=z\cdot p,\ \lambda=a p^2-d^2,\\
 b&=v^2,\ e=v\cdot q,\ \mu=b q^2-e^2,\\
 u&=ap-dz,\quad n=z\times p,\\
 w&=bq-ev,\quad m=v\times q .
 \end{aligned}
\]

The notation \(z^2\) means squared Euclidean norm. Write
\(Lq=(e/b)z+r u+s n\). The conditions \(p\perp Lq\) and
\((Lq)^2=(a/b)q^2\) give

\[
   r=-de/(b\lambda),\qquad
   s^2=\frac{a\mu}{b^2\lambda}-ar^2.
\]

Discard negative squares and try both signs for s. The remaining
choice is the orientation sign \(\epsilon=\pm1\), giving

\[
   L=\frac{zv^\top}{b}+\frac{(r u+s n)w^\top}{\mu}
       +\epsilon\sqrt{b/a}\,\frac{(a r n-s u)m^\top}{\mu}.
\]

Indeed \(w\) maps to \(b(ru+sn)\) and the image of m
follows by the cross product rule. Each matrix needs at
most two independent square roots. The calculation uses
integer coefficients of the distinct squarefree radicals,
clearing common denominators. For a ray vector it makes the
first nonzero entry rational by multiplication by the other
conjugates, then divides the coefficient list by its signed
gcd. Thus comparisons and perpendicularity tests are exact.

The code discards duplicates up to row and column permutations,
signs and transposition. It can leave some duplicates. For
clarity, if two orthogonal matrices have equal entrywise
absolute values, equality holds up to row and column signs.
On the support of any two rows the overlapping entries number
zero, two or three. When there are two or three, the signs of
the products are fixed up to simultaneous reversal by their
zero sum. Thus the entrywise sign ratios multiply to one
around any four-cycle in the bipartite support graph. A
chordless six-cycle would give two rows overlapping in just
one place, impossible. This proves consistency of row and
column signs by propagating them along a spanning forest.

## 3. Coverage reduces the remaining budget

For each U let F consist of the body labels still uncovered
in U. Let S consist of common normals outside U of two
distinct members of F. Each ray outside U touches at most
two members of F, since it can touch at most one body per
copy. Enumerate \(J=X\cap S\) and put \(W=U\cup J\).
Let \(F'\) list the labels of F still uncovered in W. Each
needs at least one further ray, and these further rays belong
to at most one such label. Thus

\[
   s=31-|W|-|F'|
\]

must be nonnegative. The test in the program keeps track of
coverage by a member of J with one old neighbour, or by two
members of J. It prunes a branch only when the number of
uncovered labels exceeds twice the residual capacity.

The table counts retained matrix representatives by t and
maximum s, omitting the identical pair of copies. A dash in
the maximum means no J fits. In all there are 614 matrices
before omitting the identical pair.

| t | No J | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 449 | 1 | 2 | 0 | 0 | 0 |
| 1 | 131 | 9 | 0 | 4 | 0 | 0 |
| 2 | 0 | 6 | 2 | 0 | 0 | 0 |
| 3 | 0 | 0 | 0 | 4 | 0 | 2 |
| 4 | 0 | 0 | 0 | 1 | 0 | 0 |
| 5 | 0 | 0 | 0 | 2 | 0 | 0 |

Over all matrices and J there are respectively
\(723,132,23,8,2\) records with \(s=0,1,2,3,4\).
The two matrices allowing \(s\ge3\) represent precisely the
displayed R, checked by comparing normalised squared entries
up to row and column permutations. In both \(|S|=4\), all
four uncovered labels stay uncovered in W, and \(s=4-|J|\).

## 4. Checking two spare positions

We now exclude every record with actual spare budget
\(|X|-|W|-|F'|\le2\). This only concerns the ten records with
\(s>2\) when the order of X is smaller than 31.

If \(s=0\), adjoin all common normals to pairs of perpendicular
rays of W involving a label of \(F'\). The resulting set
contains X. The program finds a colouring.

Otherwise, enlarge W to Q by repeatedly adjoining the common
normal of each perpendicular pair already present. The checker
verifies that this stabilises. It is enough to colour
\(X\cup Q\), regardless of the order of this larger family.

For each label \(p\in F'\) choose a covering basis. If the
basis uses a member of W besides p, its third ray belongs to Q.
Otherwise it uses a pair of exterior rays in the plane normal
to p. Both belong to Q or both lie outside Q. Charge one unit
for each such pair outside Q, and one unit for each remaining
individual ray outside Q. The pairs are disjoint by definition
of S and J. Each label not charged a pair already used at least
one distinct member of \(X\setminus W\) inside Q. Thus total
charge is at most \(|X|-|W|-|F'|\).

A pair \(x,y\) at p outside Q is determined as soon as x
has any additional neighbour q in Q. Indeed
\(x=p\times q,\ y=p\times x\). Call such a pair determined,
allowing exchange of x and y. With at most two charged units
these are all the tests needed.

* **One individual** has no basis with two members of Q, so
  may be omitted. **Two individuals** need only be tested
  when they form a pair at some p in Q. If one endpoint has
  no other contact with Q, use that endpoint when p is omitted
  and neither when p is selected. Otherwise both endpoints
  have additional contacts. This is a finite list.
* **One charged pair** alone is handled in the same way, at
  the specified p. With another charged unit, a pair which
  is not determined can be discarded. There is at most one
  edge from it to the other unit, by the four-cycle test and
  uniqueness of the common normal. Restore the pair using the
  endpoint without that edge when p is omitted. There is no
  additional basis using a discarded endpoint, since its only
  possible neighbour in Q is p and the other unit cannot
  supply two neighbours.
* **One determined pair and an individual** need a further
  test only when the individual is on a basis. Such a basis
  uses an endpoint of the pair and a neighbour of that
  endpoint in Q. This gives another finite list.
* **Two determined pairs** are tested by direct products of
  their two lists.

To check a configuration the program enumerates independent
selections on Q by branching at an unsatisfied triple, stopping
at the first point on each branch where all triples are hit.
Unused vertices are then assigned zero. Using this subfamily
of colourings is sufficient since the check always succeeds.
For each subset of the at most four further positions, retain
only compatible selections on Q, imposing all pairs and triples
including those on the further positions. This gives 165
positive-budget records and \(3762,3180,135196\) tests with
two, three and four further rays. Every test has a selection.

Consequently any remaining case needs at least three units.
Since the displayed geometry has \(|U|=23\) and \(|F'|=4\),
this yields \(|X|\ge30+|J|\) as claimed.
