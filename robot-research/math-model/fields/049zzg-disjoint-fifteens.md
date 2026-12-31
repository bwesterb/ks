# Two disjoint failures of proper three-colouring

Use covered real ray families in dimension three, with every
perpendicular pair an edge and every perpendicular triple a
basis. Let Y be Yu–Oh and B the fifteen-ray cubic obstruction
of [049zzd](049zzd-uncovered-fifteen.md).

**Theorem, partly computer-assisted.** No covered family of
at most 31 rays can contain disjoint copies of **Y and B** or
of **B and B**. This needs no uncolourability hypothesis.
Consequently in a covered uncolourable family through order
31 there cannot be two disjoint failures of proper
three-colouring each of size at most fifteen. For two
arbitrary disjoint failures at least one must require
**sixteen** rays even after minimising them separately.

Indeed 049zzd gives exactly two possible smaller critical
subfamilies and [049zzf](049zzf-unique-yu-oh.md) excludes
two copies of Y. The remaining minimal size pairs are

    13 + (16, 17, 18)
    15 + 16.

## 1. Angular facts on B

Write \(c(a,b)\) for squared cosine. A **terminal** of a
family means a missing common normal of one of its
perpendicular pairs. Put T for the fifteen terminals of B
and \(P=B\cup T\). By 049zzd every exterior ray meets at
most two members of B at right angles. In particular every
terminal completes just one edge.

The checks below are in [critical_pairs.py](critical_pairs.py).
Run with Python 3 and assertions enabled. All arithmetic
is exact over the cubic field from 049zzd, in its scaled
coordinate basis.

1. For distinct members of P the only rational squared
   cosines are 0 and \(1/2\). Between terminals the only
   rational one is 0. There are exactly two perpendicular
   pairs in T.
2. Let x be an exterior ray perpendicular to two members
   \(a,b\) of B. Put \(D_x=\{x,x\times a,x\times b\}\),
   using geometric common normals. For \(u\in P,\ v\in D_x\),
   the squared cosine \(c(u,v)\) avoids the set
   \[
        W=\{1,4,8,16,25,32\}/36 .
   \]
   For terminals x this follows from the first check since
   \(D_x\subseteq P\), also allowing equality of the two rays.
   Otherwise there are sixteen choices of x, obtained by
   crossing nonperpendicular pairs and excluding old rays.
3. For an ordered perpendicular pair \(i,j\) of T, the
   corresponding two edges in B together meet three of
   its six uncovered labels. For each of the other three
   labels k one has
   \[
          9c(i,k)+8c(j,k)\ne8 .
   \]

## 2. B and Yu–Oh

Suppose first that Y and B are disjoint in the family.
Call their union old. There are at most three further rays.
Each touches at most one body diagonal of Y since any two
body diagonals have an old common normal. Thus at least
one body is covered by an old basis.

The terminals C of Y are the twelve signed permutations of
\((1,1,2)\) up to sign. Each meets precisely one body and
one face diagonal at right angles. For a body y let
\(L_y\) comprise y and its three terminals. Directly from
these coordinates, for different bodies \(y,z\) and
\(u\in L_y,\ v\in L_z\), one has \(c(u,v)\in W\).

A body y covered by an old basis gives a coincidence
\(u\in L_y\cap P\). Indeed either y is a terminal of B
or a terminal of y belongs to B. By check 1 there can be
only **one** body with such a basis. Consequently the three
further rays all occur, one for each remaining body z,
with its other partner old.

Each further ray x touches **at most one** member of B.
Otherwise let the two members be \(a,b\). If the old
partner of z is in Y, then \(x\in L_z\). If it is in B,
then z is the common normal of x and a or b. In either
case \(D_x\) meets \(L_z\), contradicting check 2 against u.
Thus at least three of the six uncovered labels of B must
be covered by old bases.

Count the old crossing bases by their coincidences in
\(C\cap B\) and \(Y\cap T\). These types cannot coexist.
For a terminal in \(C\cap B\) and a ray in \(Y\cap T\)
the squared cosine is rational. Check 1 allows 0 or \(1/2\).
A member of C and a member of Y never have squared cosine
\(1/2\), by their coordinates. At 0 their common normal
would belong to Y and to B, impossible.

All coincidences in \(C\cap B\) must serve the same body y.
Two different terminals at y have squared cosine \(1/4\),
so check 1 allows at most one such coincidence. It would
cover only one B label. We are therefore in the other case,
with all coincidences in \(Y\cap T\). These are pairwise
perpendicular by check 1, so at most two occur. To cover
three labels at least two are required. Denote the two by
\(i=y\) and j, a face diagonal of Y.

By check 3 exactly three labels of B remain to be covered,
one by each of the three further rays x. Each x must
therefore complete a basis with its body z and its B label k.
Indeed the covering bases of both z and k must use x and
one old partner, since x is the only further ray touching
either. On the B side k is the only possible partner for z
in B. If instead x were a terminal of z, any partner for k
in Y would identify k with the other Y neighbour of x, and
any partner in B would give x two contacts there.

Take z to be the other body perpendicular to j. In the
orthonormal frame along \(i,j,i\times j\) its squared
coordinates are \(1/9,0,8/9\). The condition \(z\perp k\)
therefore gives
\[
 c(i,k)=8(1-c(i,k)-c(j,k)),
\]
contradicting check 3.

## 3. Two cubic fifteens

There is at most one further ray outside these two copies.
It touches at most two members of the first copy. Thus at
least four of the first copy's six uncovered labels would
need coverage by crossing bases in the union.

Each such basis gives a coincidence between a terminal of
one copy and a ray of the other. On the first side mark
the uncovered labels served by this coincidence. For a
terminal these are the uncovered ends of its edge. For a
ray it is the ray itself if uncovered. Keep the 300 possible
coincidences which serve at least one label on the first side.

Simultaneous coincidences use distinct labels on each side.
Each pair preserves its squared cosine between the two
coordinate systems. Enumerate subsets subject to just
these conditions, appending candidates in increasing order
compatible with all earlier choices. The counts by size
from zero through five are

    1, 300, 1024, 216, 54, 4.

No subset serves more than **three** uncovered labels of
the first copy. This finishes the proof.
