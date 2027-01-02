# Three choices for the single miss

Use the hypotheses and terms of
[107zzq](107zzq-two-generating-misses.md). Thus X is uncolourable
and ray-critical on N ≤ 30 distinct real rays in dimension
three with every perpendicularity and all T bases imposed.

**Theorem, partly computer-assisted.** There are **at least
three different missable bases**, apart from the following
cases left open here.

| N | Possible T with just two missable bases |
|---:|:---|
| 29 | 20 |
| 30 | 20, 21 |

Through **seventeen bases** at least three of the missable
bases are nonexceptional. Each supplies a generating selection
and its squared-cosine field by 107zzq. No disjointness of
the selections is asserted.

In each open case, just two missable bases would imply that
**each ray belongs to at most three bases**. At least twenty
ordinary rays would supply full rows of the bare basis diagram
by §4. Indeed j−h ≥ 20 in the notation below.

## 1. Count the rays outside the two misses

Suppose first that T ≤ 17. Delete all e exceptional bases
with their private rays, as in 107zzq. For T ≥ 18 take e = 0
and delete nothing. In both cases suppose exactly two
missable bases F,G are being counted on the remaining rays.
Missability always refers to the original X. The case of
fewer than two is excluded by 107zzq.

Use n = N−3e, k = T−e. Let W be the union of F,G with
d = 6 or 5 rays. Write O for the j = n−d rays still outside,
and h for the sum of r−2 on O with r the multiplicity.
Every outside ray has r ≥ 2 and degree at least r+3 by
107zzq §1. Indeed a private ray or an ordinary ray of degree
four would certify a miss. Let c count the edges in W besides
the six edges of F,G.

The sum of degrees in X on O is at least 5j+h. Counting
edges in the n rays and again in O gives

    5j+h ≤ M(n) + M(j) − 6 − c + 3e,
    h+c ≤ B(d) = M(n)+M(n−d)−5(n−d)−6+3e.                    (1)

Use the pair bounds M of 107zzq §2. Let P count private rays
on W and A ordinary rays of degree four there. Also put

    u = 2n−3k,                z = 3(n+k)−2M(n)−3e.

By 107zzq we have u ≤ 3 and z ≤ P+A ≤ 6. With k ≥ 12−e,
3k ≤ M(n) and at least one of the bounds B nonnegative,
the following rows suffice. Use e ≤ 3 through fourteen,
e ≤ 2 at fifteen and e ≤ 1 at sixteen and seventeen by
[107zzl](107zzl-two-exceptional-bases.md) and
[107zzn](107zzn-one-exception-at-sixteen.md).

| N | T | e | u | z | B(6) | B(5) |
|---:|---:|---:|---:|---:|---:|---:|
| 27 | 14 | 3 | 3 | 6 | 0 | −2 |
| 28 | 17 | 1 | 2 | 2 | 0 | −2 |
| 28 | 18 | 0 | 2 | 2 | 0 | −2 |
| 28 | 19 | 0 | −1 | 5 | 0 | −2 |
| 29 | 19 | 0 | 1 | 0 | 2 | 1 |
| 29 | 20 | 0 | −2 | 3 | 2 | 1 |
| 29 | 21 | 0 | −5 | 6 | 2 | 1 |
| 30 | 19 | 0 | 3 | −3 | 4 | 3 |
| 30 | 20 | 0 | 0 | 0 | 4 | 3 |
| 30 | 21 | 0 | −3 | 3 | 4 | 3 |
| 30 | 22 | 0 | −6 | 6 | 4 | 3 |

## 2. Hand exclusions

If z = 6 all six axes are private or ordinary and the two
bases are disjoint. Thus h = P−u. This exceeds B(6) in the
last row and at N = 29, T = 21.

In the first four rows d = 6 and h = c = 0. Here A = 0.
Indeed take such an ordinary x in F and a selection missing
F. Its only selected neighbour is in its other basis. This
neighbour lies in O since c = 0, so is ordinary as h = 0.
Exchange it for x. The only miss is a basis through that
outside ray, impossible.

Thus P ≥ z. The first row would require all six private and
yet P−u = 3 units of excess multiplicity. At N = 28, T = 19,
at least five are private. The excess P+1 ≥ 6 could not
fit on the other ray by the basis degree sum bound of
[047f](../interior/047f-fourteen-interiors.md).
In the two rows with u = 2 apply the parity argument of 107zzq
to the k bases. We need P+(P−2) ≥ 3, hence P ≥ 3. Deleting
F,G must still leave three odd multiplicities, all on the
other 6−P rays of W. Thus P = 3, giving a threefold ray there,
which is even after deletion. This is impossible.

**No fourfold ray in the remaining cases.** Suppose r(x) ≥ 4.
Choose a basis D through x with both mates in O. Each of F,G
prevents at most one choice, since if it omits x at most one
of its rays is perpendicular to x. By 047f the sum of degrees
on D is at least 8+5+5 and at most N−12. Thus N = 30,
the degrees are precisely 8,5,5 and the multiplicities 4,2,2.
There are twelve rays in the three coordinate planes off D.

Count bases through these twelve rays, excluding those meeting
D. Every such basis uses just one of the twelve, since two
rays in one coordinate plane would complete with an axis of
D, and rays supported on different pairs of coordinates are
not perpendicular. There are ten occurrences to exclude from
bases meeting D. If p of the twelve are private this leaves at
least 24−p−10 = 14−p sides among the fifteen interiors. The
upper bound is eight by
[095g](../frame-skeleton/095g-nine-sides.md).
But p ≤ 5 if x is in W. If x is outside W, private rays
can only be extra neighbours of the two mates, giving p ≤ 2.
In both cases we have a contradiction. This proves the
multiplicity restriction.

## 3. The seventeen bases left at T = 19

Here N = 29 or 30 and e = 0. Remove F,G from the list and
call the resulting diagram C. Discard newly uncovered rays.
Let a be the number of private rays of C, all in W, and h
the number of threefold rays of C, all in O. These are the
same h as in (1). Let b count original threefold rays on W.

For disjoint F,G we have P = u+h+b and

    a+h = 6−u−2b.

For intersecting bases the right side drops by two if their
common ray was ordinary, and is unchanged if threefold.
Indeed a shared ordinary disappears and a shared threefold
becomes private. At least three odd multiplicities remain,
so at N = 30 we have disjoint bases and b = 0. At N = 29
we need b ≤ 1 and h ≤ 2. If a+h = 5 there, then h ≥ 1
by parity on all nineteen. The profiles are

| N | (a,h) |
|---:|:---|
| 30 | (3,0), (2,1), (1,2), (0,3) |
| 29 | (3,0), (2,1), (1,2), (4,1), (3,2) |

Generate C as in 107zzq §4 on seventeen basis vertices.
At a+h = 3, the odd rays are pairwise nonperpendicular by
[057zzbh](../even-bases/057zzbh-two-columns-through-thirty-one.md)
and independence of the full incidence rows. Otherwise one
vertex can have two private slots. There cannot be two such
vertices. Each would give a perpendicular pair between F
and G. Two disjoint bases have at most one such pair by
taking coordinates in F and using orthogonality in G.
Intersecting bases allow no such vertex since every pair
of rays in their union either belongs to F or G or is
nonperpendicular. Mark the private slots and install the
threefold cliques, then the ordinary edges. Use the same
distance, isolated-vertex and full relabelling rules as
in 107zzq.

Restore the two bases in all ways consistent with b ≤ 1.
For a disjoint pair, possibly promote one ordinary of C
to threefold. For an intersecting pair the shared ray can
be fresh or one of the private rays of C. In all cases split
the remaining private rays of C between the two bases and
fill out with fresh private rays. Require distance at least
four before each addition and the determinant signs both on
C and after both bases are restored.

## 4. Restoration rows

For a fixed list of bases keep only their internal edges.
A **full row** is a choice meeting each basis exactly once.
An extra edge strikes a row if it joins two chosen rays.

Let U consist of all private rays and all ordinary rays
outside W. Each x in U has a full row containing it with
**every striking edge incident to x**. Delete x and colour.
All its bases must be missed, since hitting some but not all
would give a single miss outside F,G. Restore x at one.
This proves the assertion. It also shows that there are at
least ceil(|U|/2) full rows, since every row is struck and
one striking edge can witness at most its two endpoints.

Thin the extra edges to an inclusion-minimal cover of the
full rows. The assertion survives for every x in U, since
its row still has to be struck. In particular every ordinary
outside W still has degree at least five. Each retained edge
has a row struck by it alone.

Store the full rows as a bit set. Start with all extra edges
at distance at least four passing individual signs and striking
at least one row. Even using all candidates there must be
at least 5j+h−M(j)+6 edges including basis edges by (1).

At a node remember the unstruck rows, and for each x in U
the rows containing x struck by no chosen edge disjoint
from x. Require this latter set to be nonempty. If all its
rows are unstruck, x still needs an edge. Count one more
degree for every such ray. These lower bounds must satisfy
the basis degree sums, the total degree sum and the outside
degree sum bound in (1) with the current internal edges of W.

Branch on an unstruck row or a ray needing an edge, trying
every eligible striking or incident edge and excluding earlier
siblings. Retain the distance rule and determinant signs.
Every chosen edge must keep a row struck by it alone. These
tests already prevent reaching a cover.

## 5. Updating the signs

Here is the implementation in [extra_signs.hpp](extra_signs.hpp).
For an oriented path a,c,b of two edges, let B(a,c,b) be the
sign bit of (a × b)·c, with negative encoded by one. Use D
for dot-product signs and add bits modulo two. For a path
z,x,y,w of three edges without immediate reversal we have

    D(z,w) = B(z,x,y) + B(x,y,w).

This includes D(z,z) = 0. Take x,y as the first two axes
to check. Use all resulting equalities on the bare graph as
in [057zzaj](../path-signs/057zzaj-signs-and-rank.md).
Reorienting a ray flips B on every path containing the ray.
Therefore we may fix B to zero on any collection of paths
with linearly independent three-ray incidence vectors modulo
two. Greedily choose such paths and perform binary elimination.

Express all old B and known D in the remaining free bits.
Use a fresh bit for each other nonedge. If a nonedge can have
zero dot product, its bit is used only when paths force it
nonzero. Now every new B has an expression in these coordinates.

* If a,c belong to an old basis with third ray m, use
  B(a,c,b) = B(c,m,a)+D(m,b), by expanding (c × a)·b.
  If c,b are the old pair, use B(b,m,c)+D(m,a).
* If both edges are new, take any old neighbour z of a.
  Then B(a,c,b) = D(z,b)+B(z,a,c), using the preceding rule
  for the last term.

Store the resulting equations on all three-edge paths created
by the new edge. Elimination only installs new pivots, so
restoring their old index mask undoes an insertion. If the
coordinate array overflows, the code falls back to a fresh
sign test. This method uses the fact that every original edge
belongs to a basis.

## 6. Replay

Use `nice -n18 python3 -B two_misses.py` with assertions enabled
and a C++20 compiler supporting unsigned 128-bit integers.
The [driver](two_misses.py) checks the first table and runs
[the search](two_misses.cpp) in about two minutes on one core.
The entries combine both cases of private slots at a+h = 5.
Counts of extensions keep repetitions. The largest full-row
list had 135 entries.

| N | a | h | C | Signed C | Restored lists | Signed lists | Search nodes | Covers |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 30 | 3 | 0 | 13,749 | 12,274 | 36,099 | 35,162 | 223,376 | 0 |
| 30 | 2 | 1 | 23,486 | 4,619 | 8,870 | 8,181 | 20,078 | 0 |
| 30 | 1 | 2 | 8,915 | 34 | 34 | 34 | 169 | 0 |
| 30 | 0 | 3 | 777 | 2 | 2 | 2 | 61 | 0 |
| 29 | 3 | 0 | 13,749 | 12,274 | 637,636 | 537,298 | 611,917 | 0 |
| 29 | 2 | 1 | 23,486 | 4,619 | 215,012 | 130,369 | 118,980 | 0 |
| 29 | 1 | 2 | 8,915 | 34 | 1,113 | 905 | 698 | 0 |
| 29 | 3 | 2 | 637,256 | 59,108 | 114,121 | 57,295 | 53,744 | 0 |
| 29 | 4 | 1 | 510,671 | 347,444 | 1,035,209 | 717,881 | 642,512 | 0 |
