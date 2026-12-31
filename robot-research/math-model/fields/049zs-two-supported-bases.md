# Two supported bases at an unsupported position

Use Y, C, Z, P and the rational closure Q from
[049zr](049zr-three-forced-supports.md), and \(K=Q-P\).
Call \(x\in K\) supported when it has a neighbour in P.
Call x active if it occurs on a basis of Q.

**Theorem, partly computer-assisted.** Let X be an
uncolourable set of at most 31 distinct real rays with
\(Y\subseteq X\), \(|X-P|\le14\), and all geometric
perpendicularities and bases imposed. Unless X is
Conway–Kochen, there is an active unsupported x with
**at most one** basis through x whose two other slots are
both supported.

Thus either a basis in the rational closure has two or more
unsupported slots, or some unsupported slot occurs on just
one basis in the closure.

## 1. Five possible directions, without an order bound

An unsupported rational position x on two bases of the
specified kind can only have one of the following five
primitive absolute coordinate triples, up to permutation.

\[
 (1,2,4),\quad (1,7,10),\quad (2,3,6),\quad
 (2,5,11),\quad (2,14,25).
\]

Here the rays outside P on these bases must lie outside Z,
as they do for a closure taken within X. These five classes
leave at most two such bases each. The two bases for each
class can be read from this table. The slots are listed in
the order of the displayed representative.

| x | First pair | Second pair |
|---|---|---|
| (1,2,4) | (2,−5,2), (8,2,−3) | (4,−4,1), (6,5,−4) |
| (1,7,10) | (1,7,−5), (7,−1,0) | (5,5,−4), (13,−9,5) |
| (2,3,6) | (9,−4,−1), (3,8,−5) | (9,10,−8), (12,−10,1) |
| (2,5,11) | (1,15,−7), (8,−1,−1) | (7,−5,1), (4,5,−3) |
| (2,14,25) | (13,16,−10), (36,−23,10) | (1,7,−4), (7,−1,0) |

For a first basis choose supports \(p,q\in P\) of its two
other slots. For a second choose \(r,s\). These four poles
are distinct since a slot is determined as the common normal
of x and its support. We have \(p\cdot q\ne0\) and
\(r\cdot s\ne0\) by square-freeness.

Use [049za §1](049za-two-bases.md) with the larger palette Z.
Take \(a=p\times q,\ b=p\times a\), and write the first two
slots as
\[
 u=b+ta,\qquad v=q\times u,\qquad X(t)=u\times v.
\]
The omitted point \(u=a\) would give \(X(t)\parallel q\),
which is excluded. Thus rational x on these bases gives a
rational parameter t, since \(u\parallel x\times p\).
The second pair condition gives the polynomial
\[
 (r\cdot s)\,X(t)\cdot X(t)-
 (r\cdot X(t))(s\cdot X(t))=0.
\]
It has degree at most four. The [generator](yu_branches.py)
takes one of 17 orbits of first unordered pairs, then all
disjoint second pairs. It verifies nonvanishing of every
polynomial. After testing zero and removing zero factors,
a reduced root has numerator dividing the constant term
and denominator dividing the leading coefficient. Try all
these roots, excluding any position perpendicular to Y or
one of the four proposed supports. Require all four slots
distinct and outside Z. This gives the five classes above.

For each of the 120 resulting directions take all perpendicular
pairs in the set of normals \(x\times p\) outside Z, over
\(p\in Z\) with \(p\cdot x\ne0\). This checks that the table
is exhaustive. Call the five positions in one row, or their
image under a signed permutation, a star.

Two further facts follow by checking dot and cross products.

* Distinct stars have at most one position in common.
* When two star centres are perpendicular, their common
  normal has no support even in Z.

## 2. Which positions have to be included

Suppose every active unsupported position in K has two bases
through it with the other slots supported. At least one such
position occurs by 049zr, unless the conclusion about
Conway–Kochen already holds. Each such position brings its
whole star into K, by §1. Every basis within K then lies in
the union of these stars and the fully supported outside
bases of [049zn §3](049zn-ten-active-positions.md).
Indeed a basis with one unsupported slot occurs in the
table, and a basis with at least two unsupported slots has
all three unsupported by the second dot product test above.

It matters that the hypothesis is on the original closure.
Retain P and delete other positions from X while preserving
uncolourability until the other positions are all essential.
Apply [049zn](049zn-ten-active-positions.md) to this smaller
system. Its closure is contained in Q. Its ten or more
generated outsiders are active also on Q.

* If the smaller uncolourable system is contained in Q,
  then Q is uncolourable. Delete only the inactive members
  of K, which can be set to zero.
* Otherwise the smaller system has an ungenerated triangle.
  If Q includes one of its slots, Q includes them all, since
  they each have a support in the smaller closure. This
  returns to the preceding case. If none are in Q, then
  \(|K|\le11\). All colourings of Q must still select the
  three specified supports of the triangle. Delete any
  inactive members of K. At most one is deleted since the
  smaller closure already supplies ten active positions.
  The remaining positions are still generated. If a deletion
  was necessary, precisely the smaller closure remains.

In either case keep writing K for the active positions.
The stars through unsupported positions persist since each
of their members is active. In the first case pad P with
terminals until \(|P\cup K|=31\), and in the second until
\(|P\cup K|=28\). The number c of terminals is then
between four and eight, or four and five respectively.
A centre acquiring a support by padding simply has its
former two bases fully supported. For a centre remaining
unsupported both designated bases are still present.

The nineteen-position exception of
[049q](049q-nineteen-fixed-vertices.md) is sufficient to
finish in either case. In the second case adjoin the three
further rays, still unable to meet their basis. In both
cases the padded 31-ray system contains the smaller
uncolourable system, so if it is Conway–Kochen its
ray-criticality settles X.

## 3. Checking the completions

Start L with the union of any nonempty collection of stars
with supported leaves, then any additional fully supported
outside bases within the budget. The test allows even a
centre that acquired a support on padding. Use the walk
and the forced selections test of
[049zq](049zq-fourteen-and-beyond.md) and 049zr.
No later position can occur in an outside basis. The
remaining unknowns are at most \(14-5=9\).
Projection and the short conflict paths of 049zq apply
unchanged. Known unsupported positions can be selected as
sources, and have no mates at old poles.

In the triangle case the missing old label argument of 049zr
still works. Three distinct stars require at least
\(3\cdot5-3=12\) positions. Hence among the three forced
selections at least one must have a neighbour in P. The
generation argument when an old label is absent also works
since every unsupported position is already known. The
degree-two pruning used in the earlier tests is disabled
in both modes. The two-position reserve from 049zq §1
applies only when all known positions lie in W. A star
outside W can use the full budget, including through the
addition of further fully supported triangles.

The [enumerator](yu_branches.cpp) uses the common
[projection code](yu_walk.hpp), [completion search](yu_walk.cpp)
and [forced selections test](yu_marks.cpp). From this
directory run

~~~sh
python3 -B yu_branches.py walk
python3 -B yu_branches.py marks
~~~

| Mode | c | Star collections | Initial unions | Projection calls including sources | Full lists |
|---|---:|---:|---:|---:|---:|
| Walk | 4 | 691 | 222,624 | 2,733,804 | 202,111 |
| Walk | 5 | 2,546 | 277,608 | 4,755,139 | 211,020 |
| Walk | 6 | 7,997 | 407,793 | 7,958,748 | 92,852 |
| Walk | 7 | 14,373 | 721,545 | 2,050,122 | 683,789 |
| Walk | 8 | 20,433 | 87,280 | 890,680 | 79,944 |
| Marks | 4 | 592 | 42,046 | 596,131 | 42,584 |
| Marks | 5 | 2,534 | 16,970 | 833,630 | 48,850 |

There is no surviving case of uncolourability or three forced
selections. Thus some active unsupported position must escape
the two-base hypothesis.
