# Exact ray and base costs of three-terminal clauses

A type records the bit strings on marked rays which extend to a
colouring, as in the [original paper](../../../paper/main.tex#L649).
Here a colouring selects an independent set hitting every basis.
We count **all** geometric perpendicularities and bases of a finite
set of distinct real rays in dimension three. The terminals need
not be coplanar. Their own rays count toward the total.

**Theorem, partly computer-assisted.** The following bounds are sharp,
up to permuting the three marks. A single missing string means that
each of the other seven strings occurs. In the first four rows the
two minima are attained together with integer coordinates.

| Missing strings | Least rays | Least bases | Extra pairs in the example at minimum rays |
|:---|---:|---:|---:|
| 111 | 6 | 1 | 3 |
| 110 | 5 | 1 | 2 |
| 100 | 7 | 2 | 3 |
| 000 | **14** | **5** | 8 |
| 000 and 111 | **15** | **6** | 3, at eight bases |

The last row is the **not-all-equal** relation. Its exact trade-off
is **(15 rays, 8 bases) or (17 rays, 6 bases)**. Every instance
meets both numbers in at least one of these two alternatives.
At fifteen rays the marked graph and placement are unique up to
relabelling and orthogonal transformation. The field of squared
cosines is cubic. At seventeen rays we give a six-base placement
over a quadratic field.

For example, if the type on three terminals has all four bit strings
on each pair and omits 000, then **at least fourteen rays and five
bases are necessary**. Indeed 100, 010, 001 are necessary by the
pair projections. If 111 is absent, the three weight-two strings are
also necessary. If 111 is present, some weight-two strings might be
absent. The lower bound below covers these cases as well. If the
terminals lie in one plane the corresponding minimum is twenty rays
by [053](../plane-types/053-coplanar-clauses.md).

## 1. Three short clauses

Full pair projections imply pairwise nonorthogonal terminals.

* To exclude 111, an entire base must be outside the terminals.
  Otherwise selecting just the three would work. This needs six
  rays. Take the coordinate axes and mark (0,1,1), (1,0,1), (1,2,0).
* To exclude 110, the last terminal must occur in a base avoiding
  the first two. Otherwise selecting just the first two would work.
  Take the axes and mark (0,1,1), (1,0,1) and the third axis.
* To exclude 100, with terminals x,y,z, both y and z must occur
  in bases avoiding x. Otherwise a colouring realising 1 on x and
  0 on the other terminal can be modified by setting the unused
  terminal to zero. This requires two distinct bases. On at most
  six rays, deleting x leaves at most five. The two bases must
  meet at a ray b, with no room for any other base there. Write
  them as (y,a,b) and (z,c,b). Select x and b if possible.
  If x is perpendicular to b, select x,a,c. Indeed x cannot also
  be perpendicular to a or c, and a,c cannot be perpendicular
  since a,b already have y as unique common perpendicular.
  For equality take the axes and the base (1,1,−1), (1,0,1),
  (−1,2,1). Mark (0,1,1), the third axis and (−1,2,1).

In each case the indicated set includes the marks. The checker
verifies the entire type, including every positive example.

## 2. A five-base integer example for excluding 000

Here are the rays, marked at **0,10,13**.

| Label | Coordinates | Label | Coordinates |
|---:|:---|---:|:---|
| 0 | (1,0,0) | 7 | (−1,2,1) |
| 1 | (0,1,0) | 8 | (1,0,−3) |
| 2 | (0,0,1) | 9 | (3,1,1) |
| 3 | (0,1,1) | 10 | (3,−10,1) |
| 4 | (0,−1,1) | 11 | (−1,−3,0) |
| 5 | (1,0,1) | 12 | (−3,1,−1) |
| 6 | (1,1,−1) | 13 | (3,−1,−10) |

The bases are 012, 034, 567, (8,9,10), (11,12,13).
The extra pairs are

    1–5, 1–8, 2–11, 3–6, 3–12, 4–9, 7–9, 8–12.

If the marked rays are all zero, choose one of 1,2 and one of 3,4.
Choosing 1 forces 9, then 3, leaving no choice in 567. Choosing 2
forces 12, then 4, then 8, conflicting with 12. All seven other
assignments extend by the exact check.

With four bases or fewer, deleting three pairwise nonorthogonal
marks leaves at least two available rays in every base. The
[hand lemma of 027e](../zero-arcs/027e-propagating-margins.md)
gives an independent transversal. This proves the five-base lower
bound even for a list of required bases.

For the six-base not-all-equal example let 19t²−99t−1 = 0. Add

    (0,1,t),   (−10t−1,−3t,3),   (3(1+t²),−t(10t+1),10t+1).

They form an orthogonal basis. The only new outside contacts
are to 0,10,13 respectively, so this deletes precisely 111.

## 3. A finite test for the ray minimum

A ray outside all bases can always be assigned zero after deletion.
If it is marked, 000 follows by assigning the other two zeros,
using full pair projections. If it is unmarked, deletion preserves
the type. Hence for a minimum example every vertex is in a triangle.
The perpendicularity graph contains no four-cycle since any two rays
have a unique common perpendicular.

Use the generator of [051g](../connectivity/051g-low-degree-mates.md)
to generate these triangle-covered square-free graphs. It adds
triangles, then extra edges, with exact graph labellings used only
to remove duplicates. The three pairwise distances before inserting
a triangle are at least four, since a path of length two or three
would produce a four-cycle. Conversely these distances suffice to
avoid a four-cycle. The same applies to adding a final edge outside
triangles. For each graph enumerate independent transversals, choosing
one member of an unhit triangle at a time. Every vertex is covered,
so every colouring occurs. For a triple of marks, intersect each
pair of columns of ones and require nonemptiness. Also require the
three singleton strings and absence of 000. This is equivalent to
full pair projections with 000 absent.

| Rays | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Graphs | 1 | 0 | 1 | 2 | 2 | 4 | 11 | 26 | 69 | 263 | 1,279 | 7,176 |
| Marked triples passing | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 37 |

Here are hand exclusions of the three survivors on thirteen.
Numbers in the formulas denote unnormalised rays. Use 0,1,2 as the
coordinate axes in order in each case.

1. Write 3 = (0,1,a), 4 = (0,−a,1), 5 = (1,0,b), 6 = (−b,0,1).
   The contacts of 9 with 3,6 and of 11 with 4,5 give
   9 = (1,−ab,b), 11 = (−ab,1,a). Thus 10 = 3 × 9 and
   12 = 5 × 11 have dot product −(1+a²+b²+2a²b²), a contradiction.
2. Write 3,4 as above, and 5 = (1,u,v). The graph here is the
   full perpendicularity graph and u,v are nonzero. We have
   7 = (−u,1+v²,−uv), the projection of 1 perpendicular to 5,
   and 10 = (1+v²,u,0). Similarly 9 = (−v,−uv,1+u²) is a projection
   of 2. Then 11 = 4 × 9. Orthogonality of 3,7 and 10,11 gives
   1+v² = auv and uv³ = a(1+v²)(1+u²). Thus
   u²v⁴ = (1+v²)²(1+u²), impossible.
3. Keep 3,4,5,7,10 from case 2. This time 9 is the projection
   of 3 perpendicular to 5. Take 9 = (1+u²+v²)3 − (u+av)5
   in vector notation. For 11 = 4 × 9 the required dot product
   of 10 and 11 is the negative of
   (1+v²)(1+a²+(v−au)²)+u²+auv. This is strictly positive
   before negation by 2|auv| ≤ u²+a²v².

For not-all-equal on fourteen, deleting any unmarked vertex has
to restore 000. Otherwise full pair projections would persist on
thirteen rays with 000 absent. Among the 37 cases just one marked
graph survives this test and absence of 111. Write
3 = (0,1,a), 5 = (b,0,1), 7 = (1,c,0), all parameters nonzero.
Then 9 = 3 × 5 is perpendicular to 8 = (−c,1,0), so c = ab.
Also 10 = 3 × 9 and 13 = 7 × 6 where 6 = (1,0,−b).
The required perpendicularity of 10 and 13 gives
b²c(1+a²)+ab+c = 0, impossible.

All these graph identifications, including the marks, are checked
by [boundary.py](boundary.py). The formulas use only the incidences
listed as `bad13` and `bad14` there and the stated noncoincidences.

## 4. Distinguishing fifteen rays from six bases

Run the same graph generation through sixteen rays. On each graph,
for each pair of labels i,j, group all colourings by their two bits.
Within each group take both the union and the intersection of the
selected sets. A third label k gives not-all-equal precisely when
the following hold.

* In the 00 group it is in the intersection and the union.
* In the 11 group it is outside the union and the intersection.
* In the 01 and 10 groups it is in the union and outside the
  intersection.

Use the whole vertex set for an empty intersection, so an empty
group never passes. This is the [C++ test](ternary.cpp).
On every hit [signs.py](signs.py) recomputes the full 3-type
independently and tests the necessary signs below.

| Rays | Bases | Covered graphs | Marked hits | After signs |
|---:|---:|---:|---:|---:|
| 15 | 5 | 2,093 | 0 | 0 |
| 15 | 6 | 38,830 | 12 | 0 |
| 15 | 7 | 12,958 | 96 | 0 |
| 15 | 8 | 342 | 17 | 1 |
| 15 | 9 | 3 | 0 | 0 |
| 15 | 10 | 1 | 0 | 0 |
| 16 | 6 | 194,761 | 5 | 0 |
| 16 | 7 | 264,464 | 867 | 0 |

For the sign test use **one binary variable per nonedge**, the
sign bit of the nonzero inner product of fixed unit representatives.
For each base B and each pair x,y outside it,

    Σ_{z in B} (x·z)(y·z) − (x·y) = 0.

Remove zero terms. If any terms remain, some term must have sign
opposite to the first. Thus each identity gives a disjunction of
affine equations modulo two. Reduce each equation by the linear
equations already known. If all alternatives in one row are false,
discard the graph. If just one distinct alternative remains, impose
it by Gaussian elimination. Repeat until stationary. This elementary
version of the [repository sign test](../../experiments/sign-patterns/ksp.cpp)
needs no branching here. It uses the full graph, so no undetected
perpendicularities can turn a nonzero term into zero.

If five bases sufficed, deleting unused rays would leave a covered
example on at most fifteen rays. There is none. For at most seven
bases the same reasoning rules out sixteen rays or fewer. All the
claims about the trade-off now follow from the two constructions.

## 5. The unique fifteen-ray configuration

Take 0,1,2 as the coordinate axes and use the following cyclic scheme.
The cyclic operation on coordinates is (x,y,z) ↦ (z,x,y).

* Start with 3 = (0,1,r), 4 = (0,−r,1). Cycle them to obtain 5,6
  and again to obtain 7,8.
* Start with 9 = (1+r²,r²,−r), 10 = (r,−r,1). Cycle them to obtain
  11,12 and again to obtain 13,14.
* Use the positive root of r³−2r²+r−1 = 0. The marked rays are
  **3,5,7**.

The eight bases are

    012,   034,   156,   278,
    (3,9,10),   (5,11,12),   (7,13,14),   (9,11,13).

The extra pairs are 4–14, 6–10 and 8–12. When all three marked
bits are one the first base is empty. When they are all zero the
first base selects one axis, say 0. Then 4,6,8 have values 0,1,1.
Hence 10 and 12 are both zero, forcing 9 and 11 both one. The
cyclic permutations give the other cases. All six remaining
patterns are verified directly. The graph with these marks is the
unique survivor of §4.

To see rigidity, first allow 3,5,7 to have respective coordinates

    (0,1,a),   (b,0,1),   (1,c,0).

All parameters are nonzero. We have 6 = (1,0,−b), hence
10 = (b,−a,1) and 9 = (1+a²,ab,−b). Cycle the formulas, including
the parameters, for the remaining rays. Orthogonality of 9 and 11
gives

    ab(1+b²) = c(1+a²+b²),

and two cyclic equations hold. In particular abc is positive, so
axis signs allow a,b,c all positive. Cycle so c is largest. Dividing
the first equation by the next gives

    c² (1+c²) / (1+b²+c²) = a² (1+b²) / (1+b²+a²).

Both factors on the left are at least their counterparts on the
right, comparing c²/(1+b²+c²) with a²/(1+b²+a²) first. Equality
forces a = b = c = r. We get r = (1+2r²)/(1+r²), whence the stated
cubic. The root is greater than one and unique there since r(r−1)²
increases from zero to infinity. The cubic is irreducible by the
rational root test. The squared cosine with the second axis at 3
recovers r² and then r, so the squared-cosine field has degree three.

## Reproduction

Run from this directory, with Python 3.10 or later, a C++20 compiler
and assertions enabled. The generator includes the context classifier
under a renamed entry point. A compiler may warn that this unused
entry point has no explicit final return.

    python3 -B examples.py
    python3 -B boundary.py
    python3 -B signs.py

The [examples](examples.py) are checked with integer arithmetic and
polynomial reduction. The sign and graph computations are finite
computer-assisted proofs. No numerical fitting assumption enters.
