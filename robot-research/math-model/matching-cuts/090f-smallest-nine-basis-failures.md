# Smallest support of a failed nine-basis repair

Consider nine distinct bases of real rays in dimension three,
including every geometric basis on their union. Mark rays,
counting each once per basis in which it occurs. There are at
most five marked slots. A repair is an independent selection
of unmarked rays meeting at least eight of the nine bases.

**Theorem, computer-assisted.** If repair fails, there are at
least **sixteen distinct unmarked rays**. At equality there
are exactly five marked slots. The nine lists of available rays
have sizes 1,2,2,2,3,3,3,3,3. There are exactly **three**
possible weighted supports up to isometry, described below.
Weight means the number of lists containing a ray.

In particular, each minimum obstruction already has a basis
whose **three** rays all have weight two. The two pentagon
obstructions have been ruled out in the flat 29-ray case by
[094e](../loose-thirteen/094e-two-pendant-neighbours.md).
The third obstruction requires **two distinct full bases**.

## 1. The three systems

All three have six rays of weight two and ten of weight one,
and maximum independent weight seven. The first is a simple
consequence of the failure at weight 19.

1. Use Yu–Oh and the extra golden basis of
   [073d](../three-colours/073d-six-among-sixteen.md). Double
   the three coordinate axes and all three golden rays.
   This adds one basis to the weights of the 16-ray exception
   of [073e](../three-colours/073e-nineteen-weighted-rays.md),
   so at most 6+1 = 7 can be selected. Keep the five geometric
   triples. Pair each golden ray with its unique perpendicular
   body diagonal, and take the fourth body as a singleton.
   The graph of the nine bases consists of two disjoint
   three-leaf stars and one isolated vertex when the singleton
   completion is generic.
2. Use row **3** of [critical_sixteen.txt](../fields/critical_sixteen.txt),
   with rows and vertices numbered from zero. Double
   1,9,12,13,14,15. This example admits integer coordinates.
   One set of pairs is (8,0), (10,2), (11,5), with singleton 14.
3. Use row **6** of the same file. Double 0,6,12,13,14,15.
   One choice of pairs is (7,1), (8,2), (9,4), with singleton
   14. This is [090e](090e-five-marks-fail-at-nine.md)
   relabelled. That note gives the direct proof with two
   initial choices causing the marks.

For each of the last two the five full lists form a pentagon.
At the basis containing 14 all three members have weight two.
Its two neighbours along the pentagon each meet a further
basis, so neither can be pendant even in a larger graph.
The fields of squared cosines in the three cases are
ℚ(√5), ℚ and ℚ(√5) respectively. The second and third
graphs are distinct from the first since deleting a ray of
the extra golden basis in the first still leaves Yu–Oh.

Every example is realised by marking the common normals of
the three pairs and marking both new rays in a generic
completion of the singleton. The normals are distinct, outside
the support, and make only the intended bases. For any finite
set, a generic completion avoids further perpendicularities
by avoiding finitely many angles. If desired, one can realise
all marks by a fixed independent selection with one generic
perpendicular to each mark, avoiding other contacts.

## 2. Reduction to the support

The available lists consist of the unmarked rays of each
basis. With at most three marks, omit one basis with a mark
if necessary. The other marks are perpendicular to a common
ray which can be prescribed at one on the remaining eight
bases by [027c](../zero-arcs/027c-nine-required.md). This
also deals with an empty list and at most five marks.

Suppose there are five marks. An independent set has weight
equal to the number of lists hit, since distinct perpendicular
rays cannot be selected together. Total weight is 22, so a
proper three-colouring suffices by taking a heaviest class.
The support of a failure contains a minimal failure of proper
three-colouring. The possibilities through order sixteen
are given in [049zzd](../fields/049zzd-uncovered-fifteen.md)
and [049zzh](../fields/049zzh-twenty-four-sixteens.md).

Each geometric triple on the support must occur as a full
list. No perpendicular pair in such a triple can occur as
a list of size two, since its common normal is the third
available ray. Other perpendicular pairs may occur at most
once as lists. A singleton may be repeated. With b triples
the remaining lists consist of 13−2b pairs and b−4 singles.
Thus b = 4,5 or 6.

## 3. Exhaustion

Run `python3 -B nine_small.py` from this directory. The
[checker](nine_small.py) uses the known classification only
to obtain its starting graphs.

For Yu–Oh and the rigid cubic fifteen, every additional ray
has at most two neighbours in the starting graph by
[049zzo](../fields/049zzo-two-small-obstructions.md). If there
are two, they have no common neighbour there, by uniqueness
of the common perpendicular. Try all multisets of external
neighbourhoods and all edges among the new vertices, rejecting
four-cycles. For Yu–Oh recover any new ray with two known
neighbours by its integer cross product. Reject duplicates
and disagreements with the proposed full graph. Retain the
branch even if this process stops early. For a critical
sixteen start with all 38 candidates from 049zzh, before
the exact geometry check there.

For each graph take all choices of the required number of
pairs and singles. Reject any list system that does not cover
the support. Test for independent weight eight by recursive
inclusion and exclusion of vertices. For each residual case
check the exact dot products and noncoincidences including the
three pair normals. The coordinates and identities use
[integer arithmetic](nine_example.py) in ℚ(√5).

| Starting graph | Added rays | After square test | After recovery | Failed list systems |
|---|---:|---:|---:|---:|
| Yu–Oh | 0 | 1 | 1 | 0 |
| Yu–Oh | 1 | 26 | 26 | 0 |
| Yu–Oh | 2 | 516 | 504 | 0 |
| Yu–Oh | 3 | 10,370 | 9,514 | 4 |
| Cubic fifteen | 0 | 1 | 1 | 0 |
| Cubic fifteen | 1 | 47 | 47 | 0 |
| Critical candidates | 0 | 38 | 38 | 6 on row 3 and 4 on row 6 |

The final column counts labelled choices in this enumeration,
before quotienting by the automorphisms of a support. The
four extensions of Yu–Oh just vary which body is the
singleton. The cases on each of rows 3 and 6 have the same
weights within the row. Rigidity follows from 073d and 049zzh.
This classifies the weighted available supports only. The
completion of a singleton alone already allows continuously
many placements of marked rays.

Finally consider four marks with at most sixteen available
rays. Total available weight 23 still forces at least thirteen
rays by proper three-colouring. At least one occurs just once.
Mark it too. Failure persists and there are at most fifteen
available rays with five marks, already excluded.

## 4. In a larger system

The result applies directly after fixing independent choices
S with nine bases unhit. Mark precisely the rays there
perpendicular to S. An available ray cannot occur in a hit
basis, since that basis would give a perpendicular choice.
All geometric triples on the union of the unhit bases are
unhit.

For instance in the covered flat 29-ray case with thirteen
bases, take a matching of two ordinary rays. It is independent
by [094h](../loose-thirteen/094h-all-ordinary-pairs.md).
If there are at most five marked slots and at most sixteen
available rays, then **this matching can be extended to
twelve bases** unless there are two full bases among the
unhit ones. Indeed the pentagons are impossible by 094e.
In the remaining case the full bases come from the two
centres in §1. This sufficient condition applies to a
specified matching and is independent of how the matching
was obtained.
