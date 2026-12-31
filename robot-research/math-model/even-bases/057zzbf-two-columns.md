# Full binary incidence rank after deleting any two columns

**Theorem, computer-assisted.** For any real three-dimensional
KS set on at most **30 rays**, its basis-by-ray incidence
matrix over the binary field retains full row rank after
deleting **any two columns**. This includes nonperpendicular
pairs and holds for arbitrary sublists of the bases.

Indeed, [057zzaq](057zzaq-full-binary-rank.md) excludes
a zero sum of a nonempty sublist and
[057zzbc](057zzbc-thirty-one-columns.md) excludes a
singleton. [057zzbe](057zzbe-large-pair-supports.md)
reduces a sum of weight two to containing one of the
eight 25-ray sets of [057zzbd](057zzbd-first-eight-pairs.md).
We prove a slightly stronger extension result here.

**Extension lemma.** Each of these eight 25-ray sets stays
KS-colourable on adjoining **any six or fewer rays**.

Consequently, in a KS set on 31 rays a shortest binary
witness of weight two, if one exists, must cover 28, 30 or
31 rays. Through 27 the extension lemma applies and at 29
the direct test of 057zzbe applies.

## 1. Why count the blocked colourings of one component?

Fix one 25-ray set and call its rays old. With all
perpendicularities and bases imposed it has between 17
and 20 colourings. Suppose a set of at most six new rays
prevents all of them from extending. Minimise the new set.
Each new ray must belong to a basis, since otherwise it can
be set to zero. Each has degree at least three. A ray of
degree two in a basis could be set to one precisely when
its two neighbours both have bit zero.

Take connected components of the perpendicularity graph
induced by the new rays. Separate components can be coloured
independently over any fixed old colouring, since a pair or
basis involving two new rays makes them adjacent. For a
component H of m vertices write L(H) for the number of old
colourings having no extension across H. We verify

    3 L(H) ≤ 8m + [m = 1].                                 (1)

There is at most one possible singleton component. Its ray
would have at least three old neighbours including a
perpendicular pair. By 057zzbd §3 the only possibility is
the completion of 4,13 in list 5.

Thus the total number of blocked colourings is at most

    floor((8·6+1)/3) = 16.

At least one old colouring survives, proving the lemma.

## 2. A finite list of possible old neighbours

For a new ray x let O(x) be the set of old rays perpendicular
to it. Use one option for the empty set and one for each
singleton. When O(x) has size at least two, x is the unique
common normal of two old rays. Call these options specified.
The [field calculation](pair_reduce.py) constructs every
specified option together with its exact old neighbours.

Use the coordinates of [057zzbd §3](057zzbd-first-eight-pairs.md)
over the integral order ℤ[θ]. For each old pair having no old
common neighbour take the weighted cross product. It suffices
to test most incidences after reduction to integers modulo p,
sending θ to an integer r satisfying its monic equation modulo
p. No division in the residue ring is needed. A nonzero
residue certifies a nonzero algebraic number. Every apparent
extra old neighbour surviving this test is checked for
perpendicularity in ℤ[θ]. Merge equal sets of old neighbours.
Two different specified options can have at most one old
neighbour in common.

For two specified options x,y compute a mask from their
residues. Bit 25 records a zero dot product modulo p. Each
lower bit a records a zero determinant of x,y and old ray a
modulo p, using the common normal again. These bits are
necessary conditions for the two geometric incidences. Any
spurious modular zeros in this second step only enlarge the
search.

## 3. Enumerating components

The [component verifier](pair_components.cpp) runs over
every connected graph on one to six vertices without a
four-cycle, retaining the least edge word over all vertex
permutations. There are 34 graphs. For each, consider the
graph as the actual new component. Assign one option per
vertex, using the following necessary conditions.

1. Total degree is at least three, and some basis must use
   the vertex. Such a basis is either internal, uses two
   old rays forming an edge inside O(x), or uses a new
   neighbour y sharing an old contact with x. When only
   the third possibility remains and just one neighbour
   is unassigned, require that neighbour to share a contact.
2. Specified options cannot repeat. New vertices with a
   common new neighbour cannot share an old neighbour.
   Adjacent new vertices cannot have respective old neighbours
   forming an edge. Both prohibitions follow from the
   four-cycle rule.
3. Two adjacent specified options must pass the residue
   dot product test. If a vertex with unique old contact
   a has two specified neighbours x,y, then x,y,a must be
   coplanar since all three are perpendicular to the vertex.
   Test the corresponding determinant bit. With more than
   two specified neighbours it suffices to test each against
   the first.

These conditions accommodate additional bases through old
and new vertices. In particular no genericity of the new
coordinates is assumed.

## 4. Testing (1)

Represent sets of old colourings by bit masks. For a fixed
component enumerate all independent subsets c of new vertices
meeting every internal triangle. The following conditions
on an old colouring are necessary and sufficient for c
to give an extension when all options are assigned.

* At a selected vertex x all of O(x) must be zero.
* At an unselected x every perpendicular pair inside O(x)
  must be met.
* For adjacent unselected x,y, each old ray common to
  O(x), O(y) must be selected.

Intersect the masks for these tests and take the union
over c. This gives every old colouring admitting an
extension. Test (1) on its complement.

The same calculation prunes incomplete assignments whenever
enough old colourings already have guaranteed extensions.
Require all unassigned vertices to have bit zero and
require every old pair contained in **any** option to be
met. On an edge of two unselected vertices in an internal
triangle no old common neighbour is possible. On any
remaining such edge involving an unassigned vertex, require
all old neighbours of its assigned end to be selected.
If neither end is assigned, discard this choice of c for
the pruning test. These stronger conditions suffice for
every completion of the partial assignment. At a full
assignment the verifier always uses the exact test.

## 5. Checks and binary consequences

The counts include partial assignments. A leaf has all
options assigned and reaches the exact test.

| List | Old colourings | Specified options | Search nodes | Leaves |
|---:|---:|---:|---:|---:|
| 5 | 17 | 150 | 57,802,227 | 375,989 |
| 6 | 19 | 147 | 61,058,885 | 3,952,180 |
| 7 | 19 | 155 | 58,864,605 | 111,578 |
| 8 | 18 | 147 | 54,157,165 | 937,617 |
| 9 | 18 | 147 | 53,922,300 | 905,026 |
| 10 | 18 | 147 | 53,988,042 | 900,188 |
| 11 | 20 | 155 | 59,531,132 | 252,908 |
| 16 | 18 | 147 | 54,016,621 | 925,206 |

Run with assertions enabled in this folder, using the
twenty-line file from 057zzbd §4.

```sh
set -o pipefail
g++ -std=c++20 -O3 pair_components.cpp -o /tmp/pair_components
python3 -B pair_reduce.py < /tmp/first-pairs.g6 | /tmp/pair_components
```

For a KS set through 30 rays the theorem allows simultaneous
prescription of **all basis parities and any two ray bits**.
Equivalently, on taking a basis of the binary incidence
kernel as rows, the ray columns are distinct nonzero
vectors. This concerns the binary equations only.

There is also a consequence for triples. In a KS set
through 29 rays any three-ray support in the binary row
space containing a perpendicular pair must be an actual
basis. Indeed, complete the pair with at most one added
ray, preserving uncolourability. Adding that basis row
to the original sum would otherwise give a weight-two
sum in a KS set through 30 rays. The same holds through
30 when the perpendicular pair has its completion in
the set.
