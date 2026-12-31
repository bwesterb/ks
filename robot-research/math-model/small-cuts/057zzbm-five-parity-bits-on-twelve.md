# Five independent parity bits across a cut at twelve bases

Consider an uncolourable family of 29 or 30 distinct real rays
in dimension three, covered by exactly twelve geometric bases.
Require every geometric basis and perpendicular pair.

**Theorem, computer-assisted.** Suppose two sides cover the rays,
each with at most eighteen including their intersection R, and
there is no perpendicularity between the exclusive parts.
In the binary system of **all twelve** basis parities, the bits
on at least five rays of R can be specified independently.

Thus for any partition of the frame sites of
[082b](../tensor-geometry/082b-the-code-of-unselected-rays.md)
with at most eighteen rays on each side, the code matrix has
rank at least **32** over every coefficient field. In the
Gaussian lower bound of
[082d §2](../tensor-geometry/082d-four-bits-across-a-cut.md)
the coefficient 4 can be increased to 5. This strengthens the
conclusion of [057zzbl](057zzbl-five-free-marks.md) for this
basis count, since relations from bases outside R are included.

## 1. Generating the cuts

The family is ray-critical, since removing any ray removes at
least one basis and [056x](../base-types/056x-twelve-through-thirty.md)
requires twelve. Each ray lies on one or two bases by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
Call them private and ordinary respectively. Use the
[flat basis graph](../flat-data/README.md), with one vertex per
basis and one edge per ordinary ray. Its maximum degree is
three and its girth at least five. There are 53 such graphs at
order 29 and 28 at order 30.

Label each ray by its unit vector in the binary vector space
on rays modulo the span of the twelve basis rows. The dimension
of the span of the labels in R is the number of independent
bits there, by 082b. Suppose this dimension is at most four.
Choose such a cut with the fewest marks, meaning rays in R.
Each mark must have a neighbour in each exclusive part, since
otherwise remove that copy from the side lacking such a
neighbour. This retains a valid cut and cannot increase the
dimension. By
[057zzbi](../even-bases/057zzbi-four-independent-bits.md)
the dimension is four.

The [generator](flat_separator.py) starts with each independent
four-tuple of labels. Form its closure, all rays whose labels
lie in its span. Choose any marked subset of the closure
with size r from five to 36−n. If t bases are entirely marked,
require r−t ≥ 5 by 057zzbl. In each remaining basis the
unmarked rays must all belong to the same side. Connect these
rays and try the components in all distributions respecting
the side sizes, up to exchange of sides.

If two marked rays in a basis have an unmarked mate, we may
make that mate common as well whenever the new side still
fits the size bound. Indeed this only moves an exclusive ray
to the intersection. Apply 057zzbl after all possible sequences
of these operations, rejecting the original cut if **any**
result fails its inequality.

To discard isomorphic cases, label each vertex in the basis
graph by its degree, the number of marks there and the side
of its unmarked rays when present. Label each edge by whether
its ray is marked. These data reconstruct all ray classes,
since the marked private count is obtained by subtracting
the marked edge count at each vertex. Minimise the edge
encoding over all orders within each equal vertex label of
each connected component, then sort the component codes.

## 2. A Boolean formula with two indicators per word

Use one variable for each possible extra perpendicular pair
outside the bases. Do not allow pairs between the two exclusive
parts, or within distance three in the initial graph of
perpendicularities within bases. A new perpendicularity at
distance two would yield another basis, and at distance three
a square. Forbid all new triangles and all squares by clauses.

Every private ray needs an extra neighbour. So does every
ordinary ray with at most one ordinary mate, by
[046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
Require also the mark contacts of §1. Within each set of
private rays on one basis with identical side memberships,
require decreasing lexicographic order of adjacency rows
with the two compared positions ignored. This is safe by
taking a labelling maximising the whole adjacency matrix
in row order. For an interchangeable pair i < j the first
difference under transposition compares their adjacencies to
the first other vertex where they differ.

For each string w on R independent in the initial graph,
introduce variables X(w), Y(w). In an actual example they
indicate whether w can occur on each side. Require

    ¬X(w) or ¬Y(w).

Fix the bits of w and enumerate selections on the first side
by choosing a member of an unmet basis, avoiding all initially
forbidden pairs. Unmarked rays are all covered, so all others
are zero at completion. For each such selection S use the
clause

    X(w) or some extra pair contained in S.

With no selections require ¬X(w). Do the same on the other
side using Y. These clauses suffice to force the indicators
of every actually attained word. They replace explicit
clauses for all pairs of side selections.

For additional short clauses let U consist of the marks and
all third members of listed bases containing two marks.
On each side require a word with any one prescribed ray
of U selected. Similarly require a word with two prescribed
rays of U set to zero whenever their union with this side
has size at most nineteen. Use 051e and 051c as in
[057zzbj](057zzbj-five-shared-rays.md), adjoining the
prescribed rays if necessary. In forming each clause retain
all indicators of words consistent with the prescription,
avoiding two ones at an initial edge and avoiding three
zeros on any listed basis whose values are fixed. These
are necessary tests and may retain more words than the
actual type.

## 3. Geometry check and reproduction

The [checker](flat_separator.cpp) asks CaDiCaL for a model.
When one is returned, the path sign consistency test from
[054d](054d-balanced-three-ray-cuts.md) rejects the resulting
graph. This rejection only uses the present edges. Thus
require at least one of the model's extra edges to be absent
and solve again. The final result is unsatisfiable in every
case.

| Order | Marks | Cuts | Models rejected by signs |
|---:|---:|---:|---:|
| 29 | 5 | 3,895 | 661 |
| 29 | 6 | 505 | 7 |
| 30 | 5 | 1,505 | 5,833 |
| 30 | 6 | 214 | 0 |

The last column counts models tested in the indicated run,
which may depend on solver choices. All must fail path signs.
Run with Python 3, a C++20 compiler and CaDiCaL headers
and library. The recorded run used CaDiCaL 2.1.3. Keep
assertions enabled.

```sh
set -eo pipefail
python3 -B flat_separator.py >/tmp/rank4
c++ -std=c++20 -O3 -march=native flat_separator.cpp -lcadical -o /tmp/cutrank
/tmp/cutrank </tmp/rank4
```
