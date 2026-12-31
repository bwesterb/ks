# A single crossing basis needs seven further pairs

**Theorem, partly computer-assisted.** Split a real KS family
of at most 31 distinct rays in dimension three into two disjoint
parts of at most sixteen each. If exactly one basis crosses,
at least **nine perpendicular pairs** cross, including the two
edges of that basis.

This sharpens the row k = 1 of
[084d](../spherical-mixtures/084d-seven-across-every-balanced-cut.md).
The proof uses the label arrays of
[084c](../spherical-mixtures/084c-nine-crossings.md) with
agreement on one ray. Together with
[057zzbr](057zzbr-nine-pairs-with-four-bases.md) it leaves
only k = 2 or 3 for equality in the general eight-pair bound
[057zzbo](057zzbo-eight-crossings-through-thirty-one.md).

## 1. One copy and six edges

Assume only eight edges cross. Pass to a ray-critical subfamily.
All crossing edges survive by 057zzbo, including those of the
crossing basis. Every ray now belongs to a basis and has
degree at least three. Write the crossing basis as p,y,z,
where p lies in A and y,z lie in B. Call the six other
crossing edges extras.

Copy p onto B and write B′ for this enlarged side. On B′
use its internal B constraints and the basis p,y,z with
its edges. Thus p has degree two on B′. Any additional
contacts with p are retained as extras. When we speak of
the **full** list on B′, impose these too.

Selections on A and B′ can be combined exactly when they
agree on p and no extra has both endpoints selected. For
each side we seek three selections labelling the endpoints
there and p. A label is the index of the unique selection
of the three containing that ray. A proper three-colouring
supplies such selections by its label classes.

We use the following results about the full lists.

* Every ray can be selected and any two can be set to zero,
  by [051e](../connectivity/051e-integer-forced-zero.md)
  and [051c](../connectivity/051c-sharp-two-zeros.md).
* All rays in a single plane can simultaneously receive zero
  by [053](../plane-types/053-coplanar-clauses.md).
* A covered set of size at most sixteen has a proper
  three-colouring. At seventeen the only exceptions are
  six completions of the Yu–Oh rays, by
  [073](../three-colours/073-seventeen-to-need-four.md).

## 2. Labelling the endpoints

Suppose first p is uncovered in A. Take a proper three-colouring
of A without p, and for each class set p to zero. Each class
needs at least two extras from that class with distinct B
endpoints. Otherwise put p and one endpoint zero on B′.
Thus no extra touches p. Each resulting pair of B endpoints
hits every selection omitting p on B′.

If B′ has a proper three-colouring, each pair must therefore
use both labels other than that of p. Choose the p class on
B′ and any selection containing p on A. This is a contradiction.
For an exceptional B′, the [small check](single_witness.py)
below finds the same contradiction by selecting p and avoiding
all six endpoints on B′.

We may now take p covered in A, and fix a proper three-colouring
there, with label zero at p. Each of the two other classes needs
at least two extras with distinct B endpoints as before. Class
zero needs an extra **outside p**. Otherwise choose p on the
full list of B′. So at most one extra can touch p, and the
full degree of p in B′ is at most three.

If the graph used on B′ has a proper three-colouring, fix one
with label zero at p. Otherwise the full graph has none either,
so it is one of the six exceptional graphs. In each, the only
vertices of degree at most three are the four new rays, all
of degree two. Thus p is one of them and the graph used on B′
is the full one.

Here are the details of the small check for both cases of p.
Use the six graphs of 073 with each of the four possible p.
Every degree-two vertex other than p must be touched by an
extra. For each bit value at p list all pairs of distinct
vertices outside p hitting every selection at that value.

1. For the uncovered case take any three pairs for bit zero,
   permitting repetitions, and require the indicated coverage
   of degree-two vertices. In each case a selection with p
   set to one avoids their union.
2. For the covered case no single B endpoint hits every
   selection with p one. Thus even class zero of A needs
   two distinct endpoints. Take a pair for bit one and two
   ordered pairs for bit zero, again requiring coverage.
   This gives fourteen records.
3. In twelve records there is a selection omitting p in which
   the only selected ray among these endpoints is some
   neighbour q of p. All corresponding A endpoints and p are
   in the plane normal to q, so set them all zero on A.
4. The last two records give the same graph with the same
   p and marked endpoint set. Three selections label those
   marks and p as required. The checker writes these partial
   labels for the main computation.

## 3. Five compulsory cells

Arrange the extra edges in cells (i,j) according to the
labels of their A and B endpoints. The corresponding two
label selections agree on p exactly in the cells

    (0,0), (1,1), (1,2), (2,1), (2,2).

Each of these cells requires an extra. Use the displayed
order, placing the sixth edge last. Its cell (h,k) can be
taken with h,k in {0,1} by permuting the two nonzero
labels on each side.

Consider just the array of A endpoints, with repetitions
allowed. In column zero they must hit every selection
on A containing p, since otherwise the label-zero
selection on B′ works. In each other column they must hit
every selection omitting p. For the B endpoints use the
same rule after transposing the array.

The [main checker](single_crossing.cpp) starts from the
covered graphs of
[051g](../connectivity/051g-low-degree-mates.md)
through order sixteen on A and seventeen on B′. For each
graph list all independent selections meeting its bases
by branching at an unmet basis. Find one proper colouring
by two disjoint selections with independent complement.
For B′ add also the outstanding partial labelling from §2.
Check path signs as in
[054d](054d-balanced-three-ray-cuts.md), which permits
additional perpendicularities.

Try every possible p, requiring degree two on B′. Mark
all other vertices of degree two as required endpoints.
Do not allow the copy of p itself as a B endpoint.
List the columns with the prescribed labels and hitting
conditions. When h = 1 either nonzero A class can be
assigned label one, and similarly for k on B′.

Each selection gives its value at p and its support among
the six positions. Keep the inclusion-minimal supports
at each value. Apply two more tests.

* At bit zero there cannot be a selection whose only selected
  endpoint is a neighbour of p. This uses the plane argument
  of §2 on the opposite side.
* At bit one there must be a selected endpoint other than p.
  Otherwise select p on the opposite full list.

Testing these conditions on minimal supports suffices. The
column tests already exclude an empty support.

| Side | Input graphs | After degree, labels and signs | Arrays before final two tests | Retained |
|---|---:|---:|---:|---:|
| A | 551,519 | 415,667 | 57,173,515 | 5,086,330 |
| B′ | 5,783,224 | 3,844,022 | 1,869,367 | 528,450 |

The B′ input count includes the extra record of §2.

## 4. Joining the arrays

Group B′ records by the sixth cell and both families of
minimal supports. Transpose into A coordinates. Precompute
every subset of the six positions disjoint from some minimal
support for the same bit. Any such subset appearing on A
would give a colouring. This test is exact since replacing
a support by a subset preserves disjointness.

Keep the remaining pairs of arrays with the same sixth cell
and at most 31 rays after identifying p. There are
4,787,634,854 such pairs. Apply the following distance tests.

* On each extra the distances of the two endpoints from p
  in their respective graphs sum to at least four. A shorter
  path via p would duplicate the edge or give a triangle or
  square.
* For two extras sharing an endpoint the other endpoints
  have distance at least three on their side.
* Two extras cannot have adjacent endpoints on both sides.

Now identify p and install the six edges. Check for triangles
involving extras and for squares. The graph counts for all
nonempty rows after the distance tests are

| Size of A | Size of B′ | Pass distances | Pass triangles and squares | Pass signs | Pass intervals |
|---:|---:|---:|---:|---:|---:|
| 14 | 16 | 52 | 52 | 0 | 0 |
| 14 | 17 | 2,012 | 2,007 | 0 | 0 |
| 15 | 16 | 888 | 888 | 0 | 0 |
| 15 | 17 | 33,321 | 33,273 | 0 | 0 |
| 16 | 15 | 15 | 15 | 0 | 0 |
| 16 | 16 | 10,420 | 10,383 | 1 | 0 |

Only one record passes path signs on the union. As a cross-check
the program directly verifies its uncolourability. It fails
the squared-cosine interval test of 054d at depth eight.

Run here with assertions enabled. The last command prints
counts and the signed record to standard error. Its standard
output should be empty.

```sh
set -eo pipefail
c++ -std=c++20 -O3 -march=native ../connectivity/low_degree_mates.cpp -o /tmp/cogen
c++ -std=c++20 -O3 -march=native single_crossing.cpp -o /tmp/single
python3 -B single_witness.py >/tmp/witness
/tmp/cogen --list 17 >/tmp/covered17
/tmp/single /tmp/covered17 /tmp/witness
```
