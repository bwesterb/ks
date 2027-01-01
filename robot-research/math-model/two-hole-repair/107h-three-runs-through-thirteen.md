# At most three paths of partners through thirteen bases

Use at most 30 distinct real rays in dimension three, all covered
by geometric bases. Impose every perpendicular pair and every
geometric basis. Assume KS uncolourability and at most **thirteen
bases**.

**Theorem, computer-assisted.** Suppose each ray occurs in at
most two bases and a proper three-labelling off two holes exists.
Fix a hole x and a class C by
[107g §2](107g-which-holes-keep-a-class.md), preferring the exact
transversal case when it occurs. The graph of possible second holes
and their direct moves keeping exactly C is an odd cycle or a union
of at most **three** paths. In particular with four or more such
partners **a move on a basis is always available** in some labelling
with this x and C.

The existence hypothesis holds at order 29 by
[062e](../frame-cover/062e-prescribing-a-hole.md) and at order 30
through 72 pairs by [107e](107e-seventy-two-pairs.md). These paths
are specific to x and C. They can differ from the three paths of
[094e](../loose-thirteen/094e-two-pendant-neighbours.md). No
classification of the basis graph enters this proof.

**General exact-transversal version.** Allow arbitrary
multiplicities. Take any D containing exactly one member of each
basis and put K = G−D, where G is the perpendicularity graph.
If some vertex deletion of K is bipartite, mark the vertices and
edges lying in every odd cycle of K. These marks give an odd
cycle or at most three paths, including isolated marked vertices.

The exact version allows D to have its own perpendicular pairs.
In either result the three-path bound still allows no move at all
on a given set of partners. It leaves the KS repair question open.

## 1. The graphs to generate

Use [107g §§1–3](107g-which-holes-keep-a-class.md). Write T for the
number of bases and N for the number of rays. Use b = 0 for an
exact D, and b = 1 for the second case of 107g, with D = C ∪ {x}
meeting one basis twice and every other basis once. The graph K
has ℓ marked vertices, all shared. In a counterexample the number
g of path components is at least four. By 107g,

    ℓ ≥ g,        ℓ + 4g ≤ |K| ≤ 2T−b−ℓ.

Thus g = 4, T is 12 or 13, and ℓ is four or five. If T = 12 or
b = 1 then ℓ = 4. Use the split graph of 107g, with a chain of
successive gaps between marks, then identify the two terminal
copies of the first mark.

There are exactly four gaps without a common edge. In each choose
two internally disjoint paths. They make an even cycle of length
at least six. Take these four cycles and the ℓ−4 remaining single
edges as the starting graph. There are at most two vertices left
over, counting also the excess length over six in the four cycles.
Hence the only longer cycle allowed is one eight-cycle, with ℓ = 4
and no other vertices available.

On each of the cycles choose the shorter distance from one mark
to the next. The sum of the four distances and ℓ−4 must be odd,
since traversing these segments gives a terminal path. Generate
all ordered lists of four distances. For ℓ = 5 put the single
edge last by cyclic symmetry.

## 2. Completing K

In the split graph no path with interior outside the starting
graph can join two of its vertices unless some single segment
contains them both. Indeed such a path would bypass one of the
intervening marks. Take the initial part of a terminal path to
the first endpoint and the final part from the second. Their
interiors lie on opposite sides of the intervening cut, so they
can be joined without that mark.

Inside a six-cycle or eight-cycle there can be no chord. Its
endpoints would need opposite colours, making a four-cycle.
Thus every remaining edge uses at least one of the unused
vertices. When these exist the four cycles all have length six.

* One unused vertex can have at most one neighbour in the
  starting graph. Two neighbours must be in the same segment
  and of the same colour in the split graph. This would give
  a four-cycle.
* With two unused vertices linked to each other, if both
  have neighbours in the starting graph then those neighbours
  are opposite on a six-cycle. The three-edge path requires
  opposite colours and an adjacent pair would give a four-cycle.
  A common neighbour would make a triangle.
* Without an edge between them each is either isolated or
  pendant on the starting graph. In the exact case isolation
  is impossible, since every vertex of K is in a required pair.
  With b = 1 the singleton may be isolated, but at most one
  vertex remains available.

This accounts for all edges of K. All statements about paths
are made before identifying the split terminals. Each actual
incidence of the first mark has a definite side there. Identifying
them just allows the generator to forget that choice.

## 3. Restoring the bases

Choose the required pairs among the edges of K, one pair for
each basis meeting D once. For b = 1 choose also the singleton,
the member in K of the basis met twice. Count their incidences
at each vertex of K. Require at least one everywhere and at
least two at a mark. In the exact case the excess over these
minima is at most two, so no count exceeds four. With b = 1
impose flatness, so every count is at most two.

An independent set of K meeting each chosen row, pair or singleton,
would already give a KS colouring. Discard these cases. Identify
remaining graphs when a relabelling gives the same full matrix
of edges and required pairs, with the singleton indicated when
present. The following counts are before restoring D. The middle
column of counts includes all retained choices before identifying
isomorphic graphs.

| T | b | ℓ | Vertices of K | Graphs generated | Retained choices | Distinct forms |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 0 | 4 | 20 | 40 | 640 | 39 |
| 13 | 0 | 4 | 20 | 40 | 8,960 | 569 |
| 13 | 0 | 4 | 21 | 800 | 16,192 | 1,029 |
| 13 | 0 | 4 | 22 | 9,936 | 29,664 | 1,676 |
| 13 | 0 | 5 | 21 | 41 | 656 | 169 |
| 13 | 1 | 4 | 20 | 40 | 43,600 | 2,904 |
| 13 | 1 | 4 | 21 | 840 | 64,208 | 4,308 |

In the exact case simply partition the T pairs into N−|K|
groups. Each group uses a different new ray in D as the third
member of all its bases. Pairs in a group must be at distance
at least three. They are disjoint by uniqueness of the common
normal. An edge across them or a common neighbour of their
endpoints would give a four-cycle with their new ray. Also no
two groups can involve the same two old rays.

With b = 1 the fixed hole x is shared. It completes one pair
of K, and has the singleton s as a neighbour. Try each such
pair at distance at least three from s, by the same reasoning.
Insert x and replace the singleton by the pair x,s. Partition
the resulting T−1 pairs into N−|K|−1 groups, now with at most
two pairs per group. These new rays are the class C itself.

## 4. Remaining perpendicularities

Try extra pairs involving at least one ray of D. With b = 1
forbid pairs internal to C. Whenever an edge would create a
triangle or four-cycle, discard it. Each triangle would be
a further basis, and any four-cycle violates uniqueness of
the common perpendicular.

At each node seek an independent selection hitting all bases in
the current graph. Choose one minimising the number of its pairs
still available as extra edges. With no available pair this solves
every completion. Otherwise branch on the first additional edge
blocking the selection, deleting the alternatives already tried
in earlier siblings.

A node with no selection is terminal. At every such node and
also after 2, 6 and 10 added edges, use the path-sign test of
[057zzaj](../path-signs/057zzaj-signs-and-rank.md). For completeness,
assign a sign to the determinant at every two-edge path, reversing
sign in the opposite order. For unit representatives on a path
i,x,y,j,

    i·j = det(i,x,y) det(x,y,j).

Both determinants are nonzero. Equate signs of the products for
the same ends, with positive sign when i = j. These are binary
linear equations. Failure already excludes any extension. The
calculation requires no angle tables and uses no upper bound on
the total pair count.

## 5. Counts and replay

At least 21 rays are needed by |K| ≥ 20 and nonempty D. The rows
below omit orders with no groups surviving §3. Every terminal
failed the sign test. The tables count groupings, branching
nodes, early sign failures, and terminals, with **zero unresolved**
throughout.

| T | b | N | Groupings | Nodes | Early failures | Terminals |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 0 | 25 | 30 | 30 | 0 | 0 |
| 12 | 0 | 26 | 2,185 | 2,196 | 2 | 0 |
| 12 | 0 | 27 | 16,983 | 21,208 | 526 | 0 |
| 12 | 0 | 28 | 33,796 | 111,473 | 9,326 | 0 |
| 12 | 0 | 29 | 24,485 | 859,325 | 168,342 | 134 |
| 12 | 0 | 30 | 7,373 | 15,118,234 | 2,179,223 | 878,518 |
| 13 | 0 | 26 | 6,732 | 6,741 | 3 | 0 |
| 13 | 0 | 27 | 229,116 | 245,025 | 4,715 | 0 |
| 13 | 0 | 28 | 1,915,420 | 2,805,122 | 139,323 | 0 |
| 13 | 0 | 29 | 6,830,672 | 23,389,687 | 3,023,366 | 15 |
| 13 | 0 | 30 | 11,437,667 | 259,686,499 | 66,650,455 | 372,085 |
| 13 | 1 | 27 | 143,702 | 148,864 | 1,380 | 0 |
| 13 | 1 | 28 | 3,652,654 | 4,588,513 | 150,912 | 0 |
| 13 | 1 | 29 | 17,650,901 | 37,536,376 | 1,894,534 | 0 |
| 13 | 1 | 30 | 30,021,266 | 195,650,738 | 19,545,478 | 2,171 |

For a replay run [intersections.cpp](intersections.cpp) with
a C++20 compiler and assertions enabled.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-107h.XXXXXXXX")
c++ -std=c++20 -O3 -march=native intersections.cpp -o "$w/test"
for t in 12 13 double
do
    "$w/test" "$t" > "$w/$t"
    for n in {21..30}
    do
        nice -n18 "$w/test" "$t" "$n" < "$w/$t"
    done
done
~~~

The generator reports ℓ, |K|, two counts of graphs before and
after checking the marks, then the two counts of retained forms
in §3. The second graph count agrees with the first in every
row. The solver exits with an error on an unresolved case. Its
input can be split by lines. At N = 30, T = 13, b = 0 the count
combines separate runs for flat and other groupings. The flat
run used the 2,820 forms already obeying the multiplicity bound,
all also present with the same numbering among the 3,443
unrestricted forms. The generator and samples of the completion
runs were checked with undefined-behaviour detection enabled.
