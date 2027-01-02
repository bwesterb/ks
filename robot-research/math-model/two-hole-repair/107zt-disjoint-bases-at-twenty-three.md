# Eight independent rays among twenty-three with disjoint bases

**Theorem, computer-assisted.** On 23 distinct real rays
in dimension three, suppose that no two geometric bases
share a ray. Then there are at least **eight** pairwise
nonorthogonal rays. Rays outside bases are allowed.

Equivalently this resolves the unit weights case of
[107zr](107zr-weight-twenty-three.md). The argument uses
the edge bound [104g](../projective-incidences/104g-perpendicular-pairs-through-twenty-three.md)
and the determinant signs in
[104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md).
After generating the graphs no interval test is needed.

## 1. Four possible centres

Suppose the independence number is at most seven. Use the
graph of all perpendicularities. The minimum degree is four
by 107zr. Each pair of vertices has at most one common
neighbour, so there is no square.

On any triangle the sum of the three degrees is at most
**thirteen**. Indeed all neighbours of its three vertices
outside the triangle are distinct. They are independent.
A pair at the same vertex would give a second triangle
there, and a pair at different vertices would give a
square. Thus at most seven outside neighbours are possible.

For an edge joining two uncovered rays, their other
neighbours are also independent. Consequently two
uncovered vertices of degree five cannot be adjacent.

Choose X of maximum degree d, preferring a vertex in a
triangle. Call its neighbours labels. If X is covered
we have d ≤ 5 by the triangle bound. If uncovered, each
label has at least three neighbours outside X and the
labels, and these neighbours are disjoint across labels.
Thus 3d ≤ 22−d and again d ≤ 5.

Write H for the graph on the n = 22−d vertices other
than X and the labels. If X is covered, two labels form
a pair. Each has degree four by the triangle bound, hence
two neighbours in H. If X is uncovered, all labels have
degree four. This follows at d = 5 because in that case
**every** degree-five vertex is uncovered by our choice
of X.

Let b count edges between H and the labels. Each vertex of
H is used at most once. Thus H has minimum degree three
and maximum degree at most d. Write e for its edge count.

| d | X | n | b | e |
|---:|:---|---:|:---|:---|
| 5 | covered | 17 | 13–16 | 26–32 |
| 5 | uncovered | 17 | 15 | 27–31 |
| 4 | covered | 18 | 10 | 31 |
| 4 | uncovered | 18 | 12 | 30 |

Indeed 2e+b ≥ 4n with equality at d = 4, while 104g gives

    e + b + d + [X covered] ≤ 51.

In the last row there are no triangles anywhere, since
all degrees equal four.

## 2. Generation and extension

The graph H has no square, its triangles are disjoint and
its independence number is at most six, since X can be
added to any independent subset of H. Generate all such
graphs up to isomorphism using nauty geng. Combine the two
rows for d = 5. In both degree cases allow any generated H
whenever the following extension tests apply.

For each label try its set of neighbours in H. Require
disjoint sets, covering every vertex of H of degree three
and avoiding every vertex there of degree d. The paired
labels take two vertices each, with no edge between their
sets. A single label takes three or four, with four allowed
only at d = 5 and X covered.

* Two members of one set cannot have a common neighbour in
  H, since that would give a square through the label.
* A set may contain at most one edge. The endpoints of
  such an edge cannot already lie on a triangle in H.
  A paired label permits no such edge, and neither does a
  single label in the last row.
* For each independent subset J of the assigned labels,
  the vertices of H still compatible with J must have
  independence number at most 7−|J|. Check this by trying
  vertices in increasing order and deleting the neighbours
  of each selection.
* Within the pair and separately among the singles,
  increasing order of the neighbour masks suffices.
  Use the numbers of remaining slots to prune if the unused
  vertices are too few or too many mandatory vertices remain.

Check the total edge bound and the determinant signs.
The middle column counts H after the preliminary sign
check. The last two count completed extensions before and
after checking the signs on all 23 vertices.

| n | H | H passing signs | Full graphs | Full signs pass |
|---:|---:|---:|---:|---:|
| 17 | 1,048,725 | 903,294 | 17,287 | 0 |
| 18 | 109,368 | 107,516 | 22 | 0 |

At n = 18 all inputs come from the row with 31 edges.
No graph survives, proving the theorem.

## 3. Replay

Use [unit23.cpp](unit23.cpp) with C++20. For the input
counts in §2 build geng with [weight_prune.c](weight_prune.c).
It looks only for new violations at the added vertex.
An independent seven using that vertex needs six old
non-neighbours. A triangle using it may create a second
triangle there or at either old endpoint. In a graph
without squares, twice the triangle count at a vertex
is the number of neighbours with another neighbour there.
All these exclusions persist in larger induced subgraphs.

From this directory set N to a configured nauty 2.9.3
source tree, then use Bash as follows.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/unit23.XXXXXXXX")
cc -O3 -march=native -DWORDSIZE=64 -DMAXN=WORDSIZE -DPRUNE=small_alpha \
   -I"$N" "$N"/{geng,nauty,nautil,naugraph,schreier,naurng,gtools}.c \
   weight_prune.c -o "$w/geng"
c++ -std=c++20 -O3 -march=native -I.. unit23.cpp -o "$w/solve"
"$w/geng" -qfd3D5 17 26:32 | "$w/solve" 17 > "$w/out17"
{
    "$w/geng" -qtfd3D4 18 30:30
    "$w/geng" -qfd3D4 18 31:31
} | "$w/solve" 18 > "$w/out18"
test ! -s "$w/out17"
test ! -s "$w/out18"
~~~

The seven entries printed on standard error by the solver
are n, number read, number passing the preliminary checks,
search nodes, full graphs, sign survivors and interval
survivors. The built-in independence and triangle checks
also permit using standard geng in the two pipelines. That
feeds more graphs and should leave the last five entries
unchanged.
