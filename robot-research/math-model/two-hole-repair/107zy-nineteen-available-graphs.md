# Which nineteen available rays can fail at nine bases?

Take nine real bases in dimension three including all
geometric bases on their union. Mark rays, counting a mark
per occurrence. A ray is available if unmarked. Write w for
the number of its occurrences, and use all perpendicularities
on available rays. The lists are the sets of available rays
in the nine bases.

**Theorem, computer-assisted.** Suppose there are at most
five marks and exactly nineteen available rays. If no
independent set of available rays meets eight bases, its
weighted graph must be one of the **eight** entries
O,A,B,C,D,E,F,G in [nineteen_available.txt](nineteen_available.txt).
The first word gives the weights in order, followed by
one decimal neighbour mask per vertex, with bit 0 for
the first vertex.

Graph O is the obstruction of
[090h](../matching-cuts/090h-three-repeats-fail-on-thirty.md).
The [next note](107zz-twelve-obstructions.md) eliminates F
and resolves all the placements. The six other graphs
A,B,C,D,E,G each have a basis consisting of all three
doubled rays. In particular **090h is the only possible
weighted graph without such a basis**. It follows already
from [107zv](107zv-projecting-nineteen.md) that in an
uncolourable system, when the marks are caused by two
initial compatible choices hitting all other bases, this
last case is impossible.

## 1. Degree constraints

There are exactly five marks by
[107zg](107zg-four-marks-repair.md). Use
[090g §§2–3](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md)
for two facts. No list is empty, and each available v has
total neighbour weight q(v) ≥ 2w(v)+1. Indeed selecting
v gives 5+q(v)−2w(v) marks on at most eight remaining
bases, where five marks suffice for a repair.

Total weight is 22. Maximum independent weight is at most
seven. Every vertex belongs to at most w(v) geometric
triples, since each such triple occurs among the lists.
Let X have maximum weight r and highest degree d among
those of weight r. Thus r is 2, 3 or 4. Call its neighbours
the labels. They have a disjoint pairs, with a ≤ r. Write
H for the graph on the n = 18−d other rays. Its weight is
at most 21−3r and its independent weight at most 7−r.
Each vertex in H sees at most one label by uniqueness of
the common normal.

* **r = 2.** By [107zs](107zs-degree-two-at-twenty-two.md)
  every vertex has degree at least three. In H this gives
  minimum degree two. Each label needs two neighbours in
  H, or one if paired. Thus 2(d−a) ≤ n, giving 11 ≤ n ≤ 15.
* **r ≥ 3.** Minimum degree is at least two. Otherwise lower
  one unit at a vertex and each neighbour. At least twenty
  remain, giving an independent seven by
  [107zr](107zr-weight-twenty-three.md). Restoring weights
  gains one if any lowered vertex is used. Otherwise adjoin
  the first vertex. Both are impossible.

In this second case every degree-two v has weight one by
the neighbour-weight bound. A repeated v of degree two
could see at most four units, since at most three units of
weight above one are distributed over all vertices and
v uses at least one of them.

Nor can such v lie in a triple. Indeed one or both of its
two neighbours would have to be repeated by q(v) ≥ 3.
Lower one unit at v and each neighbour. This leaves 17
or 18 rays of total weight nineteen, with all weights still
at least the numbers of triples through their vertices
since the triple at v disappears. By
[073e](../three-colours/073e-nineteen-weighted-rays.md)
they give an independent seven, again impossible after
restoring weights or adjoining v.

Consequently even a paired label needs a neighbour in H.
Thus d ≤ n and 9 ≤ n ≤ 12. Minimum degree in H is at
least one.

## 2. Enumerating H and restoring X and its labels

Use [107zu §2](107zu-eight-at-twenty-three.md) and
[107zr §2](107zr-weight-twenty-three.md). Generate H up
to isomorphism without four-cycles, of minimum degree as
above, with no independent six and at most two triangles
per vertex. These last bounds hold even at high r since
only X can have weight above two. Apply the real sign test
on H. Assign weights and compute maximum independent weight
on all subsets of H. Test the bound 7−r. Try the labels
with their remaining weights. Their neighbour masks in H
are nonempty and disjoint. Sort the two masks of each pair,
sort the pairs by their first mask and sort the unpaired
masks. Check the degree, triangle, neighbour-weight and
four-cycle constraints, and for each independent subset of
labels bound its weight plus the maximum compatible weight
in H by seven.

If there are t triangles, they are the t lists of size
three. The rest consist of 13−2t pairs and t−4 singletons,
so 4 ≤ t ≤ 6. Start the triangle count with those in H
plus a. Each label adds the edges inside its mask, at most
its weight less one if paired, and at most its weight
otherwise. This gives bounds during the search.

On a complete graph presentation choose the required
number of pair lists. Each must be an edge outside all
triangles, used once at most since two rays determine their
basis. Each vertex can be used up to its weight less its
triangle count. Any residual occurrences give singletons.
The [pair test](list_pairs.inc) scans the vertices in order,
taking zero, one or two edges to later vertices. This
suffices since only X can have weight above two and it
comes last.

Finally apply the signs and squared-cosine intervals of
073e to the graphs passing the list test. Counts before
isomorphism on the full graphs follow.

| r | n | Inputs H | Full graphs | Lists pass | Signs pass | Intervals pass |
|:---|---:|---:|---:|---:|---:|---:|
| 2 | 11 | 2,908 | 122 | 122 | 0 | 0 |
| 2 | 12 | 14,706 | 84,766 | 84,582 | 4,306 | 1 |
| 2 | 13 | 45,271 | 681,630 | 669,857 | 39,241 | 17 |
| 2 | 14 | 58,324 | 672,538 | 541,110 | 129,344 | 43 |
| 2 | 15 | 20,024 | 39,150 | 16,010 | 10,209 | 0 |
| 3 or 4 | 9 | 755 | 0 | 0 | 0 | 0 |
| 3 or 4 | 10 | 2,747 | 6 | 6 | 0 | 0 |
| 3 or 4 | 11 | 9,811 | 3,077 | 3,064 | 123 | 0 |
| 3 or 4 | 12 | 29,453 | 9,240 | 9,233 | 291 | 0 |

## 3. The 61 survivors

Apply the Petersen identity as in
[049q](../fields/049q-nineteen-fixed-vertices.md).
For distinct a,b,c,d let N denote the common normal.
If N(a,b) is perpendicular to N(c,d), and N(a,c)
perpendicular to N(b,d), then p = N(a,d) is perpendicular
to q = N(b,c). This follows by expanding the scalar products
of cross products. If p is present and distinct from b,c,
then any present N(b,p) must coincide with q, forcing it
perpendicular to c. Also check the forced edge directly
if q is present. A missing forced perpendicularity rules
out the graph since we are taking all its actual edges.

This excludes 44 of 61. Match each remaining graph to
the [file](nineteen_available.txt) by weight-preserving
isomorphism. The last row counts choices of the pair lists
on one fixed labelled graph, before checking completions.

| | O | A | B | C | D | E | F | G |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| Presentations | 1 | 1 | 1 | 3 | 4 | 3 | 3 | 1 |
| List choices | 8 | 5 | 3 | 5 | 5 | 5 | 2 | 1 |

## 4. Replay

Use Python 3.10 or later with SymPy, C++20 and nauty. Set
N as in [107zt §3](107zt-disjoint-bases-at-twenty-three.md).
The [driver](nineteen_available.py) derives both solvers
from 107zu. The optional pruning in geng is also from 107zu.
Standard geng increases only the input counts.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/nineteen-available.XXXXXXXX")
cc -O3 -march=native -DWORDSIZE=64 -DMAXN=WORDSIZE -DPRUNE=small_alpha \
   -DDOUBLES -I"$N" "$N"/{geng,nauty,nautil,naugraph,schreier,naurng,gtools}.c \
   weight_prune.c -o "$w/geng"
python3 -B nineteen_available.py --solver "$w/solve.cpp"
python3 -B nineteen_available.py --high --solver "$w/high.cpp"
for name in solve high
do
    c++ -O3 -march=native -std=c++20 -I.. "$w/$name.cpp" -o "$w/$name"
done
for n in 11 12 13 14 15
do
    "$w/geng" -qfd2 "$n" | "$w/solve" 2 2 > "$w/tf$n.out"
done
for n in 9 10 11 12
do
    "$w/geng" -qfd1 "$n" | "$w/high" 3 4 > "$w/th$n.out"
done
python3 -B nineteen_available.py --check "$w"/t{f,h}*.out
~~~
