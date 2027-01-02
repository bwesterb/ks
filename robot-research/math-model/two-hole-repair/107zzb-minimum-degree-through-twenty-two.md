# At twenty or more available rays a failure has minimum degree three

Use nine real bases in dimension three including all
geometric bases on their union. Mark rays with at most five
marks, counted per occurrence. Call the remaining rays
available, with weight w the number of occurrences. Take
all perpendicularities among available rays, and let τ be
the geometric triangle count through each ray.

**Theorem, partly computer-assisted.** Suppose there are
at least twenty available rays and no independent choice
of them meets eight bases. Then there are exactly five
marks, all weights are **one or two**, and the available
perpendicularity graph has **minimum degree three**.

**Corollary for two choices, any order.** Take an
uncolourable real family with all geometric bases.
Suppose compatible rays x,y meet all but nine bases and
mark at most five slots in the others, by perpendicularity
to x or y. If they cannot be extended to meet all but one
basis, then among the available rays at most **two** are
in more than one basis, each in exactly two.

Indeed [107zz](107zz-twelve-obstructions.md) gives at least
twenty available rays, and there are only 22 available
slots by [107zg](107zg-four-marks-repair.md). All bases
containing an available ray omit x and y. In particular
**one available threefold ray guarantees extension**.

## 1. The repeated weights

With five marks the weight is 22, maximum independent weight
is at most seven, τ ≤ w, and the neighbour weight at v
satisfies q(v) ≥ 2w(v)+1 by
[090g §3](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md#3-necessary-neighbours-in-a-failure).
The only possibility above weight two is a single threefold
ray X on twenty rays. We treat that in §4.

Otherwise a doubled vertex has at most one doubled neighbour,
so has degree at least four. A unit vertex of degree at most
two must have degree exactly two, with one or both neighbours
doubled. Suppose there is one, v, with neighbours y,z. Lower
one unit at each of v,y,z. The result H has weight nineteen
and maximum independent weight at most six. Indeed an
independent seven would gain a unit by restoring the weights
or by adjoining v.

The size of H is either 18, with one doubled ray, or 19,
with unit weights. In H write E for the set of vertices
whose triangle count exceeds their new weight. Only y and z
can be in E, and only if originally doubled. No vertex is
in more than two triangles.

**E cannot be empty.** If empty, H must be the nineteen
unit rays of [073e](../three-colours/073e-nineteen-weighted-rays.md).
These have five disjoint triples and four mutually
nonperpendicular uncovered rays. Those five triples must
be lists. Each uncovered ray needs at least one of the
other four lists and no two can occur together. Thus none
of the four rays can be doubled on restoration, and every
remaining list needs one of these four rays. The list
containing v has neither neighbour among the four. Indeed
any neighbour that was retained in H was originally doubled.
This is impossible. In particular if y,z were perpendicular
then losing the triangle with v would make E empty.

## 2. Enumerating H

At size 18 use [107zs §§2–3](107zs-degree-two-at-twenty-two.md).
Its enumeration allows two unit vertices in two triangles,
so covers this case. Here only one neighbour was originally
doubled.

At size 19, H has minimum degree three. Indeed deleting
a vertex of degree at most two and its neighbours leaves
at least sixteen vertices with no independent six. By
[073d](../three-colours/073d-six-among-sixteen.md) any
sixteen of these have three vertices in two triangles each,
contrary to |E| ≤ 2.

Use the unit-weight part of [073e §3](../three-colours/073e-nineteen-weighted-rays.md#3-enumerating-from-the-non-neighbours)
with the modification τ ≤ 2 and |E| ≤ 2. A maximum-degree
vertex X has d ≥ 4 by parity, with a ≤ 2 pairs among its
neighbours. The n = 18−d other vertices have minimum degree
at least two there. Since 2(d−a) ≤ n we have d ≤ 7 and
11 ≤ n ≤ 14. Generate without squares, with no independent
six in these n vertices. Apply the sign test here, then
restore X and its neighbours as in 073e, requiring maximum
independent size six or less on H. Use signs and intervals
on H.

| n | Inputs | Full H | Signs pass | Intervals pass |
|---:|---:|---:|---:|---:|
| 11 | 2,908 | 0 | 0 | 0 |
| 12 | 14,706 | 7,538 | 1,647 | 0 |
| 13 | 45,271 | 453,908 | 41,905 | 191 |
| 14 | 58,324 | 405,877 | 76,693 | 404 |

## 3. Restoring v

At size 19 first try y,z both doubled on restoration.
They must include E. They are nonperpendicular, have
no common neighbour in H and both have degree at least
four there, by q ≥ 5 after adding v. Try all such pairs,
restore weights and adjoin v. Each trial admits independent
weight eight.

If only y was originally doubled, E = {y}. Restore one unit
at y, insert z and adjoin v with neighbours y,z. The
neighbours of z in H must have pairwise disjoint old
neighbourhoods and must avoid the neighbours of y. Require
q(y) ≥ 5, q(z) ≥ 3, τ ≤ w and four to six triangles in
the restored graph. Count restorations before isomorphism.

| Size H | Size E | Presentations | Both doubled | Only y doubled | No eight |
|---:|---:|---:|---:|---:|---:|
| 18 | 1 | 9 | 0 | 328 | 0 |
| 18 | 2 | 32 | 0 | 0 | 0 |
| 19 | 0 | 75 | 0 | 0 | 0 |
| 19 | 1 | 136 | 290 | 7,052 | 44 |
| 19 | 2 | 384 | 91 | 0 | 0 |

All 44 graphs allow list assignments. They give nine
weighted graphs up to isomorphism, the first nine lines
in [twenty_degree.txt](twenty_degree.txt) using the
format of [107zy](107zy-nineteen-available-graphs.md).
Apply the elimination of [107zz §1](107zz-twelve-obstructions.md#1-resolving-the-weighted-graphs)
with these seeds in order.

    18,14,15,6     18,14,15,12     19,3,5,18
    3,8,14,16       8,3,2,18        0,7,16,15
    16,0,6,11      19,0,7,18       15,18,13,19

In each case the Gröbner basis is just 1. Thus no degree-two
case survives.

## 4. A single threefold ray

Return to the remaining possibility of one threefold X
among twenty rays, the others of weight one. Its degree d
is at least seven. No degree-two vertex v can belong to
a triangle. Indeed it would have X as a neighbour by
q(v) ≥ 3. Lowering at v and its neighbours as in §1 leaves
eighteen rays of weight nineteen, with all weights still
at least the triangle counts since the triangle disappears.
This contradicts 073e.

Use the high-weight enumeration of [107zy](107zy-nineteen-available-graphs.md).
Each of the d labels adjacent to X needs at least one
further neighbour outside X and the labels, including
when paired. Hence d ≤ n = 19−d and 10 ≤ n ≤ 12. The
remaining n vertices have minimum degree at least one
there. As in 107zy check all weights, independence and
list constraints and then the signs and intervals.

| n | Inputs | Full graphs | Lists pass | Signs pass | Intervals pass |
|---:|---:|---:|---:|---:|---:|
| 10 | 2,747 | 0 | 0 | 0 | 0 |
| 11 | 9,811 | 341 | 341 | 32 | 0 |
| 12 | 29,453 | 30,686 | 30,570 | 1,816 | 1 |

On the last graph in the file use seed 12,19,4,2 in 107zz.
At z = 0 one of the equations is −XY(X+Y) = 0, impossible.
Include z in the nonzero product used for elimination.
The univariate equation is

    (4z²+2z−1)² = 0.

Reduce the other equations and the representatives modulo
4z²+2z−1. They give X = 1/4−z/2 and Y = z. The dot products
of ray 5 with 3 and with 19 both vanish, forcing two absent
edges. This excludes the last graph.

## 5. Replay

Use Python with SymPy and assertions. Start with the nauty
geng build in [107zy §4](107zy-nineteen-available-graphs.md#4-replay)
in a directory w. Also put the log at the end of 107zs §4
in `"$w/x19.out"`. The [driver](twenty_degree.py)
uses the solvers in those two notes.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
python3 -B twenty_degree.py --unit "$w/unit.cpp" --high "$w/high.cpp"
for name in unit high
do
    c++ -O3 -march=native -std=c++20 -I.. "$w/$name.cpp" -o "$w/$name"
done
for n in 11 12 13 14
do
    "$w/geng" -qfd2 "$n" | "$w/unit" > "$w/xu$n.out"
done
for n in 10 11 12
do
    "$w/geng" -qfd1 "$n" | "$w/high" 3 4 > "$w/t20h$n.out"
done
python3 -B twenty_degree.py --check "$w"/{x19,xu*,t20h*}.out
~~~

For just the algebraic exclusions run
`python3 -B twenty_degree.py`.
