# Twelve bases on 29 covered rays need 62 perpendicular pairs

Suppose 29 distinct real rays in dimension three are covered
by exactly twelve geometric bases. Impose every perpendicular
pair and geometric basis.

**Theorem, computer-assisted.** An uncolourable family of this
kind has **at least 26 extra perpendicular pairs**, hence at
least 62 perpendicular pairs in all. It cannot have either
[flat12 line 21 or line 22](../flat-data/flat12.txt#L21),
at any number of extra pairs. This leaves at most **31 of
the 53** incidence patterns.

Here extra means outside the twelve bases. Distinct bases share
at most one ray, so their 36 perpendicular pairs are distinct.

## 1. Two remaining patterns below 26

The family is ray-critical, since deleting any covered ray leaves
at most eleven bases and
[056x](../base-types/056x-twelve-through-thirty.md)
applies. By [056ag](../base-types/056ag-flatness-at-twenty-nine.md)
it is flat. Seven ordinary rays belong to two bases each.
Every other ray belongs to one.

Join two bases if they meet at an ordinary ray. The graph has
seven edges and no triangle or square. If every vertex has
degree at most two, the bound is
[066b](066b-seven-cycle.md). Otherwise apply
[056av](../base-types/056av-ordinary-interiors.md).
Deleting a degree-three vertex and its three neighbours must
leave at least three edges. Equivalently, for each degree-three
vertex v,

    Σ_{w adjacent to v} (deg(w)−1) ≤ 1.

Indeed the three edges at v and those counted on the left
are exactly the edges lost.

Of the patterns with a degree-three vertex, just **21 and
22** satisfy this condition and have a lower bound below 26
in [056r](../base-types/056r-blocked-candidates.md).
The function `remaining` in [three_edges.py](three_edges.py)
checks this against the full list.

## 2. Three ordinary interiors

In either line take B = {1,5,6} in the numbering of flat12.
The three neighbours of B are

    {0,1,2},        {5,9,10},        {6,13,14}.

Deleting these four bases leaves three edges on the remaining
eight. By 056av all three represent ordinary rays interior
to B, meaning nonperpendicular to every member of B. The only
ordinary non-axis ray in the three coordinate planes is 0.
It occurs again in A = {0,3,4}. Thus A is the unique further
basis using a plane normal from the three neighbours of B.

In the notation of 056av take p = 3 and s−a = 1. The repeated
interiors give a graph of three edges on the eight remaining
bases. A has degree one. Its sole neighbour is D = {3,7,8}.

* On line 21, D has degree three. Its other edges are 7 and 8.
* On line 22, D has degree two. The three edges are 3, 7 and
  11 on a four-vertex path.

Generate the same forms as in 056av, requiring the one use of
a paired normal, and in the three interior repetitions retain
these degree data for A and D. The two restrictions are invariant
under all relabellings used there. Use the same signed order,
projection, degree and colouring tests as in 056av §§2–3.
There is no bound on the number of extra pairs in this calculation.

| Line | Forms | Nodes | Unresolved leaves |
|---:|---:|---:|---:|
| 21 | 3,098 | 21,858,959 | 0 |
| 22 | 12,121 | 93,176,244 | 0 |

Run `python3 -B three_edges.py` here with assertions and a
C++20 compiler supporting the GNU vector extension. The searches
took about nineteen CPU minutes in total. Together with the
twenty patterns removed by 056av this excludes 22 of the 53.
