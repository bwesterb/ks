# Two perpendicular terminals can both receive zero through order 21

There is one kind of exception, determined by the common
perpendicular.

**Theorem, computer-assisted.** Use all the geometric
constraints on at most 21 distinct real rays in dimension
three. For perpendicular rays v,w, the assignment v = w = 0
is possible unless their common perpendicular u is present
and forced zero. Every exception has 21 rays. It is the
twenty-ray pointed example of
[028b](../active-audit/028b-context-search-and-rigidity.md),
with u its pole, plus a ray completing a basis through u
and one of its four neighbours. The new ray has degree two.

In particular, when u is absent, any list of requirements
on these rays admits the two zeros. Equivalently, on at most
nineteen other rays, requiring a choice in each perpendicular
pair lying in either of two planes with perpendicular normals
still permits a colouring of all the geometric bases. Here
both normals and the intersection line are excluded from
the nineteen.

## 1. Reduction

If u is present, the two zeros are equivalent to selecting
u. Use [056bl](../base-types/056bl-forced-zero.md). Neither
21-ray minimal example has a basis through its pole.
The twenty-ray example needs one added ray for this. Its
four possible completions all have degree two on addition,
as checked in the function `free` of
[057zzj](private_anchor.py). Conversely every such completion
does give a forbidden pair.

Suppose u is absent. Any counterexample would require
exactly 21 rays by [051c](../connectivity/051c-sharp-two-zeros.md)
and [051f](../connectivity/051f-two-zero-equality.md).
In particular, deleting any of the nineteen vertices R
other than v,w permits the two zeros. We can ignore all
edges at v and w outside their bases. Every vertex of R
occurs in a basis and has degree at least three, even on
thinning the remaining extra edges while preserving the
obstruction. Otherwise delete it and restore it at zero
if it has no basis, or according to its two mates in the
degree-two case.

Each terminal occurs in a basis, since we could otherwise
give the other zero by
[057zzg](057zzg-always-assign-zero-on-23.md) and restore the
unused terminal at zero. Write k₁,k₂ for the numbers of
bases through v,w and t for the remaining bases. Then with
k = k₁+k₂,

    t+k ≥ 10.

Indeed, giving zero to all rays perpendicular to the external
ray u suffices. Apply
[027c](../zero-arcs/027c-nine-required.md) and
[056bz](../base-types/056bz-nine-on-twenty-two.md) on the
union of the geometric bases.

Each basis at a terminal gives an exact-one pair in R.
The pairs are disjoint, since u is absent. Write A,B for
their endpoints at v,w respectively. Within A the only
edges are the pair edges, by uniqueness of the perpendicular
partner in a plane. The same holds for B. There are no
edges across A,B since each would give a square through v,w.
Thus each endpoint has at least one further neighbour in
R outside A and B. These further neighbours are disjoint
for endpoints in the same group, giving

    k ≤ 2 max(k₁,k₂) ≤ 19−2k,       2 ≤ k ≤ 6.

## 2. Positions of the pairs

The [checker](perpendicular_pair_21.cpp) uses the graph
and geometry tests of [051k](../connectivity/051k-degree-four.md).
Adjoin u linked to v,w as a geometric condition only.
This yields a graph on 22 vertices with

    1 + Σ over neighbours y of x of (deg(y)−1) ≤ 22.

The endpoints of nonbacktracking two-step walks from x
are distinct by absence of squares. For x in R every
neighbour in the retained graph has degree at least three.
Thus x has degree at most ten. In partial graphs charge
at least two per neighbour, including the ones needed
to bring x up to degree three.

Generate the bare t triples on R using all placements
at pairwise distances at least four, allowing infinite
distance. A shorter path would repeat an edge of a previous
triangle, give two completions or make a square. Use the
full relabelling key of 051k, identifying only isomorphic
graphs.

Place the union S of the pair endpoints as an independent
set in this bare graph, including every isolate. Split
it into A,B of positive even sizes, with A the larger
group or of greater bit mask in case of equality. Within
each group the neighbourhoods in the bare graph must be
disjoint and the sum of their sizes, counting at least
one for each endpoint, cannot exceed 19−2k.

Add v,w,u, their triangle and the contacts of each terminal
with its group. Pair vertices within each group. When adding
a pair edge reject existing paths of length three. These
would give squares.

For symmetry use swaps of twins of the bare graph, vertices
whose neighbour sets agree apart from each other. First
maximize the mask of S, then that of A. Thus among twins
prefer higher labels in S and within S prefer higher
labels in A. Then maximize the sequence of partner labels
in decreasing order of vertex label in each group. When
pairing the current highest unused label i to j, a higher
unused twin of j other than i is forbidden. Also if a
higher twin of i in the same group was already paired to
a lower label than itself, that partner must be greater
than j. Each omitted choice would increase the sequence
after the corresponding twin swap.

## 3. Additional edges

Start with the independent selections meeting all the bare
triples, leaving out isolates. Respect all pair edges and
supplement any missed pair by a choice of one of its
isolates. These are all the initial rows to be blocked.

Use a minimal list of additional edges blocking the rows.
Every still-needed edge has its endpoints together in some
surviving row, by a witness blocked by this edge alone.
New edges are within R, at distance at least four since
all bases are already placed. Use the capacity test of §2.
For each surviving row and for each vertex of R with
degree below three, form the list of possible edges blocking
that row or incident with that vertex respectively. Branch
on a shortest list, rejecting empty lists. For later choices
in the same list ban earlier candidates.

Use the lexicographic test on twin transpositions after the
pairs are installed, as in
[057zzi](057zzi-one-wing-and-two-pairs.md) §4. Also use the
same strict projection, ordered quadrant and squared-cosine
tests as there. The quadrant test uses only endpoints in
S and their neighbours in R. All are nonorthogonal to u.
Indeed an endpoint perpendicular to u would have u as
its partner. A neighbour of an endpoint perpendicular to
u would coincide with that endpoint's terminal.

## 4. Verification

From this directory compile with assertions enabled.
A warning on the renamed old entry point is harmless,
since it is never called.

    g++ -std=c++20 -O3 -march=native perpendicular_pair_21.cpp -o /tmp/perp-21
    /tmp/perp-21

Two optional arguments specify an inclusive range of k.

The triple generation visits 3120 keys. The counts at
t = 4 through 13 are

    9, 20, 49, 128, 356, 860, 1070, 526, 88, 6.

The placements column counts completed pair assignments.
Starts are those passing the initial capacity and
strict tests. The last three columns count calls to the
final strict test, calls to the squared-cosine tests and
unresolved cases.

| k | Placements | Starts | Search nodes | Terminal | Intervals | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 287466 | 256124 | 26625683 | 624040 | 32031 | 0 |
| 3 | 366864 | 312612 | 53190034 | 1533064 | 46657 | 0 |
| 4 | 155414 | 133499 | 17199600 | 323557 | 2217 | 0 |
| 5 | 6967 | 6415 | 296700 | 3734 | 0 | 0 |
| 6 | 42 | 42 | 2106 | 0 | 0 | 0 |

The full run took about 156 seconds on one core.
