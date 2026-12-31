# The 127 critical families on seventeen rays

Take all perpendicularities of distinct real rays in dimension
three. Critical means no proper three-colouring, but a proper
three-colouring after deleting any one ray. We allow rays on
no complete basis. This is a different condition from KS
uncolourability.

**Theorem, computer-assisted.** Up to orthogonal transformations
there are **127** critical families of order seventeen. They
have distinct graphs and each graph has a unique faithful
real placement. The degrees of their squared-cosine fields
are distributed as follows.

| Degree | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Families | 8 | 25 | 35 | 37 | 17 | 4 | 1 |

With [049zzd](049zzd-uncovered-fifteen.md) and
[049zzh](049zzh-twenty-four-sixteens.md) this gives 153
critical families through seventeen.

**Disjointness.** A covered family of at most 31 real rays
cannot contain any of these 127 families disjointly from
Yu–Oh. Thus [049zzh](049zzh-twenty-four-sixteens.md)
leaves just **Yu–Oh and a critical eighteen** as the possible
sizes of two disjoint minimal failures in a covered
KS-uncolourable family of at most 31 rays.

## 1. Generation at a maximum-degree vertex

This construction also works at eighteen. Write n for the
order. We need square-free graphs by uniqueness of the common
normal. Minimum degree is at least three, since otherwise
one can colour after a deletion and then put the vertex back.

The maximum degree d is at least four. Here is a direct
argument. A critical graph is connected and has no cut
vertex by gluing colourings. If cubic and separated by a
pair a,b, the two vertices are nonadjacent or again colourings
glue by a permutation. Split along this pair into two proper
induced sides. One side must force equal colours at a,b
and the other unequal. The side forcing equality needs at
least two neighbours of each, else one can change one of
their colours. But that leaves at most one neighbour of
each on the other side, so there is a common colour available
after deleting both. Thus a cubic example would be
3-connected. Choose two nonadjacent neighbours of a vertex
v, possible by square-freeness. Colour them the same. In the
connected remainder colour greedily in nonincreasing distance
to v. Before v each vertex still has an uncoloured neighbour.
At v two neighbours have the same colour. This gives a
proper three-colouring, a contradiction.

Choose v of degree d, breaking ties by maximising t, the
number of triangles on v. Its neighbourhood N induces a
matching of size t and isolates. Every other vertex meets
at most one member of N. The remaining graph R has minimum
degree at least two and

\[
 n-1-d=|R|\ge 2d-2t\ge d.
\]

Thus \(4\le d\le 8\). Generate R by geng with square-freeness
and minimum degree two. In [critical_roots.cpp](critical_roots.cpp)
partition a subset of R into d disjoint nonempty groups.
These give the neighbours in R of the d vertices of N.
A degree-two vertex of R is compulsory and a degree-d vertex
is forbidden. A degree above d in R rejects the graph.
The search takes the first remaining compulsory vertex as
the start of the next group. With only optional vertices
remaining it tries every possible smallest first label,
skipping unused labels.

For a group of size k and matched status \(s\in\{0,1\}\)
require \(3\le k+1+s\le d\). No two vertices of a group
may have a common neighbour in R. Between groups matched
to each other there may be no edge of R. These conditions
exclude new squares. Each member of N lies on s triangles
through v plus one for each internal edge of its group.
Each member of R gains one triangle if adjacent to a member
of its own group and none otherwise. Check the bound t on
triangles at every vertex reaching degree d.

R must admit a proper three-colouring. Sample up to 64
choices of such a colouring and the colour at v, allowing
repetitions. Each member of N has two candidate colours
before accounting for R. For each sample retain the available
colours that do not occur on its group. Isolates in N need
one available colour, and matched pairs need different
available colours. A successful sample discards the graph.
On failure use an exact backtracking three-colouring test
and require every single vertex deletion colourable.

Finally use the same squared-cosine interval exclusions as
in 049zzd. Different choices of roots and groupings may
produce isomorphic copies. Remove duplicates after these
exclusions using colour refinement and exact graph
isomorphism. The counts at seventeen are

| Stage | Count |
|---|---:|
| Inputs R | 26,703 |
| Groupings before pairing | 141,036,493 |
| Completed graphs | 78,336,322 |
| Need exact colouring test | 1,185,981 |
| No proper three-colouring | 360,184 |
| Critical | 157,324 |
| Survive depth 12 | 502 |
| Survive depth 40 | 502 |
| Distinct survivors | 210 |

## 2. Exact placements

The 210 graphs are in [critical_seventeen.txt](critical_seventeen.txt).
Each row gives the order, then seventeen adjacency masks,
then the four or five initial labels of the coordinate
chart in [049zzh §1](049zzh-twenty-four-sixteens.md).
Rows and labels are numbered from zero.

Use [critical_seventeen.py](critical_seventeen.py). As in
049zzh, put the metric in the form \(\operatorname{diag}(x,y,1)\)
with \(x,y>0\). Generate subsequent positions by common
normals, simplify polynomial factors and eliminate. Only
rows 164 and 165 need a fifth initial label. Its additional
parameter z is nonzero and the surviving equations determine
it polynomially in x,y. All nonconstant systems have a
univariate equation in x or y and a polynomial expression
for the other parameter. Over the field of each irreducible
factor check distinctness, the full graph and the number
of real embeddings giving a positive metric.

Exactly 127 graphs have a placement, in each case on one
factor with exactly one positive-metric embedding. The
squared cosines recover x and y as in 049zzh, proving the
field counts.

## 3. Disjoint Yu–Oh

At most one further ray is available. It can touch at
most one body diagonal of Yu–Oh, since any two have their
common normal in Yu–Oh. Thus three distinct bodies must
already be covered in the union. As in 049zzh §3, each
coverage identifies a terminal on one side with a ray on
the other. A terminal is the missing common normal of
a perpendicular pair. The Yu–Oh positions for each body
are that ray itself and its three possible terminals.
The four groups of positions are disjoint.

Require three coincidences preserving all three pairwise
squared cosines. Enumerate the first two as in 049zzh
§3 up to signed permutations and check the existence
of the third. Only four graphs reach this stage, all
with rational squared cosines. Recover the possible
similarities by the same two-ray formula and test the
resulting union directly.

| Row | First pairs | Field cases | Disjoint cases |
|---:|---:|---:|---:|
| 13 | 15 | 18 | 8 |
| 30 | 13 | 26 | 6 |
| 54 | 12 | 12 | 8 |
| 119 | 9 | 9 | 6 |

In every disjoint case exactly **two** bodies are still
uncovered. Pairwise agreement of squared cosines alone
did not guarantee the third coincidence in the placement.
This proves the claim.

## Reproduction

Use geng, C++20 with assertions and Python with SymPy in
this directory.

    c++ -O3 -std=c++20 critical_roots.cpp -o /tmp/roots
    for r in 8 9 10 11 12
    do
        geng -qfd2 "$r"
    done | /tmp/roots 17 | python3 -B critical_seventeen.py

The Python stage checks the list of 210 representatives
in both directions. To repeat the algebra alone run

    python3 -B critical_seventeen.py < critical_seventeen.txt

The output columns are row, field degree and the three
counts from the final table.
