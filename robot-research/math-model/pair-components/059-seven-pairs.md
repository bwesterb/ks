# Recovering the other rays from a set that meets every basis

**Theorem, computer-assisted.** Let X be a ray-critical real KS system
of order n ≤ 30 in dimension three. Start with any set meeting every
basis. Repeatedly include any ray of X perpendicular to two included
rays. When this stops, either all rays are included or the remaining
rays induce **one connected component of at least sixteen vertices**.

In particular any set meeting every basis and containing **n−15
or more rays** generates X by taking common perpendiculars. One
can take any fifteen rays containing no whole basis and recover them
in order from their complement. All statements concern the full
orthogonality graph and all geometric bases.

For the coordinate field this improves [049h §3](../fields/049h-linear-relations.md).
If the K-rays meet every basis and there are at least n−15 of
them, **every ray is a K-ray**, even with a positive definite
metric defined over K. In the squared-cosine formulation of
049h §4 the extension F/K is then trivial. The reconstruction
statements need only ray-criticality. The quadratic conclusion
of 049h in the other case uses minimum cardinality.

## 1. The outside graph

Write S for the set reached by the process. Every ray outside S
belongs to a basis, has exactly one neighbour in S and belongs
to exactly one basis. Indeed a ray outside all bases can be
restored at zero. Two neighbours in S would put the ray in S.
Each basis meeting the complement therefore gives an outside pair
and its common normal in S. The pairs form a perfect matching of
the outside graph. There is no outside triangle. The outside graph
has minimum degree at least two by criticality, since a degree-two
ray of X could be restored by looking at its two mates in a basis.
There are no four-cycles by uniqueness of the common perpendicular.

By [049h §3](../fields/049h-linear-relations.md) each component
has at least seven pairs, and there is at most one component. We
will exclude **exactly seven pairs**. Suppose there are seven, with
outside graph G and normals h₁,…,h₇ in S, allowing repetitions. Then
|S| ≤ 16. Let R be the graph induced by S. Every vertex of R can be
selected in a colouring of R by [051e](../connectivity/051e-integer-forced-zero.md).
At least four bases lie in R since X has at least eleven by
[036](../frame-average/036-ten-bases-always-colour.md).

For any colouring of R, omit the pairs whose normals are selected.
If the remaining pairs in G have independent representatives then
these and the colouring of R give a colouring of X. A selection
working on more pairs also works on fewer, by dropping vertices.
Hence G has independence number at most **five**. An independent
six would hit six different pairs. Choose the normal of the seventh
in R and use the necessary part of the six. This also shows that
no normal can occur three times, since any four pairs admit
independent representatives by [027e §1](../zero-arcs/027e-propagating-margins.md).

## 2. Two relations on the terminals

Before asking for a placement in R, compute on the seven positions

* A pair of positions is **allowed** if deleting their two pairs
  in G still leaves five pairs without independent representatives.
  Two normals both selected in R, or two equal normals, must occupy
  allowed positions.
* A pair of positions is **in contact** if an edge of G joins the
  two pairs. Their normals are then distinct and nonperpendicular.
  Equality would give an extra triangle at a matched vertex. More
  explicitly a ray perpendicular to a normal and one member of a
  pair on that normal must be the other member. Perpendicular
  normals would give a four-cycle. Equal normals are also impossible
  if endpoints in the two pairs have a common neighbour in G,
  since that would give a second common neighbour besides the normal.

Identify every possible collection of disjoint equalities passing
these tests. Call the distinct normals **terminals**. For terminals
u,w write A(u,w) if both are singletons and their positions are
allowed. This remains a necessary condition for simultaneous
selection. If either terminal is repeated that selection would
leave at most four pairs. Write C(u,w) if any two corresponding
positions are in contact. Thus every pair in

    L = C minus A

must be nonperpendicular and yet cannot receive two ones. This is
a way to extract many two-terminal type constraints from one
component. In particular even with seven distinct normals there
must be **at least seven** such pairs.

The graph computation is small. Generate the 34,998 square-free,
triangle-free graphs on fourteen vertices of minimum degree at
least two, one per isomorphism class. The test on independent
sixes leaves three graphs with respectively 14, 15 and 16 perfect
matchings in some order. For each matching try all the permitted
identifications and keep (A,C) up to simultaneous relabelling.
The following are all the resulting counts.

| Terminals | Distinct patterns | Edge counts of L including repetitions |
|---:|---:|:---|
| 5 | 1 | 9 |
| 6 | 3 | 9, 11, 12 |
| 7 | 11 | 7, 9, 10, 10, 11, 11, 12, 12, 12, 13, 15 |

All fifteen graphs L are connected with minimum degree at least two.
The tests above are only necessary. A pattern need not come from any
real placement.

## 3. Searching the other side without enumerating its isolated rays

Let H be the graph induced by the vertices of R that are in at least
one basis of R. List the 551,519 graphs through order sixteen
covered by triangles and without a four-cycle, using the generator
of [051g](../connectivity/051g-low-degree-mates.md). Require at
least four triangles. For each graph list all colourings by choosing
an available ray in an unhit triangle. Every ray belongs to a
triangle, so no additional bits remain to be set at the end.

Each terminal has one of the following descriptions.

* For a vertex of H record all colourings in which it is one.
* For a terminal outside H guess its neighbour set D in H. The
  vertices of D have pairwise distance at least three in H,
  since the terminal lies in no triangle and there is no square.
  Record all colourings of H vanishing on D. Such a colouring
  extends to R with that terminal one by taking every other
  vertex outside H zero.

By 051e an actual terminal always has a nonempty record. We may
omit D empty. Such a terminal would have a common colouring with
every nonperpendicular terminal, contradicting its incident edge
of L. Different terminals outside H can have the same description.
Use at most 16−|H| positions of this kind and never repeat an
actual vertex of H.

Try to place a pattern of §2 on these descriptions. Two terminals
in C cannot be adjacent. Two outside H have at most one common
neighbour in H. For any two without A, a common colouring in their
records forces them to be adjacent. Otherwise it extends with both
selected by setting every other ray outside H zero. This adjacency
is known whenever either terminal belongs to H. When both are
outside H, check that inserting it would create neither a triangle
nor a square using vertices of H. In particular the two records on
any edge of L must be disjoint, so the search can place the
terminals successively along L.

The numbers of H passing at least one pattern are

| Order of H | ≤ 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|
| Graphs | 0 | 1 | 10 | 22 | 51 |

All **84** graphs are impossible by the sign equations of
[054](../small-cuts/054-three-terminal-costs.md). Indeed expand
each dot product in each orthonormal basis. Move all terms to one
side. Among nonzero terms both signs must occur. The inconsistency
already follows by eliminating linear equations modulo two when
the other alternatives of a sign clause have been eliminated.
This step uses H as an induced graph, so its nonedges really have
nonzero dot product. This finishes the proof.

## Reproduction

Run `python3 -B seven.py` here with assertions enabled and a C++20
compiler. [seven.py](seven.py) adapts [the graph generator](../interior/generate.cpp)
by forbidding a triangle when adding a minimum-degree vertex and
retaining minimum degree two at the final order. Removing a
minimum-degree vertex from any desired graph gives a smaller
triangle-free, square-free graph, so this preserves completeness.
It also generates both relations, compiles the earlier generator for
H and runs [terminals.cpp](terminals.cpp) and the sign check.
The calculation uses no external graph data.
