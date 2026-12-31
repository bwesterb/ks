# At least seven rays must touch the nineteen-ray part

Let P be the rigid part of Conway–Kochen from
[049m](049m-dominating-nineteen.md). As there, consider distinct
real rays with all perpendicularities and all geometric bases.

**Theorem, computer-assisted.** Suppose X is uncolourable,
contains P, and has at most 31 rays. At least **seven** outside
rays have a neighbour in P.

In particular any completion other than Conway–Kochen has
**one to five** outside rays with no neighbour in P. Indeed 049m
covers the case where every outside ray has such a neighbour.

## 1. Restricting to a small boundary

Remove outside rays while preserving uncolourability and retaining P,
until every outside ray is essential. This cannot increase the number
of outside rays with a neighbour in P. Each remaining outsider must
belong to a basis and have perpendicular degree at least three. In
the absence of a basis through it one could restore it at zero.
At degree two one could restore it according to the selections on
the two mates. If no outsider without a P-neighbour remains, 049m
already gives the answer.

Take the complete orthogonality graph H of the outside rays only.
The neighbours in P of an outside ray are its **supports**. As
computed in 049m the possibilities are

* no support,
* a singleton in P,
* one of 44 pairs, which fixes the ray at their common perpendicular.

Of the last 44, twelve use perpendicular supports. Write C for
those twelve choices.

There is no isolated vertex of H by the degree bound. H has no
four-cycle by uniqueness of the common perpendicular. Write B for
the boundary, the set of vertices of H with at least one support.
In the search |B| ≤ 6. Every vertex outside B must be in an H
triangle and have H degree at least three.

**Deletion test.** Form R by taking the independent sets in H
meeting every triangle and intersecting each with B. For each
vertex u outside B the same relation for H−u must contain a new
entry. Indeed take a colouring of X−u. If its boundary choice
were available in R, replace the outside selection by the
corresponding one on H. All edges and triangles meeting both P
and H see only B, so the resulting colouring would work on X.

The code records the independent sets of H once. A set missing
some triangles can be used after deleting u precisely when the
missed triangles all contain u, since such a set already omits u.
Sets missing none cannot supply a new boundary choice.

## 2. Assigning supports

Try all supports consistent with B, using a domain of at most
64 choices at each vertex. To reduce symmetry select a boundary
vertex, using only H and its initial domains. Rotate about the
vertical axis by multiples of a quarter-turn, which preserve P.
Keep the least support choice in each resulting orbit at this
vertex. No other assumption on the orientations is made.

Use the following necessary conditions.

* The H degree plus the number of supports is at least three.
* Vertices with a common neighbour in H cannot have a common
  support. Adjacent vertices cannot have perpendicular supports.
  Either violation gives a four-cycle.
* On two vertices with support pairs check the exact positions
  for distinctness and the proposed adjacency or nonadjacency.
  For a vertex with a support pair adjacent to one with a single
  support, cross the first position with that single support.
  The result must have exactly the prescribed support.
* Any H edge belonging to a triangle has no shared support at
  its ends, since the third vertex of the triangle is the common
  perpendicular. Call the other H edges eligible. At a vertex
  outside all H triangles, require C or at least one eligible edge
  to a vertex with a common support. These are precisely the two
  ways to be covered by a mixed basis.

Propagate domain reductions for these tests. Also place vertices
when their support pair is known, or they have two placed H
neighbours, or they have a single known support and a placed H
neighbour. For each position check the exact supports in P and
all contacts and noncontacts with other placed vertices. The
calculation uses primitive integer vectors. The optional propagation
of a position stops if any primitive coordinate exceeds 10⁷ in
magnitude, keeping products and sums within signed 64-bit range.

## 3. Blocking every combination

For every one of the twelve colourings S of P and every Y in R,
at least one of the following must occur.

1. Some vertex in Y has a support in S.
2. Some vertex in B outside Y takes a C position with neither
   support in S.
3. Some eligible H edge with both endpoints in B outside Y
   has a common support outside S.

The first forbids a perpendicular pair of selections. The
other two detect missed mixed bases. These exhaust all possible
failures, since all choices internal to either side have already
been checked.

Search by branching on such a row. A branch of type 1 or 2
restricts one domain. Type 3 takes a possible common support and
restricts both domains accordingly. If a row has no possible
obstruction, there is no completion in this branch. If every
row already has a compulsory obstruction, finish assigning the
support choices individually. A row known to have at least as
many alternatives as the current shortest need not be scanned
further.


## 4. Verification

Use the graph generator from
[047](../interior/047-twelve-interior-rays.md).
At each order it inserts a vertex of minimum degree, forbids a
new square and collapses isomorphic outputs of that step by a
common adjacency record. Deleting a minimum-degree vertex gives
the inductive coverage argument. Its output omits isolated
vertices. Compile once for orders up to eleven and again for
order twelve. Run the [support checker](ck_boundary.cpp) here
with assertions enabled and a C++20 compiler.

```sh
work=$(mktemp -d)
for i in 11 12
do
  g++ -std=c++20 -O3 -march=native -DKS_INTERIORS="$i" \
      ../interior/generate.cpp -o "$work/gen$i"
  "$work/gen$i" > "$work/graphs$i"
done
g++ -std=c++20 -O3 -march=native ck_boundary.cpp -o "$work/boundary"
cat "$work/graphs11" "$work/graphs12" | "$work/boundary"
```

The graph counts are 25,180 and 126,864. Here are the totals
over both runs. The first count is for labelled choices of B
on those H satisfying the triangle and degree requirements
outside B. Each subsequent support search returned no solution.

| Boundary size | Choices | After deletion test | Search nodes | Survivors |
|---:|---:|---:|---:|---:|
| 0 | 8 | 0 | 0 | 0 |
| 1 | 153 | 0 | 0 | 0 |
| 2 | 1,487 | 28 | 70 | 0 |
| 3 | 9,441 | 877 | 7,033 | 0 |
| 4 | 43,380 | 11,153 | 385,607 | 0 |
| 5 | 149,869 | 72,975 | 17,914,297 | 0 |
| 6 | 394,944 | 286,331 | 588,948,739 | 0 |
