# Completing all extra pairs gives a 3-connected graph

Take a ray-critical KS family of distinct real rays in dimension
three with all geometric bases and pairs imposed. Write G for
the graph on rays, N for its order, T for the number of bases
and E for the number of extra perpendicular pairs, those in no
basis. The number of edges of G is 3T+E.

For every extra pair xy make one additional frame xy* with
**its own local third slot**. Let H⁺ join two of the T+E
frames whenever they share an original ray. This is the graph
in [060](../holonomy/060-frame-rings.md). The graph of just the
T original bases may be highly disconnected.

**Results, using earlier computer-assisted bounds.**

1. Through **31 rays**, H⁺ with its degree-two vertices suppressed
   is a simple **3-vertex-connected** graph. In H⁺ itself a cut of
   two frames can only strand one degree-two added frame.
2. Keep the bipartite graph I of frames and original rays instead,
   with one edge for each incidence. Suppress every chain of
   degree-two vertices, retaining its length. The resulting graph K
   is simple at every order and **3-vertex-connected through 30**.
   At 31 the only possible two-vertex cuts in K are two rays
   bounding a Clifton gadget.
3. From H⁺ one can recognise the original bases and recover every
   perpendicular pair. Once bits are assigned to rays in three
   or more frames, colouring reduces exactly to **matching**.
   With no full basis in a flat structure the odd components in
   the matching obstruction are just paths or cycles of bases.

Here a full basis has all three rays shared among original bases,
and flat means no ray occurs in more than two original bases.

## 1. Formal and geometric completion

Write r(x) for the number of original bases on x and e(x) for
its number of extra neighbours. Then

    d(x) = 2r(x)+e(x),     k(x) = r(x)+e(x).

Every ray occurs in a basis and has d ≥ 3. Otherwise restore it
at zero or restore the only missing basis according to its two
other slots. Hence k ≥ 2. A local third slot gets one exactly
when both its original neighbours get zero. This is a bijection
on colourings. Completing a pair to its actual geometric normal
is legitimate, but identifying two coincident normals or imposing
other new right angles can add constraints. For example, take two
orthogonal pairs in one plane with no common ray. Both have the
same normal. The old problem allows selecting a ray of the first
pair and neither of the second, giving different local bits.

The nontrivial maximal cliques of H⁺ are exactly the original
rays, of clique sizes k(x). Indeed three pairwise intersecting
frames with different intersections would give three pairwise
perpendicular original rays. Their unique frame already occurs
as an original basis. No one of the three pairs is extra, and
two originals could not complete one pair differently. Now use
the triangle argument of [108 §1](108-what-the-graph-of-bases-determines.md).
Thus each vertex in exactly three nontrivial maximal cliques
is an original basis and each in two is added. Every ray pair
sharing a frame is perpendicular, which recovers G.

For realisability the old rays are required distinct. Orthogonal
frames with the indicated original slots shared are equivalent
to these right-angle equations. Check other original pairs too
when requiring the graph to be exact. No distinctness condition
on the new normals enters this equivalence.

## 2. Which chains disappear

In I all original bases have degree three, all added frames
degree two, and a ray has degree k. This graph has girth at
least ten. Lengths four and six were excluded above and length
eight would give a square on four original rays. A degree-two
ray is either ordinary in two bases without extras, or private
in one basis with one extra neighbour.

Call a retained ray one with k ≥ 3. Every suppressed path
between retained vertices has one of the following five types.

| Endpoints | Length in I | Interior in order |
|---|---:|---|
| Two original bases | 2 | Ordinary ray |
| Two original bases | 4 | Private ray, extra frame, private ray |
| Original basis and retained ray | 1 | Empty |
| Original basis and retained ray | 3 | Private ray, extra frame |
| Two retained rays | 2 | Extra frame |

This is exhaustive since every ray is in an original basis.
The girth bound now excludes loops and parallel edges in K.
If h is the number of retained rays and the five counts in
table order are a,b,c,d,e, then

    |V(K)| = T+h,       N = h+a+2b+d,
    3T = 2a+2b+c+d,    E = b+d+e.

The two kinds of vertices and path lengths suffice to recover
the whole incidence graph. The length-four links form a forest
by [056bh §3](../base-types/056bh-cubic-arrows.md). In fact
each tree has at most three bases through N = 29 and at most
four through N = 31. For a tree on s ≥ 2 bases point every
link towards one leaf and mark all bases but that leaf, in
increasing distance from it. These are allowed predecessor
steps of 056bh §1 starting at the leaf's private endpoint.
At least 2s−3 private rays disappear. By
[093](../forced-one/093-two-wings-at-twenty-four.md) at least
25 covered rays remain, so 2s ≤ N−22.

In H⁺ the degree of a frame F is Σ(k(x)−1) over original x in F.
Only added frames can have degree two, and both endpoints of
such a pair are private of degree three in G. The two neighbours
are distinct disjoint original bases. There is only one possible
such link between them since two different contacts would make
a square or give a common ray. Suppressing these vertices in H⁺
therefore gives a simple graph as well.

## 3. A cut in the ray graph

Here are the only earlier cut results needed. The ray graph
stays connected after deleting one ray by
[051](../connectivity/051-cuts-and-types.md). Through 31 rays,
if deleting p,q disconnects G then
[054b](../small-cuts/054b-two-vertex-cuts.md) gives exactly two
components. With p,q restored, one side forces a one while the
other has eight or ten rays. The former side needs 25 rays by
093, leaving only N = 31 and the eight-ray Clifton gadget.
The 25-ray side forces **both p and q to one** and the terminals
are nonorthogonal.

Each terminal then lies in at least **two frames on each side**.
In the gadget it has two separate extra neighbours. On the other
side, if p is in at most one frame, every colouring there after
deleting p extends. For one extra pair give p zero, and for
one basis let its mates decide. This would force q to one on
24 rays, contradicting 093. The same holds with p,q exchanged.

## 4. Transferring a separator

Delete at most two frames from H⁺. Partition its remaining
components into two nonempty groups. A ray used by one group
cannot be used by the other. Assign rays in no surviving frame
arbitrarily. In each deleted frame meeting both parts, remove
one ray on a singleton side of that frame. This uses at most
two rays and separates G if both groups had at least three
original rays to start with.

This is impossible by §3. Indeed even at 31 a two-ray cut
obtained this way would have to use two distinct crossing
frames with one different singleton p,q chosen in each. Those
terminals cannot share a frame. Thus p has at most one frame
into the part opposite its assigned part, contradicting §3.

Each group has at least two rays. If only two it consists of
a single extra frame. Its neighbours must be precisely the
two deleted frames. Since there is at most one such degree-two
frame with these neighbours and there are more than four
original bases, all other survivors are together. This proves
both assertions about H⁺, since suppressing such vertices
preserves paths between the remaining vertices.

For K delete at most two vertices, rays or bases. Instead delete
the same vertices in I. Subdivision does not change connectivity
between surviving vertices of K. We show that every component
containing a survivor of K contains a surviving original basis.
Otherwise its surviving vertices of K are all retained rays.
Each must have had a neighbour among the deleted bases. There
are at least two such rays since K is simple of minimum degree
three. For exactly two they would be adjacent to each other
and to both deleted vertices. But a retained-ray edge represents
an extra pair, so they cannot have a common basis.

If there are at least three such rays, each is in a deleted
basis. With only one deleted basis they are all mutually
perpendicular there, so they cannot be connected by any
retained-ray edge. With two deleted bases U,V the same argument
forbids an internal edge at a ray in both, or between two rays
in the same basis. There can be at most one extra pair between
U,V. Again these rays cannot be connected.

Partition the surviving components of I containing bases into
two groups as before. Assign any unused rays arbitrarily,
omitting any already deleted. In a deleted basis split between
the two sides, remove a singleton as before. If s rays and t
bases were originally deleted then at most s+t ≤ 2 rays have
now been removed. Each group retains at least 3−s−t ≥ 1 ray
of a surviving basis. All remaining perpendicular pairs are
internal. By §3 the only possible cut uses two retained rays
at order 31. If a terminal came from a deleted basis it would
again have at most one frame into the opposite side. This
proves the claim for K.

## 5. Matching and odd components

Take any disjoint family of the cliques of size at least three
in H⁺. This fixes bits on all retained rays, using one exactly
on those in this family. Discard frames in those cliques. On
the remaining vertices use as edges just the cliques originally
of size two with both endpoints still available. A colouring
is precisely a matching there covering every remaining original
basis. Added frames can be left unmatched. The corresponding
local slots receive one. Each matching yields one colouring.

Here is an exact obstruction if no such matching exists.
For some vertex subset U of this last graph, deleting U
leaves **more than |U| odd components made solely of original
bases**. Necessity of the opposite inequality for existence
is immediate because each such component must send a different
matching edge to U.

For sufficiency use the perfect matching criterion proved
by the argument in [041 §1](../matching/041-shared-rays.md).
Add enough dummy vertices to make
the order even, taking at least as many dummies as original
vertices of this matching problem. Make the dummies a clique
and join them to all optional vertices. A perfect matching
is equivalent to a matching covering the required vertices.
Indeed use a fresh dummy for each unmatched optional vertex,
then match the even number of remaining dummies in pairs. A violating deletion set
cannot remove every dummy. Write U for the original vertices
it deletes. All surviving optional vertices are in the one
component containing the surviving dummies. A violation has
at least two excess odd components by parity. Discarding that
one component leaves more than |U| required-only odd components,
as claimed.

Between original bases the only remaining edges are ordinary
rays without extra contacts. In a flat structure with no full
basis they form paths and cycles, even after arbitrary deletions.
The obstruction then counts only odd paths, including singletons,
and odd cycles which have lost every optional outlet.

## 6. Example and size check

Run `python3 -B completed.py` from this directory. The script
[completed.py](completed.py) computes the two graphs, checks
every pair of vertex deletions and compares matching counts
with direct colouring. Here are the sizes. Control numbers
are one-based line numbers from the
[interval tests](../../experiments/interval-test/README.md).
They are abstract uncolourable graphs.

| Example | Components before completion | T+E | h | Order of K | Two-frame cuts in H⁺ |
|---|---:|---:|---:|---:|---:|
| [CK31](../../experiments/local-minimality/ck31.txt) | 1 | 37 | 27 | 44 | 0 |
| built 4 | 5 | 37 | 25 | 38 | 0 |
| built 5 | 5 | 41 | 29 | 42 | 0 |
| built 6 | 6 | 37 | 26 | 39 | 0 |
| eleven 54 | 7 | 38 | 20 | 31 | 2 |

Neither smoothed graph has a two-vertex cut in any example.
In CK31 the twenty new normals are distinct, four have a third
perpendicular original ray and none are perpendicular to each
other. The matching count also agrees with direct colouring
on all four deletions of one ray retaining the degree and
coverage hypotheses.

The graph K need not be smaller than the original ray graph.
In built 5 there are no degree-two rays to eliminate. The
connectivity test also passes in all four controls. Thus the
reduction gives structural conditions and an exact colouring
test, with no speedup claimed.
