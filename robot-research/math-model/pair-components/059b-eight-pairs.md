# A set meeting every basis can generate seventeen further rays

**Theorem, computer-assisted.** Let X be a ray-critical KS system
of at most thirty real rays in dimension three. Impose every
geometric basis and every perpendicular pair. Start with **any**
subset meeting all bases. Add rays of X as soon as they have two
known perpendicular neighbours. When this stops, either all rays
are known or the remaining rays form one connected component
of **at least eighteen** vertices.

Thus at order 29 any twelve rays that meet all bases suffice to
generate the whole system, and at order 30 any thirteen such rays
suffice. In each step take a common perpendicular. If the starting
rays are defined over a field K, so is everything recovered, also
in coordinates for a positive definite metric over K. In particular
if the K-rays meet every basis but some ray is not a K-ray, at
most twelve of the rays can be K-rays.

This improves the previous [fifteen-ray reconstruction](059-seven-pairs.md).
The new obstruction is to **exactly eight disjoint outside pairs**.
The computation generates graphs up to sixteen vertices on one
side and fourteen on the other. The last test uses only linear
equations in the signs of inner products. There is no search for
real coordinates.

## 1. The outside graph

Use S for the set at termination. By 059 we need only exclude the
case of sixteen remaining rays. As in that note, every such ray
belongs to just one basis, with a mate among the sixteen and its
unique neighbour in S as the third ray, called the normal of the
pair. Thus we have eight matched pairs, and possibly some equal
normals. Their induced graph G is triangle-free, has no four-cycle
and has minimum degree at least two.

The graph R on S has at most fourteen vertices and at least three
bases since the full system needs at least eleven by
[036](../frame-average/036-ten-bases-always-colour.md). Every ray
in R can be given one in a colouring of R by
[051e](../connectivity/051e-integer-forced-zero.md).

Mark each subset of the eight pairs that can be hit by an independent
set of representatives in G. Given any colouring of R, drop all pairs
whose normals are selected. The remaining set cannot be marked, since
otherwise the choices combine to colour X. In particular G has
independence number at most six. An independent seven would hit seven
distinct pairs. Select the normal of the eighth in R and discard any
representatives no longer needed.

The generator in [eight.py](eight.py) adjoins vertices of minimum
degree as in 059. The absence of triangles and squares and the bound
on independent sets are hereditary. The new vertex can have degree
at most three in the current graph, since at minimum degree four its
first two neighbourhoods together with the vertex would need at least
1+4+12=17 vertices. Test for an independent seven by looking for six
old non-neighbours of the new vertex that are mutually nonadjacent.
Only at the final order require minimum degree at least two.

## 2. Normals and constraints

For each G try every perfect matching. Partition its eight pairs into
classes with equal normal, calling the distinct normals terminals.
There can be no edge and no common neighbour between endpoints of
different pairs in one class, by uniqueness of the common perpendicular.
Omitting one whole class must leave an unmarked set, since its terminal
can be selected in R and one can drop further pairs from a marked set.

Use two graphs A,C on the terminals.

* Put an edge in A if omitting both classes leaves an unmarked set.
  Two terminals simultaneously selected must satisfy this condition.
* Put an edge in C if some edge of G goes between their classes.
  These terminals cannot be perpendicular since that would give a
  four-cycle.

Each edge of L = C minus A must therefore be represented in R by a
nonperpendicular pair with no colouring selecting both. The following
table gives the counts **with no quotient by symmetry** after the
initial generation of G.

| Data | Number |
|---|---:|
| Outside graphs G | 2,694 |
| Perfect matchings | 52,525 |
| Partitions passing these tests | 112,102 |

Every resulting L has at least three edges and at least four
nonisolated vertices. The tests in [eight.cpp](eight.cpp) verify
both minima as lower bounds before using them.

## 3. Fitting the terminals in the rest of the system

Let H be the subgraph of R induced by vertices in bases of R. Every
vertex of R outside H is a terminal, since in X it belongs to a
basis which must be one of the eight. Use the generator of
[051g](../connectivity/051g-low-degree-mates.md) for all 8,834
triangle-covered graphs H without four-cycles through order fourteen.
Keep at least three bases. List all colourings of H, checking also
that each vertex can be selected. If a colouring of R selects a
vertex of H, restriction to H witnesses this.

Use the descriptions of 059 §3.

* For a vertex of H record all colourings selecting it.
* For a possible terminal outside H, specify its neighbourhood D
  inside H. Different members of D have distance at least three
  in H, or there would be a triangle at the terminal or a square.
  Include the empty choice. Record all colourings of H avoiding D,
  which is a nonempty record for a terminal of R. Different such
  terminals can have the same description. Their neighbourhoods
  have at most one element in common.

Two nonadjacent terminals with intersecting records can be selected
together, using zero elsewhere outside H. This is the reason each
edge of L needs a pair of **disjoint records**.

For efficiency, first append to H just the descriptions outside
H used by nonisolated vertices of L. A description to be appended
must have some possible partner with disjoint record and no known
edge between them. Try all multisets in nondecreasing index order,
never exceeding fourteen vertices in total, nor eight additions.
In this partial graph make the graph of all possible L edges by
taking every nonadjacent pair with disjoint records, even if they
are both additions and their adjacency is still undecided. Require
this graph to have at least three edges, at least four nonisolated
vertices and every addition nonisolated. The exact counts are

| Data | Number |
|---|---:|
| H passing the initial tests | 8,830 |
| H with a multiset passing the tests | 13,355 |

For each such partial graph try all partitions with L fitting in
the available edge and vertex counts. Place its nonisolated
terminals injectively, checking required adjacencies in the
possible L graph. Use up all additions at this stage. Then place
the isolated terminals of L either on unused vertices of H or by
appending new descriptions. At every step forbid adjacency for
C, and for pairs outside A having intersecting records require
adjacency whenever it is already decided. This gives **145,825**
maps, with repetitions.

## 4. Joining and refuting

For each map include G, all its links to the terminals, and all
known edges in R. The only undecided edges are between terminals
outside H. Among them exclude C, insert the mandatory ones from
the last paragraph of §3, and try every subset of the remainder.
Omit any such edge insertion making a triangle or square.
Require minimum degree at least three in X.

There is a particularly short sign refutation of **every** graph
that reaches this point. Use a bit for the sign of each nonzero
inner product between distinct unit representatives. For every
triangle B and every pair x,y outside B expand

    Σ_{z in B} (x·z)(y·z) − x·y = 0.

A single nonzero term is impossible. With exactly two nonzero
terms their signs have to differ. Each such condition is one
affine equation over the two-element field. Ignore all longer
equations and eliminate bits by Gaussian elimination. The counts
include repetitions of the same graph.

| Rays | Graphs tested | Inconsistent |
|---:|---:|---:|
| 28 | 12 | 12 |
| 29 | 4,225 | 4,225 |
| 30 | 93,830 | 93,830 |

In particular the proof does not require the separate full-graph
result for 28 rays, the eleven-base exclusions on 29 rays or any
uncompleted order-18 calculation.

## Reproduction

Run `python3 -B eight.py` in this directory with assertions and
a C++20 compiler. The script builds the two generators and the
joining and sign checker in a temporary directory. It checks all
counts and that no survivor is printed. The full run took about
seventeen seconds on one CPU.
