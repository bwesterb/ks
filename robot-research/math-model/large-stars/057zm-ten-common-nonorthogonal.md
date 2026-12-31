# Ten rays nonorthogonal to both

**Theorem, computer-assisted.** Let an uncolourable family of at
most thirty distinct real rays in dimension three contain two
distinct rays X,Y. At least **ten other rays are nonorthogonal
to both X and Y**.

Write N for the order, d for geometric perpendicular degree,
r for multiplicity in geometric bases, T for the number of such
bases, and H for the indicator that the common perpendicular h
of X,Y belongs to the family. For nonorthogonal X,Y this gives

    2(r(X)+r(Y)) ≤ d(X)+d(Y) ≤ N−12+H.

Indeed d(X)+d(Y)−H other rays are perpendicular to at least
one centre. The degree bound holds also for perpendicular X,Y,
by [047f](../interior/047f-fourteen-interiors.md).
Thus, even with no restriction on T,

* **At most one ray has degree at least ten.**
* With a ray of degree eleven, every other degree is at most
  eight, and every degree-eight ray shares a perpendicular
  with that ray.
* **At most one ray belongs to five bases.** More generally
  r(X)+r(Y) ≤ min(T−7,⌊(N−12+H)/2⌋) using
  [057zk](057zk-two-large-stars.md).

We count all geometric constraints even if only some were
imposed originally. Impose all of them from now on. We make
no criticality assumption.

## 1. A small contradiction would have too many neighbours

For perpendicular X,Y the interiors of the frame X,Y,h already
give at least fifteen such rays by 047f. Assume X,Y are
nonorthogonal. Let F be the set counted in the theorem.
Suppose f = |F| ≤ 9.

An X-leaf is a ray perpendicular to X other than h. Write
Lₓ for the number of X-leaves and define Y-leaves similarly.
The two leaf sets are disjoint. The total is

    N = 2+H+Lₓ+Lᵧ+f.

At X, call the other rays nonorthogonal to X **active**.
They are Y, the Y-leaves and F. With X selected, every basis
through X is satisfied. From each remaining basis delete the
neighbour of X if there is one. The resulting context is an
active triple or an active pair spanning X. No independent
selection on the active rays can meet every context, since
it would extend by selecting X and setting its neighbours
to zero.

### Every restriction to at most sixteen active rays retaining Y is colourable

Restrict by dropping vertices and every context containing
a dropped vertex. Even all active perpendicular pairs as
exclusions and all active triples and pairs spanning X as
contexts are allowed.

The minimum contradiction needs at least fifteen vertices
by [028](../active-rays/028-fifteen-active-rays.md). At fifteen
the same note gives the complete graph of perpendicularities
of the unique possibility. Its maximum degree is four and
every vertex lies in a triple. A fifteen-vertex subset that
includes Y has at least five Y-leaves, contradicting the
maximum degree. A fifteen-vertex subset omitting Y has at
least six Y-leaves. A triple in the subset contains at most
one Y-leaf since the common perpendicular of any two such
leaves would be Y. The two other vertices belong to F and
cannot serve at a different leaf. Indeed each ray of F
has at most one neighbour among the Y-leaves by uniqueness
of the common perpendicular with Y. Six leaves would need
at least twelve rays of F.

Consequently any sixteen-vertex contradiction retaining Y
would be minimal under vertex deletion. By
[030, Enumeration on 16 active rays](../active-extension/030-seventeen-nonorthogonal.md)
its full perpendicularity graph has maximum degree five.
Specifically one may saturate the contexts on these sixteen
vertices. The search in 030 keeps every active triple and
minimises first the pair requirements and then the extra
edges. The one remaining graph admits no further active
edge. This part of 030 uses only the sixteen vertices and
their state. Here Y has at least six neighbours, impossible.

### Occupied leaves

A Y-leaf is occupied if it has a neighbour in F. Delete
all unoccupied Y-leaves in the active problem at X. A
contradiction remains. Indeed an unoccupied leaf has no
active neighbour except Y and possibly its mate in a
basis through Y. With X selected, its only possible
context is this basis, or a pair with Y from a basis
through h. Restore the unoccupied leaves one wing at a time,
where a wing is a basis through Y. If the wing is missed
choose one of the removed leaves. Otherwise restore them
at zero. No other active ray outside the wing can conflict.
An unoccupied leaf outside every wing can be set to zero.

There are at most f occupied Y-leaves by the common
perpendicular rule. The reduced contradiction has at most
1+2f vertices, so **f ≥ 8**. We use also

* At least eighteen rays are active at each centre by
  [030c](../active-extension/030c-eighteen-nonorthogonal.md).
* If there are exactly eighteen, all are necessary for the
  active contradiction by
  [030d](../active-extension/030d-eighteen-active-reduction.md).

At f = 8 the reduced contradiction requires all eight
possible occupied Y-leaves. Every ray in F has its own.
The original active count must exceed eighteen, so Lᵧ ≥ 10.
Likewise Lₓ ≥ 10. Thus N = 30 and H = 0.

Write t for the number of bases entirely in F. At f = 8
these and the bases through Y are the only ones untouched
at X, meaning that they contain no neighbour of X.
In fact no Y-leaf can complete a pair in F, and a basis
containing two Y-leaves must contain Y. By
[056y](../base-types/056y-the-cost-of-a-common-mate.md)
at least r(Y)+4 bases are untouched at X, so t ≥ 4.
Four bases require at least nine rays. Their bipartite
incidence graph is a forest since a cycle on two, three
or four bases would give a repeated intersection,
a triangle forcing identical bases, or a square of rays.
With twelve edges the forest has at least thirteen vertices.
This excludes f = 8.

## 2. Nine rays and the two leaf sets

With f = 9 we may pad to N = 30 by adding distinct
X-leaves away from h. This preserves f and H, and adding
constraints preserves uncolourability. Exchange X,Y to
make Lₓ ≥ Lᵧ. Since Lᵧ ≥ 8 by 030c, there are only four
rows to check.

| H | Lₓ | Lᵧ | d(X) | d(Y) |
|---:|---:|---:|---:|---:|
| 0 | 11 | 8 | 11 | 8 |
| 0 | 10 | 9 | 10 | 9 |
| 1 | 10 | 8 | 11 | 9 |
| 1 | 9 | 9 | 10 | 10 |

Every member of F is essential because deleting it would
give f = 8. Consequently it belongs to a basis and has
degree at least three. Otherwise restore it at zero if it
belongs to no basis, or restore it to complete its only
basis if of degree two. It has at most one neighbour among
the X-leaves and h, and likewise on the Y side. Thus the
graph on F of all perpendicularities has no isolated vertex.

When present, h has degree at most six. If X,h are in
a common basis, their mate has degree at least two and
the degree sum is at most eighteen by 047f. Otherwise
047f gives d(X)+d(h) ≤ 15. Put δₓ = 1 if X,h share a
basis, zero otherwise. Call the third member A when present.
Use δᵧ and B at Y. Both indicators are zero when H = 0.
The only neighbours of A or B in the opposite centre's
perpendicular plane are h.

### Four kinds of bases outside the two stars

There are R = T−r(X)−r(Y) ≥ 7 bases through neither centre
by 057zk. Each contains at least one member of F, since
two rays in either centre's perpendicular plane would
require that centre. The possibilities are

1. A triangle in F.
2. An edge in F completed by an X-leaf, marked X, or by
   a Y-leaf, marked Y.
3. An edge in F completed by h, marked h.
4. A single vertex of F with one X-leaf and one Y-leaf.
   Call the vertex a singleton for this marking.

The marks are on edges belonging to no triangle in F.
The X marks together with the h marks form a matching.
Indeed the completing normal and one endpoint determine
the other endpoint. The same holds for Y. A singleton
cannot be in a marked edge for the same reason. It can be
in an F triangle. No leaf can serve two singletons because
it has at most one neighbour among the opposite leaves.
There is at most one h mark. Two would give h degree
at least 6+δₓ+δᵧ, impossible even when both indicators
vanish by d(X)+d(h) ≤ 15 in that case.

Write aₓ,aᵧ for the numbers of marks of the two centres.
The count of untouched bases at X and 056y give

    r(Y)−δᵧ+t+aᵧ ≥ r(Y)+4−δₓ−δᵧ.

Thus t+aᵧ ≥ 4−δₓ and t+aₓ ≥ 4−δᵧ.

In a marked edge uv at X or h, X belongs to the plane
spanned by u,v. For unit representatives and a neighbour
w of u in F other than v,

    |X·w| = |X·v| |v·w| < |X·v|.

All these strict comparisons must be acyclic. Use the same
test at Y.

### Generating the markings

The [driver](two_planes.py) adds vertices to a graph with
no squares. The neighbours of a new vertex must have
pairwise disjoint old neighbourhoods. Keep one copy up
to relabelling. To canonicalise, refine ordered colour
classes by the neighbour counts into each class. When
stable, individualise one vertex in a smallest nonsingleton
class and refine again. Take the least final adjacency
word over all such choices, skipping vertices exchanged by
a transposition preserving the graph and classes. On nine
vertices there are 1,230 graphs, of which 879 have no
isolated vertex.

The [checker](two_planes.cpp) takes each of the 879 graphs,
enumerating marks on its edges outside triangles subject
to the matching conditions. For equal leaf counts we may
make the first centre mark an X mark. Enumerate sets of
singleton vertices among those outside marked edges,
including every such vertex not in a triangle.
Use the tests above. Also require the choice X = Y = 1
to fail. This means no independent set of F meets every
triangle, every marked edge and every singleton.

## 3. Assigning leaves on one side at a time

Consider X = 1. This sets h and all X-leaves to zero.
We can check impossibility using the Y side alone. Write
L = Lᵧ. A group is the set of members of F assigned to
a particular Y-leaf, meaning the vertices perpendicular
to it.

### The groups

At least seven Y-leaves are occupied by §1, or all eight
if L = 8. This immediately bounds aᵧ plus twice the number
of h marks by two, or one if L = 8. A marked Y pair
uses two vertices at one leaf. An h pair uses two vertices
which cannot be assigned to any Y-leaf.

Keep each Y pair together. Every singleton must also
be assigned. For all other vertices of F outside the h
pair allow the choice of a Y-leaf or no assignment.
A vertex of degree one in F must be assigned, by its
degree in the full family. Generate the nonempty groups
as a partition, in order of first use. Check that

* two vertices of a group are adjacent only if they form
  a Y pair, since their unique completion would be this leaf,
* no two have a common neighbour in F, and
* each group contains at most one singleton.

Allocate the groups to leaves of the following kinds,
allowing empty leaves as well.

* If δᵧ = 1 allocate one leaf as B. Its group cannot
  contain a singleton. Its number of Y pairs is at most
  R−6. Indeed every basis through a centre is touched at
  h, as is every basis at B. By
  [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
  at least six must be untouched.
* Choose a set of unpaired leaves, those outside any
  wing. A leaf of this kind with no Y pair or singleton
  in its group belongs to no basis.
* Partition the remaining leaves into pairs, each giving
  a wing. Two vertices in opposite groups cannot be
  adjacent since this would give a square.

An unpaired leaf outside every basis may be removed.
So may B with empty group since its only neighbours
are Y and h. These removals preserve uncolourability
even when done together. Thus at most L−8 such leaves
are allowed in total. Indeed at least eighteen active
rays at X would still be needed by 030c.

For each group define its load as the number of vertices
plus one if it contains a singleton. This counts the F
contacts and any compulsory contact with an X-leaf. An
unpaired leaf has degree at least one plus its load, and
a leaf in a wing at least two plus its load. By 047f,
each unpaired load and each sum of two loads in a paired
wing are at most 14−d(Y). At B impose the corresponding
basis degree bound using

    d(h) ≥ 2+δₓ+δᵧ+2[number of h marks].

### The active choices

Take each independent set U of F hitting every triangle
and every edge marked X or h. For each Y-leaf with
group C the allowed values relative to U are

* one if C is disjoint from U,
* zero if U meets all Y pairs in C and contains every
  singleton in C.

Indeed these check all exclusions against U and all
remaining bases outside the wings.

Initially Y = 0 must be impossible, since we have set
X = 1. This means no U allows B to receive one when
present, every unpaired leaf to receive some value, and
every paired wing to use opposite values on its leaves,
all simultaneously. The test uses bit masks over U.

Next drop one Y-leaf if L = 8 or all but six if L ≥ 9.
For each such deletion a selection must now be possible
at X = 1 by 030d or the sixteen-ray bound of §1 respectively.
A deletion drops the leaf and its incident contexts. The
same list of U applies. For Y = 0 the old test is changed
only by omitting the leaves dropped and the wings they
met. An opposite leaf that remains in a dropped wing must
still receive some allowed value. For Y = 1 every remaining
leaf must allow zero. The checker uses one bit per deletion
to test all these conditions with both choices of Y.

Repeat this entire calculation with X and Y exchanged.

## 4. Joining the two sides

Take each pair of surviving assignments with the same
marked graph and indicators. Insert the compulsory edges
and all contacts specified by the groups. At each singleton
the two assigned leaves must be perpendicular. When h
is present try all possible sets of additional F neighbours
there. They must be unassigned to leaves on either side.
Keep d(h) ≤ 6. Reject squares and require exactly
R+r(X)+r(Y) triangles, all of which are already specified.

The only undetermined contacts now join X-leaves to
Y-leaves. They form a partial matching by uniqueness of
the common perpendicular. They cannot involve A or B
and cannot create triangles or squares.

Use the current set of contacts to bound degrees and

    k(v) = Σ over basis mates u of (r(u)−1)
         + Σ over other perpendicular neighbours u of r(u).

Use the inequalities of
[057zj §4](057zj-eight-off-frame.md) that do not require
criticality. Each degree is at most eleven. On a basis the
degree sum is at most eighteen, and the number of entirely
interior bases T−1 + Σ(r(v)−1−k(v)) is nonnegative, with
the sum over that basis. At each extra pair the degree sum
is at most fifteen and the sum of the two k values is at
most T−4. At every vertex require r+k ≤ T−6. All these
are necessary even at rays of multiplicity zero.

With X = Y = 0, find an independent selection hitting
every basis of the current graph, preferring selections
with few available cross pairs inside. If it contains
none the node is excluded. Otherwise branch on the first
such pair present in an extension. Once there is no
selection, apply the
[squared cosine interval test](../squared_intervals.hpp)
to the current graph at depth 32. Excluding this graph
excludes all its extensions.

## 5. Reproduction

Run in this directory with assertions and a C++20 compiler.

```sh
python3 -B two_planes.py
```

An optional argument restricts the run. For example
`10-1` means d(X) = 10 with h present.

A profile is a graph, its markings and both indicators
δₓ,δᵧ after the tests of §2 and the initial bound of §3
on the number of marks. Pairings count combinations of
the two separate assignments. Graphs count the choices
after assigning the neighbours of h and testing squares,
triangles and the degrees within F's full neighbourhood.
Nodes count the matching search and intervals count
terminal graphs.

| Run | Profiles | Pairings | Graphs | Nodes | Intervals | Unresolved |
|:---|---:|---:|---:|---:|---:|---:|
| 11-0 | 11522 | 4 | 4 | 63 | 0 | 0 |
| 10-0 | 23320 | 249172 | 67665 | 777710 | 224346 | 0 |
| 11-1 | 220241 | 55515 | 45087 | 253580 | 12282 | 0 |
| 10-1 | 207938 | 8139022 | 2585787 | 19178212 | 2594736 | 0 |

All four cases are excluded. This proves the theorem.
