# Both signs occur with any prescribed branches at one ray

Take a ray-critical KS family of **at most thirty** distinct real
rays in dimension three. Impose all geometric perpendicular pairs
and bases. Use one site per basis and one per extra pair, meaning
a perpendicular pair outside the bases. As in
[083](083-counting-by-rings.md), a loop is a subgraph of the
ray-site incidence graph with no vertex of degree one.

**Theorem.** Choose **any ray x** and **any subset J of at least
two of its sites**. There are connected loops using exactly J
at x with both possible parities of the number of degree-two
sites. Thus at uniform thirds **both signs occur** among the
connected contributions to this local sum. In fact one of the
two loops can be obtained from the other by deletion.

This is a limitation on using just the sign in
[083b](083b-reading-the-deletions.md) as a search test.
The numerical cancellations, the additional avoidance and
even-degree restrictions there and the selection frequency of
a particular neighbour are separate questions. The proof below
is by hand from earlier computer-assisted bounds. It does not
use an order-29 or order-30 exhaustive search, or assume
three-vertex-connectivity.

For the connected-component grouping of [083 §3](083-counting-by-rings.md),
the residual factor of either loop is strictly positive.
Indeed take a colouring after deleting x, allow separate choices
at x, then keep the resulting choices on the surviving sites.
Marginalising any now missing slots preserves positive weight
and the surviving glued rays still agree.

## 1. The largest loop with the prescription

Write n for order, T for the number of bases and E for the number
of extra pairs. At x take r bases and m extra pairs. Put

    k = r+m,          d = 2r+m,        j = |J| = u+v,

where J keeps u bases and v extra pairs. Thus d is the degree in
the perpendicularity graph G and k is the degree in the incidence
graph. Every ray belongs to a basis and has incidence degree at
least two, by restoring a deleted ray otherwise.

Remove all k−j unwanted incidences from x. Drop each unwanted
extra site xy, and if y now has degree one, drop y and its
remaining incidence too. These last rays are precisely the private
rays whose only extra neighbour was x and whose site xy was
dropped. Write b for their number, so b ≤ m−v. They lie on
different bases and none on a basis through x. Indeed two
perpendicular neighbours of x complete a basis through x, which
would preclude an extra pair. Thus no more deletions are needed.
Each affected basis still has degree two.

Call the result L. It is connected. Even if x is left out entirely,
the remaining rays are connected by [051](../connectivity/051-cuts-and-types.md).
A basis through x keeps the link between its other two members.
Pruning leaves preserves connectivity and x has j links back
into the remainder. For L we have

    n−b rays,        s = T−r+u−b sites of degree three,
    cycle rank β = 2T+E−n+1−k+j.

Indeed the original counts were 3T+2E incidences on n+T+E
vertices, and trimming leaves has no effect on cycle rank.

Compress every chain with inner vertices of degree two into one
edge, retaining x even when j = 2. Call the resulting multigraph H.
It has x, s sites, and a other rays of degree at least three, with

    e = β+s+a edges.

There are branch sites since s ≥ T−k ≥ 6 by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
In fact each extra neighbour accounts for at least one separate
basis meeting x's perpendicular plane besides the r through x.
For an edge of H let t be the number of inner **rays** on its
chain. The incidence graph has girth at least ten, since distinct
sites cannot meet twice, three mutually perpendicular rays belong
to a single basis, and two rays have just one common perpendicular.

## 2. Bridges

Suppose L admits no connected deletion keeping J and reversing
the sign. Each bridge of H then joins a site F directly to a ray
y having a chain back to itself with t = 4. Different bridges
give different such chains. Here is the verification.

First consider a bridge in L. Outside x the surviving rays remain
connected without x, so the bridge cannot be at x or at a kept
extra site through x. In the incidence graph with x deleted and
all extra sites through x removed, this incidence is still a
bridge. Indeed the only further losses outside x in L are leaves.
The graph G minus x has no bridge by 051. Thus a separating
incidence has to be yF for a basis F with three slots before
pruning. A two-slot site would give a bridge in G minus x.
The side of y must contain a further ray. Otherwise y is a leaf
after deleting x, and either it too was deleted or the retained
extra site xy connects it through x and a different retained
incidence to the rest.

It follows that x,y form a vertex cut in G. By
[054b](../small-cuts/054b-two-vertex-cuts.md), there are exactly
two components after their deletion. One side, with x,y restored,
is the eight-ray Clifton gadget. On this side neither x nor y
has a basis, so F belongs to the other side. The entire gadget
has bases and extra pairs

    (2,5,7), (3,4,6),       x6, x7, y4, y5, 23.

The six numbered rays have no outside links. The only link from
y to the large side away from x is F, by the bridge property.
Thus y has incidence degree three in L.

F still has three incidences in L. In fact if it had lost a
private leaf w, the incidence of its other surviving member z
would also be a bridge. Applying the same argument gives a
second six-ray side attached at z. These sides are disjoint,
being on opposite ends of the bridge through F. They would
exhaust G with x,y,z,w, giving order sixteen, whereas a two-ray
cut needs order at least 29 by 054b.

If J keeps any link to the gadget, it must keep both x6 and x7
and nothing else. Otherwise x bypasses the bridge. In this case
delete the chain from the first gadget basis to the second via
2, the pair 23 and 3. Both bases drop to degree two, one pair
site disappears and the remainder is still connected through y.
This reverses the sign, contrary to our supposition.

So neither link is kept. The rays 6 and 7 are pruned and there
remains the ring y,4,3,2,5,y. Its four inner rays have incidence
degree two. This gives the claimed chain at y, which has just
one other link, the bridge to F. In particular every bridge in
L was already a single link between retained vertices of H, and
the description applies equally to bridges of H.

## 3. Deleting a chain or a whole star

Assume still that a sign change is impossible. For each nonbridge
edge between distinct vertices of H away from x, delete the
chain. Both ends retain degree at least two, connectivity is
preserved, and exactly t+1 sites change their degree-two status.
These are the internal sites together with any site endpoints.
Thus **t is odd**. A chain back to itself has at least four
inner rays by girth.

Consider a site of H incident to neither x nor a bridge. It
cannot have a chain back to itself since its third edge would
be a bridge. If it has three distinct neighbours, remove the
site together with all three chains. The remainder is connected,
since a separating vertex of degree three would have an incident
bridge. The three other ends keep degree at least two. The sum
of the three individual parity changes is even. But this counts
the central site three times, whereas it now disappears directly
from degree three and makes no contribution. Thus this deletion
reverses the sign.

Consequently each such site has parallel edges to some neighbour.
The two chains have odd t values and together make a cycle on
at least five rays. If the neighbour is a ray, their t values
sum to at least four. If a site, they sum to at least six.
Beyond one inner ray per edge this supplies **two extra rays
per site** even if both ends use the same pair. Pairs for
different neighbours cannot share an edge. At three parallel
edges choose the same pair at both ends.

Let g count bridges and c count sites of H adjacent to x.
There are j edges at x since H has no chain from x back to
itself. Such a chain would separate the other vertices on
deleting x. Each of the c sites needs at least one inner ray
on its connection to x except for the u direct connections.
At least s−c−g sites are subject to the parallel-edge count.
Each bridge guarantees a surplus of three on a distinct chain
back to a ray by §2. These surpluses are disjoint. Thus

    n−b = 1+a+Σ t
        ≥ 1+a+(e−j−g)+(c−u)+2(s−c−g)+3g
        = 1+2a+3s+β−j−c−u.

Using c ≤ j, b ≤ m−v and the formulas of §1 gives

    2n ≥ 5T+2+2a+(E−m)−2d+j.

Put z = n−19−d ≥ 0 by
[030c](../active-extension/030c-eighteen-nonorthogonal.md).
A single sign therefore requires

    4n ≥ 5T+42+(E−m)+2a+2z+(j−2).                              (1)

There is also a version independent of KS criticality.
For a family covered by its geometric bases, with every ray on
at least two sites, G remaining connected after any two vertex
deletions, d ≤ n−19 and k ≤ T−6, the same inequality is
necessary for only one sign. In §2 there are then no bridges
because G minus x has no cut vertex or bridge. Thus the
two-sign test already follows from purely structural conditions
whenever the counts contradict (1).

## 4. The order bound

At least 2n−3T rays are private, since each nonprivate ray uses
at least two occurrences. Each private ray needs an extra pair.
With δ = 1 if x is private and 0 otherwise, this gives

    2(E−m) ≥ 2n−3T−δ−m,           δ+m ≤ k ≤ T−6.

Consequently (1) gives 6n ≥ 6T+90+4z. Equality n = T+15
would need z = 0 and δ+m = k = T−6. This gives r = δ = 1
and d = T−5, contradicting d = n−19 = T−4. Thus n ≥ T+16.
Since [056x](../base-types/056x-twelve-through-thirty.md)
gives T ≥ 12, only six cases remain.

By (1) and m ≤ T−7 we have E ≤ 4n−4T−49. Compare the lower
bounds in the last column.

| n | T | Maximum E from (1) | Minimum E |
|---:|---:|---:|---:|
| 28 | 12 | 15 | 16 |
| 29 | 12 | 19 | 26 |
| 30 | 12 | 23 | 27 |
| 29 | 13 | 15 | 19 |
| 30 | 13 | 19 | 21 |
| 30 | 14 | 15 | 16 |

At 28 rays and twelve bases
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md)
gives multiplicity at most two, hence exactly eight shared rays.
At each such ray its shared mates and extra neighbours together
number at most four by 057zh. Its cost U in
[046f](../winner-backup/046f-both-mates-and-high-rays.md)
is at most 4·155524 by the table there. The same note's first
inequality gives

    10⁷ ≤ 155524 (2E + 8·4),

which fails for E ≤ 15. The next two rows use
[066f](../flat-cycles/066f-three-interior-edges.md) and 056ay.
The last three follow from
[046b](../winner-backup/046b-sinks-and-candidates.md),
[046c](../winner-backup/046c-six-cycle-savings.md) for multiplicities
at most two and [046g](../winner-backup/046g-extra-pairs-with-high-rays.md)
otherwise. This contradicts (1) throughout, proving the theorem.
