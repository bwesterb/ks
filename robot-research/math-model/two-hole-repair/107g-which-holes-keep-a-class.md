# Which other holes can keep a label class?

Use the perpendicularity graph G of distinct real rays in dimension
three, covered by T geometric bases. Assume KS uncolourability. A KS
colouring is an independent selection meeting every basis. A proper
labelling uses three labels, with perpendicular rays different. A
private ray occurs in one basis, a shared ray in at least two.

Fix a hole x and one **entire** label class C of a proper labelling
off x and y. A partner is a possible second hole keeping exactly C
as that class. The other two labels may change. Join two partners
if a labelling permits a move between them, leaving all other labels
unchanged. This means giving the old hole the label of the new one.

**Hand theorem.** Write D = C ∪ {x} and K = G−D. If K is
nonbipartite, the partners are the intersection of all odd cycles
of K and the moves are the intersection of their **edge sets**. For flat
systems, meaning multiplicities at most two, one can always choose
x and C from some two-hole labelling, if one exists, so that

* all partners are shared and every move is on an edge of a basis,
* the graph of partners and moves is an odd cycle or a disjoint
  union of paths, counting isolated vertices as paths,
* with ℓ partners and g paths, **ℓ + 2g ≤ T**, where g = 0 for
  the odd cycle.

With thirteen bases this leaves at most four paths. Four paths
require four or five partners and an almost prescribed graph K.
[107h](107h-three-runs-through-thirteen.md) excludes this case
through order 30 by working with K directly and reinserting D.

## 1. The odd cycles give the entire graph

A proper full labelling or one with a single hole of multiplicity
at most two gives a KS colouring. Indeed at least one of the
three classes meets every basis. Thus in the flat setting K is
nonbipartite. For the discussion in this section it suffices to
assume that K is nonbipartite.

A ray v in K is a partner exactly when K−v is bipartite. This
proves the intersection claim. Likewise a move from v to w gives
a binary labelling of K with only vw monochromatic. Conversely
if the edge vw lies in every odd cycle, K−vw is bipartite and
v,w must receive the same label. Erase either of them. These
labellings keep the class C and yield the required move. Thus
each move occurs in exactly 2^(c−1) pairs of labellings up to
exchanging the two remaining labels, where c counts components
of K. Indeed deleting vw preserves their number since this edge
belongs to a cycle.

Choose any odd cycle, and mark on it the ℓ partners. Every move
lies on this cycle. If all cycle edges permit moves then it is
the entire graph of partners. Otherwise the number g of path
components equals ℓ minus the number of moves. Equivalently g counts
the gaps between consecutive marks that are **not** a single edge
common to every odd cycle. On a cycle with two marks there are
two gaps, and one mark gives one gap.

Consecutive moves along a path deserve some care. At an interior
mark v on a path the moves in both directions are available in
one labelling exactly when v has degree two in K. The neighbours
along the path have opposite labels, by the odd cycle. Any other
neighbour would block one direction. When both moves are possible
one can continue along the path through every subsequent mark of
degree two, keeping the other labels fixed at each step.

## 2. Setting up the class

Call a set D an exact transversal if every basis contains exactly
one of its rays. We do not require independence on the other
edges. If D is exact, put K = G−D. Each basis gives an edge of K,
called a required pair. A bipartition of K would solve the KS
problem by selecting one part. Suppose some vertex deletion of
K is bipartite, so the odd cycles have at least one common vertex.

For each such vertex v, there are two neighbours paired with v
in bases which lie in the same component of K−v and on opposite
sides. Otherwise choose the sides of each component to include
every required neighbour of v. This selects exactly one end of
each required pair, impossible. In particular every mark is
shared. Each edge common to all odd cycles must be a required
pair. Indeed a simple path between those opposite neighbours
gives an odd cycle through v using only its two indicated edges
there. This argument also works at higher multiplicities.

Now return to flat systems admitting two holes. A label fails
at a basis if absent there. Every label fails, and there are at
most four failures, counted with multiplicity. For the following
dichotomy consider all two-hole labellings.

1. If D = C ∪ {x} is exact for any choice of one hole x and one
   label class C, take this choice. In particular this covers a
   private hole x. The total number of failures is then exactly
   three, so a label absent on its unique basis works.
2. Otherwise choose a label C failing just once, and let x be a
   hole on the missed basis. Both holes are shared. Now C ∪ {x}
   meets one basis twice and every other basis once. The graph
   K has T−1 required pairs and one singleton s at the doubly
   met basis. A bipartition of K would solve the KS problem by
   taking the part containing s.

In case 2 every partner v is shared, since a private hole would
give case 1. Also v cannot be s. Otherwise x and v are the two
holes at the doubly met basis. This basis contains C. The other
basis at x misses C. At the other basis at v some label different
from C fails. That label therefore fails on both bases at v.
All labels fail and there are just four failures, so it fails
nowhere else. This gives case 1 with hole v.

Consequently v has two required neighbours in K. They must be
in the same component of K−v and on opposite sides. Otherwise
choose the two remaining labels so that both neighbours have
the same label. The opposite label fails at both bases at v,
again giving case 1. As before all moves are on required pairs.

For comparison, [049zzp](../fields/049zzp-two-omitted-rays.md)
holds one private hole fixed and gives conditions on possible
next mates. Here C is fixed too, yielding the complete graph of
moves for this choice. In the graph joining bases where they
share a ray, the partners are edges. In the flat case their
path components from §1 trace trails of these edges. A trail
can close or two trails meet at a basis if its pair lacks a move.

## 3. Counting the gaps

Suppose K is triangle-free, has no four-cycle, and deleting any
one mark makes it bipartite. Then

    |K| ≥ ℓ + 4g.                                                  (1)

Here |K| counts vertices. Triangle-freeness holds in both cases
of §2, because D meets every geometric basis.

Split the first mark z into two terminals. Use a bipartition of
K−z and attach each terminal to the neighbours of z in one part.
This new graph is bipartite with the terminals in opposite parts.
Its simple terminal paths correspond exactly to the odd cycles
of K. The internal vertices on every terminal path are the other
marks. They occur in the same order on every such path. Indeed
deleting one separates the terminals. Every earlier mark lies
on the first terminal's side and every later one on the other.

Use this order, with the two copies of z at its ends. The sets of
vertices occurring strictly between successive marks on terminal
paths are pairwise disjoint, by the same separation. For a gap
counted in g there are two internally disjoint paths between its
ends, using these intermediate vertices.

* If the ends are adjacent, their edge is avoidable, so take
  that edge and an alternative path.
* If they are nonadjacent, no one intermediate vertex separates
  them. Otherwise it too would be a mark. Use the two-path form
  of Menger's theorem on the union of the segments between these
  two ends. To see the implication, split each intermediate
  vertex into input and output linked with capacity one, with
  all ordinary links in both directions of capacity two. Send
  one unit along any path. If no second unit can be sent even
  with reversals, the reachable vertices in the residual graph
  give a cut of capacity one. Its sole crossing link would be
  the forbidden separator.

The union of the two paths is an even cycle of length at least
six, costing at least four intermediate vertices. The split
cannot create a four-cycle. A cycle using both terminals would
require two terminal paths of lengths at least five. This proves
(1), including the case of one mark.

Writing b = 0 or 1 for the number of bases met twice by D, the
number of basis incidences at vertices of K is 2T−b. Every
vertex has at least one and the marks have at least two, giving

    2T−b ≥ |K|+ℓ ≥ 2ℓ+4g.                                        (2)

In case 2 of §2 the bound thus improves to ℓ+2g ≤ T−1.

## 4. Controls

Use the input rows of [107f](107f-moving-through-sixty-five.md).
Count all proper two-hole labellings up to label permutations.
In case 1 keep every distinct pair (x,C) with D exact. Otherwise
use every such pair from the construction of case 2. Count the
resulting graphs of partners without identifying different pairs
giving the same graph.

| Order | Case | Input rows with labellings | Labellings | Largest ℓ | Cycle | g = 1 | g = 2 | g = 3 |
|---:|:---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 1 | 235 | 148,354 | 15 | 602 | 45,445 | 1,209 | 3 |
| 30 | 1 | 2,125 | 954,126 | 19 | 1,899 | 210,712 | 3,537 | 12 |
| 30 | 2 | 56 | 4,329 | 8 | 9 | 2,388 | 0 | 0 |
| Conway–Kochen 31 | 1 | 1 | 1,308 | 6 | 0 | 32 | 8 | 0 |

No larger g occurs here. These are sample counts. The rows at 29
and 30 are abstract flat KS graphs with no embedding claim. The
Conway–Kochen control uses the general exact-transversal argument
and allows an additional hole in its one-hole labellings.

The number of labellings exhibiting some exact D, within the
case 1 rows, is respectively 92,909 at 29, 517,287 at 30 and
200 on Conway–Kochen. Thus it matters that the choice can range
over all labellings. It is also important to keep the separate
case 2, even to account for the abstract controls.

To replay with Python 3 and a C++20 compiler use

    python3 -B routes.py

The [driver](routes.py) and [search](routes.cpp) reuse the
graph parser and proper-labelling search of 107. Each mark and
each common edge is tested directly by bipartiteness after
deletion. The second column in the output is true for case 1.
The next four columns count all input rows in that group,
rows with labellings, all labellings, and labellings with some
exact D. The remaining columns give the maximum and the counts
in the last five columns above, continuing through g = 8.
