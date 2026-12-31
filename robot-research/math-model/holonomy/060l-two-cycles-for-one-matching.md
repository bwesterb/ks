# Two cycles for one common system of matchings

Here is a version of the two-ring result with **all the matchings
fixed before either ring is found**. No criticality or size bound is
needed. The counting on the graph does not use real coordinates.

Orient the perpendicular pairs of a KS family, requiring every
geometric basis to be a directed triangle. Such orientations are
easy to make since an edge belongs to at most one triangle. On a
walk count steps traversed forward minus steps traversed backward,
modulo three. Call the result the gain. A cycle is unbalanced when
its gain is nonzero.

**Theorem.** For every such orientation the following hold.

1. There are **two edge-disjoint unbalanced simple cycles** in the
   ray graph.
2. There are **two distinct simple rings of frames**, with distinct
   pivots within each ring, cycling the axes under the same coherent
   matchings. No extra frame occurs in both. The matchings use
   the oriented slot orders as in §1. The rings may share basis
   frames, pivots and arcs.
3. Suppose all cycles made only of basis edges are balanced. If
   there is a nonzero cycle with just one extra pair, there are
   **three** rings as in part 2 with pairwise disjoint sets of
   extra frames.

Here an extra pair belongs to no basis. We may impose every
geometric constraint when the original family had only a list of
requirements. The theorem uses the extra pairs of this full graph.

In the real setting choose any generic pole. Cut **every** direction's
loop at the frame obtained by projecting the pole perpendicular to
the direction. The unique arcs avoiding all cuts give matchings of
the required kind. Consequently two rings in part 2 turn through
more than 180° each **with no exceptions to this cut rule**.
This does not say they have all turns shortest. Compare the
[shortest single ring](060-frame-rings.md) and the [two rings
with disjoint pivots](060f-two-disjoint-rings.md), which use
different conventions.

## 1. The arithmetic of transport

Give each basis its cyclic order. For an extra frame give its
local third slot the remaining position, so its original pair is
oriented as prescribed. Match two frames through v by the unique
order-preserving bijection taking v to itself. These matchings
compose consistently at the same pivot. Label the slots in each
frame cyclically by the residues 0,1,2. A change of frame is now
a translation. In the frame of a step x,y the slot of y minus
that of x is +1 for a forward step and −1 for a backward step.

Following a slot once around the ring changes its offset from
the current pivot by the negative of the gain. Thus exactly the
unbalanced rings cycle all three axes. Their length in real frame
space is strictly greater than 180° by [060b](060b-half-turn.md),
since each transport has a representative turn of length less
than 90° and the successive frames differ.

For the pole rule orient the unit representatives x,y towards p
and take x → y when det(p,x,y) > 0. At an orthonormal triple the
three cyclic determinants have the same sign, so it is directed.
On the loop of v the sign of the outgoing slot changes order only
when a companion becomes perpendicular to p. This is precisely
the cut frame, with one companion along the projection of p and
the other perpendicular to p. More explicitly, on the open loop
after cutting, the two moving axes can be followed continuously
as vectors facing p. Their cyclic order with v is fixed by
continuity of their nonzero determinant. This proves the claimed
matching rule.

A simple cycle of rays is called reduced here if no two
successive edges belong to the same basis. An unbalanced simple
cycle can always be reduced. Replace two consecutive edges of a
basis triangle by its third edge. The gain is unchanged since the
triangle has gain zero. An unbalanced cycle cannot end as a
triangle or a backtrack. A reduced simple cycle gives a simple
frame ring since two distinct edges of the same triangle on a
simple cycle would be consecutive. Conversely a simple cycle in
the bipartite graph of rays and frames reads as such a ring.

## 2. A three-choice lemma

We need the following more general combinatorial fact. Its graph
may have parallel edges and loops. Give every edge uv a gain g
in the field of three elements, negated for reverse travel. A
loop of nonzero gain and two parallel edges with different gains
are allowed as unbalanced cycles.

A variable at each vertex takes one of three values. Each edge uv
can forbid **one ordered pair of endpoint values**, with the
condition that the forbidden pair violates

    value(v) − value(u) = g.                                     (1)

The edge need not require the equation. It only rules out that
one pair. A loop can rule out one value if its gain is nonzero.

**Lemma.** If the graph has no two edge-disjoint unbalanced cycles
then these choices can be made, even after imposing **one more**
arbitrary single forbidden pair or one forbidden value.

The idea is to contract balanced parts with two spanning trees.
Then every set of s vertices contains at most 2s−1 edges. We
can pay for every remaining forbidden pair at just one endpoint.

### Linear packing fact

We use the two-list case of the [matroid partition theorem](https://csclub.uwaterloo.ca/~krmatthe/CO/446/1.pdf#page=44).
A finite labelled list of vectors can be split into two independent
lists provided that each sublist F satisfies

    |F| ≤ 2 rank(F).                                              (2)

Here is a proof. Take disjoint independent lists I and J covering
as many entries as possible. Start from any uncovered entry. For
each of the two lists and each entry x outside that list, stop
successfully if x is outside its span. Otherwise draw arrows
from x to each entry of the list occurring with nonzero coefficient
in its expression. Use a shortest directed path from the start to
any success. Insert the last entry in its successful list. Work
backwards, exchanging each successor for its predecessor in the
list that gave the arrow. Each exchange preserves independence.
Indeed the original expression for the predecessor still uses
only available entries of that list, since an arrow to a later
removed entry would have shortened the path. Its coefficient on
the successor is nonzero. The two final lists cover one more
entry, a contradiction.

Without a success, the reachable entries R are spanned by the
reachable part of each list. Thus each list contributes rank(R)
members of R and the start contributes one more, contradicting
(2). This proves the fact.

### Contraction and the count

Discard edges imposing no condition. A connected subgraph is
balanced if all its cycles have zero gain. It then admits values
satisfying all its equations, obtained by adding gains along paths
from a root. One common additive constant is free.

Whenever a balanced subgraph on at least two vertices has two
edge-disjoint spanning trees, contract it to one variable for
that constant. All edges used in the subgraph now have their
equations satisfied. Translate the other gains and forbidden
values by the chosen offsets. Edges becoming loops either impose
no condition or forbid one value as above. The additional single
prohibition, if present, translates in the same way, without
a gain condition.

Two edge-disjoint unbalanced cycles after contraction would lift
to two before contraction. Route the first through one tree and
the second through the other. The gain lost by the change of
offsets is recovered by the tree paths. This works also for a
loop at the contracted vertex. Thus we can repeat, strictly
decreasing the number of vertices.

Consider the remaining graph of ordinary prohibitions, before
the one additional prohibition. Every balanced subgraph on
s ≥ 2 vertices now has at most 2s−3 edges. Otherwise choose a
counterexample with fewest vertices and take exactly 2s−2
of its edges. Each smaller connected piece on t vertices has
at most 2(t−1) edges, including t = 1 since there are no balanced
loops. Ordinary incidence columns eᵥ−eᵤ have rank t−1 on a
connected piece. Thus (2) holds on this edge set. It splits
into two forests, necessarily both spanning trees, a contradiction.

We claim that **every** nonempty vertex set of size s has at
most 2s−1 ordinary edges. Suppose otherwise and take the smallest
such s, choosing exactly 2s edges on the set. Use the columns

    (eᵥ−eᵤ, g)                                                  (3)

with just one extra row for all gains. These are the standard
[lift matroid](https://people.math.binghamton.edu/zaslav/Tpapers/tpos.order-online.pdf#page=5)
columns. The rank on an edge set F is the sum of t−1 over
its connected components of sizes t, plus **one** if there is
any unbalanced cycle. Indeed the last row is a linear combination
of the other rows precisely when the gains can be expressed
as potential differences.

Check (2) for every subset of the chosen edges. Each balanced
component uses at most 2(t−1) edges. At most one component is
unbalanced since two would give the forbidden packing. This
component uses at most 2t edges by the choice of s and the
total of 2s. Hence (2) holds, including when s = 1. Each of the
two independent lists has exactly s edges because the total
rank is at most s. Each contains an unbalanced cycle because
balanced rank is at most s−1. This is the required contradiction.

The extra prohibition raises the bound to 2s. Assign each
prohibition to one endpoint so that no vertex receives more
than two. Indeed match the prohibitions to two copies of each
endpoint. Any group of them having s endpoints has size at most
2s, so Hall's condition holds. At each vertex choose a value
avoiding the at most two values charged to it. Undoing the
contractions proves the lemma.

## 3. Application to the ray graph

Let G₀ be the spanning graph using only the edges in bases.
First suppose G₀ is balanced. In each component choose potentials
h(x) realizing the oriented gains. In a basis its three potentials
are all different. Give component i a free offset uᵢ. Select x
in it just when h(x)+uᵢ = 0. This hits every basis exactly once.

Contract each component to a vertex. An extra edge x → y
between components i,j now has gain

    1+h(x)−h(y).

It forbids just (uᵢ,uⱼ) = (−h(x),−h(y)). This violates the gain
equation. If i = j an impossible forbidden pair imposes nothing
and can be dropped. A genuine forbidden value on such a loop
has nonzero gain. Since any solution would colour the system,
the lemma gives two edge-disjoint unbalanced cycles in the
contracted graph.

Lift both through simple paths in G₀, separately in each
component encountered. This gives simple unbalanced cycles
using disjoint extra pairs. Reduce as in §1. Reduction does
not change which extra pairs occur. Each ring has at least
one extra pair. This proves part 2 in this case.

If there is a nonzero cycle with one extra pair, this pair
becomes a nonzero loop. Set it aside. Its prohibition, if
present, can be treated as the one extra prohibition of
the lemma. The remaining graph must therefore still have two
edge-disjoint unbalanced cycles. The loop gives a third. This
proves part 3, including the case when it imposes no prohibition.

Now suppose G₀ itself has an unbalanced cycle. Reduce one to
a ring as above. It uses no extra frames. We can find a second
unbalanced ring avoiding **any specified incidence** of the
first, as follows.

Use the bipartite graph of rays and frames. At each frame
give its slots residues ℓ in cyclic order. Give a step from
a frame to an incident ray the residue of that ray there.
A two-step walk from x through a frame to y has gain
ℓ(y)−ℓ(x), as required. If deleting one incidence left
only balanced cycles we could label the resulting graph by
potentials. In particular at every frame the three slots have
three different values, given by its potential plus ℓ. At
every retained incidence the frame and ray agree on the
slot value. At the one removed incidence there are two values
to consider. Choose one residue different from both, and
select all original rays having that residue. This agrees at
**every** incidence with selecting the unique slot of that
residue. It is a KS colouring. The contradiction gives the
second ring, proving part 2 also in this case.

Finally, take the two reduced ray cycles of part 2. They
can share edges only in bases. Replace each shared edge of
the second by the two other edges of its basis. Since the
first cycle was reduced it uses neither edge of this detour.
The result is a closed walk of unchanged nonzero gain using
no edge of the first cycle. Split it at repetitions to find
an unbalanced simple cycle. This proves part 1.

## 4. What is and is not disjoint

The last detour can use a frame twice in succession. If
we demand two reduced rings we keep part 2 as stated,
with disjointness on extra frames. The proof gives no
disjointness of their continuous paths. Thus the fixed
matching result and 060f give complementary information.

When the bipartite graph of rays and **bases alone** is a
forest, G₀ is balanced for every choice of directions on
the triangles. More generally one can test its balance by
propagating the potentials. If the subgraph is connected
and balanced, each extra pair is a loop after contraction.
In that case there must be **three different extra pairs**,
each blocking a different offset. Each closes up to an
unbalanced ring with no other extra frame. This gives
three rings even when the prescribed matching is the
one coming from a single pole.

No claim about two disjoint rings with all turns shortest
follows. In the pole rule the exceptional long turns are
determined together, by which intervals contain the cuts.
