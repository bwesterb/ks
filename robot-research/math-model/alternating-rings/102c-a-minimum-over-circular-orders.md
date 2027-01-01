# An exact minimum over circular orders

Use a finite graph G with a list of cliques of size at least
two that must each be hit by an independent selection. For real
KS systems take perpendicularity as adjacency and use any
required bases. Let τ be the fewest vertices whose deletion,
dropping all cliques containing them, makes the problem soluble.

**Min–max theorem, by hand.** In any circular order pack the
alternating rings of [102](102-exact-visits-and-a-single-ring.md).
A ring saves a positive integral number of turns. The tails of
all its old arrows are distinct and the heads are distinct.
Require both properties **across the whole packing**, allowing
a vertex to appear once in each role.

    τ = min over circular orders of the
            maximum total turns saved by a packing.               (1)

Both extrema are attained. For a fixed order this is an integral
circulation problem. In particular a system still uncolourable
after every single vertex deletion has, in **every** order,
either one ring saving at least two turns or two rings using
disjoint tails and disjoint heads. The two lists of tails and
heads need not be disjoint from one another.

With vertex costs the capacities change accordingly. We can
also price a missed basis or a violated extra pair separately.
For example, the **fewest bases missed by any independent
selection** equals the same minimum in (1) with just the
old arrows limited to one use each. This gives another way to
use the results on selection sizes and common arrows.

## 1. The weighted statement

Use positive integral costs

* w(v) to delete v,
* m(F) to miss a required clique F,
* e(uv) to violate an extra pair uv, an edge in no required clique.

Allow any of these costs to be infinite. On vertices left after
deletions, edges of original cliques remain compulsory whenever
both ends survive, including when a third vertex was deleted.
Charge a miss only for a clique all of whose vertices survive.
Minimize total cost over deletions and selections.

Fix a circular order and cut it open. Put c(u,v) equal to 1
if u is later than v, and 0 otherwise. In every required clique
the successive arrows in cyclic order are old. Use separate
copies for different cliques. The two-copy graph has arcs

| From | To | When | Length | Capacity |
|---|---|---|---:|---:|
| L(x) | R(v) | old x → v in F | −c(x,v) | m(F) |
| R(v) | L(y) | y adjacent to v | c(y,v) | e(yv) for extra pairs, ∞ otherwise |

In addition, limit the flow **through** each L(v) and each R(v)
to w(v), the two limits applied separately. A ring is a simple
directed cycle of negative length. The saving is minus its length,
as the angle contributions telescope in whole turns. Pack rings
with integral multiplicities within the capacities.

**Claim.** The minimum cost of deletions and errors is exactly
the minimum over circular orders of the maximum total saving.
The comparison with a fixed order is one-sided. Finding a
minimizing circular order is a separate problem.

## 2. A packing certifies the cost of a colouring problem

Split every vertex in the two-copy graph into an inlet and
an outlet, inserting a zero-length arc of the given vertex
capacity. Original arcs go from outlet to inlet. A packing
is an integral circulation. Conversely any integral circulation
can be decomposed into cycles, discarding cycles of nonnegative
length without reducing savings. Thus we may maximize minus
the total length over integral circulations.

For a potential d on this graph define the toll on an arc
u → v of length ℓ by

    [d(v) − d(u) − ℓ]₊.

Summing around cycles shows that the total saving is at most
the sum of capacity times toll. Here is the integer converse.
First cap all infinite capacities at a finite integer H. Take
an optimal integral circulation. In its residual graph keep
each unsaturated arc at its given length, and add the reverse
of every used arc with negated length. A negative cycle would
allow one more unit of improvement. Hence the shortest distances
from an added source with free paths to all vertices exist and
are integral. Use these as d. An unsaturated arc has zero toll,
and a used arc has d(v)−d(u) ≥ ℓ. Thus summing the used flows
times their tolls gives both the saving and the full capacity
times toll sum.

Suppose this optimum is below H. Delete any vertex with
positive toll on either of its two inserted arcs. Mark a
clique if any of its old arcs pays, and an extra pair if
either of its two arcs pays. These costs together are at most
the saving, because every positive toll is at least one.
On the remaining vertices the potential at an inlet is at
least the potential at its outlet. Let b(v) and a(v) be the
outlet potentials of L(v) and R(v).

For every remaining unmarked pair, including all compulsory
edges, and every remaining unmarked clique, respectively,

    b(y) − a(v) ≤ c(y,v)                  for neighbours y,v,
    a(v) − b(x) ≤ −c(x,v)                 for old x → v.

Select v when the integer b(v)−a(v) is positive. Two neighbours
on a compulsory or unmarked edge cannot both be selected, since
their two integers sum to at most c(y,v)+c(v,y) = 1. On a
remaining unmarked clique the second inequalities give a sum
of at least one, since its old arrows cross the cut once.
This pays for every error. Negative integers at unselected
vertices do no harm.

Taking H greater than the finite optimum of the colouring
problem proves that **every order** has a packing saving at
least that optimum. If no finite solution is possible, the
same proof works for arbitrary H.

## 3. An order from a selection

Take any finite-cost solution with deleted set W and selected
set S disjoint from W. Put W first, then the remaining unselected
vertices, then S. Order each group arbitrarily. Give both parts
of L(v) potential [v in S]. Give the outlet of R(v) potential
zero and its inlet potential −[v in W].

The inserted arcs pay just once at every deletion. A new
arc R(v) → L(y) pays only if y is selected and earlier than v,
so v too is selected. Precisely one orientation of each violated
extra pair pays one.

An old arc L(x) → R(v) can pay only at the return from the last
vertex of its clique to the first, with x unselected and v
undeleted. Thus the whole clique is undeleted and missed, and
its payment is exactly one toll at its return. No other old
arc pays. The total weighted toll is exactly the cost of the
solution. The bound by tolls proves the reverse inequality.

For (1) take w = 1 and infinite costs elsewhere. For counting
missed cliques take m = 1 and infinite costs elsewhere. In that
case the maximum saving for a fixed order is also T minus the
minimum winding of a directed cover with the **exact** visits
of 102. Indeed replace the old arrows used by the circulation
with its new arrows. The converse follows by using every old arrow
once as an L-to-R arc, and using the cover for the R-to-L arcs.

## 4. What a saving of one means

For a fixed order use unit vertex capacities only. In an
uncolourable system the maximum saving is one if and only if

* every ring saves exactly one turn, and
* there is one copy L(v) or R(v) on **every** ring.

Indeed the residual potential of §2 must put the unique unit
of toll on one inserted arc. Conversely a common copy with
unit capacity permits just one ring. With unit capacities
only on old arrows the same test instead requires a common
old arrow. Thus pairwise intersection of the rings in the
limited resources suffices for a common intersection when no
single ring saves two turns.

A vertex v is individually deletable to a colourable system
if and only if there is an order in which every ring uses
R(v). Necessity follows by §3 with W = {v}. For sufficiency
discard both copies of v and every old arrow of cliques through
v. There is no negative cycle left, so the potential argument
of §2 colours the remainder. The analogous statement for a
single missed clique uses one common old arrow, and for an
extra pair one common new arrow.

These equivalences use **all circular orders**. Restricting
to projections from real poles still gives valid lower bounds
on the packing in each order and sufficient tests for deletion
colourings, as in [102a](102a-common-arrows-and-deletion-colourings.md).

## 5. Cross-check

[packing.py](packing.py) computes the circulation and a potential
for one order. Run `python3 -B packing.py` with assertions enabled.
On 36 fixed small systems it compares the least packing value
over circular orders with the cheapest of all three-state
assignments (deleted, selected, zero). The tests include
overlapping cliques of different sizes and weighted extra edges.
The optima agree, with 21 positive. This check is separate
from the proof.
