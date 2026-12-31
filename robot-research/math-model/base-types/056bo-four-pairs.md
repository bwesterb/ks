# No four pairs can use the same horizontal ray

Take a prescribed ray X in real dimension three and a list
of nine orthogonal triples. Impose exactly one selection on each
listed triple and at most one on every perpendicular pair.
No bound on the number of rays is required. Additional
unlisted geometric triples are allowed.

**Theorem, computer-assisted.** If X cannot be selected,
every ray perpendicular to X occurs in **at most three**
of the nine triples.

Consequently, if ten listed bases force a ray u to one,
then **u occurs at most four times**, with no bound on
the size of the system. Indeed omit one basis through u
and prescribe one of its mates X. This is impossible on
the nine remaining bases. Each other occurrence of u uses
the same horizontal label relative to X.

## 1. A contact bound

By [027c](../zero-arcs/027c-nine-required.md) all nine triples
are distinct and none contains X. Call rays perpendicular
to X horizontal and remaining slots active. There are k pair
contexts, triples containing one horizontal, and 9−k full
contexts. By [056am](056am-two-full-triples.md) we have k ≤ 6.
Count N distinct active rays in the nine contexts and m
contacts as in [056ae](056ae-blockers-on-both-sides.md).
A contact is a perpendicular pair of active rays with occurrences
in disjoint listed triples. At a slot its blockers are active
perpendicular neighbours occurring in triples disjoint from
that of the slot.

Suppose p ≥ 4 pairs have the same horizontal Y. Let G be
their 2p endpoints. These endpoints are distinct and each
has its mate as its only perpendicular neighbour in G.
Every active vertex outside G is perpendicular to at most
one endpoint of G by uniqueness of its common perpendicular
with Y. Thus

    Σ over G of blocker counts ≤ N−2p,
    m ≤ N−2p + binomial(9−p,2).                                    (1)

Indeed a contact witnessed by a triple through Y and a
disjoint triple must join G to the outside. All remaining
contacts use pairs of triples outside this group.

Every endpoint has a blocker by 056ae. Call a pair low if
either endpoint has just one. At most two are low, so

    6p−4 ≤ N ≤ 27−k.

Hence p = 4. We need another horizontal Z. Otherwise give
Y zero on all nine bases by
[057c](../type-costs/057c-one-and-two-terminal-table.md)
and select X. Thus k is five or six.

## 2. Saturation

For k = 6 we have N ≤ 21, so at least two pairs in the group
are low. This requires m ≥ 23 by 056ae, and (1) gives
m ≤ N+2 ≤ 23. Thus N = 21 and there are no repeated active
slots. We can apply the sharper estimate of
[056al §4](056al-splitting-repeated-slots.md). With three full
triples, six binary pairs and two gap repairs, its inequality
(1) reads

    3L + 5B − 7P ≤ m C + E/2.

Indeed one uses one repair at each deficient pair, leaving
five pair costs in total, and the same intersection price
for the two repairs. Slot choices are independent since
active slots are distinct. With the verified constants of
056al the left side minus the right at m = 26, doubled,
equals 16,147,342. Thus even 26 is too small.

For k = 5, (1) gives m ≤ 24. This precludes two low pairs
by 056ae, which would require at least 25. Thus N ≥ 6p−2 = 22,
and equality holds. Again all active slots are distinct.
Call the four pairs through Y the **inner pairs**. Call the
remaining pair through Z and the four full triples outer
contexts. There are fourteen outer slots.

* Every outer slot has precisely one neighbour in G.
* The two endpoints of one inner pair have one blocker each.
  Each of the other six endpoints has two blockers.
* Orient the blockers towards X. For the six endpoints with
  two blockers these must be on opposite sides of Y⊥. For
  the two endpoints with one blocker each their blockers must
  be on the same side of Y⊥.

The first two claims are equality in the degree count.
For the third use the two-repair threshold m ≥ 25 from
056ae, also applicable to one pair missing opposite sides.
An outer ray cannot itself lie in Y⊥. Being perpendicular
to an endpoint there would make it the mate in that pair.

## 3. Project onto Y⊥

Orient each outer ray towards Y and project into Y⊥.
The ray's direction is along a member of its inner pair,
namely the mate of its neighbour there. At each of the
six endpoints with two blockers, these project to **opposite**
directions. Indeed in their orientation towards X they
project along the same directed half-line, since X lies
in Y⊥. Switching the orientation towards Y reverses just one.
The two outer rays at the remaining inner pair project along
mutually perpendicular directions.

Use units of 90° for angles. Choose zero angle so that the
last two directions are 0 and 1. The four angular residues
modulo 1 from the four inner pairs are distinct. Write them
as 0 = α₀ < α₁ < α₂ < α₃ < 1. The fourteen outer rays have
the following projected directions, each used exactly once.

    αᵢ+j,       0 ≤ i,j ≤ 3,       j ≤ 1 if i = 0.

Write ij for a slot. Perpendicular outer rays must have smaller
angular separation strictly greater than 1. Two slots in one
outer context cannot have the same residue. Otherwise they
would project in opposite directions and their common
perpendicular would be a member of the corresponding inner
pair. This would require its occurrence again as a third slot
of an outer triple or its equality with Z.

Thus each full outer context takes three distinct residues
in increasing order and uses consecutive j values modulo four.
Indeed in cyclic order all three forward gaps exceed one,
so all are less than two. The three occupied quadrants are
consecutive, with strictly increasing residues along them.
A pair of slots of increasing residues has allowable j
difference one or two modulo four. This leaves only four
partitions of the fourteen slots.

## 4. A small transversal check

The four rows show the four triples and the last pair, in
the notation of §3. The final column counts tests in this
step.

| Four full contexts | Last pair | Tests |
|---|---|---:|
| 001122 011233 102132 132031 | 2330 | 1139 |
| 001122 102132 122330 132031 | 0133 | 1129 |
| 001132 012233 122330 132031 | 1021 | 1136 |
| 012233 102132 122330 132031 | 0011 | 1195 |

Run `python3 -B four_pairs.py` in this directory with assertions
and a C++17 compiler. The [checker](four_pairs.py) tries the
sixteen candidate full triples of §3, keeping those using only
available slots, and verifies the four partitions.

Give the inner endpoints labels 2i and 2i+1, in the order
making slot ij perpendicular to 2i+(j mod 2). Use the four
inner bases through Y, the outer contexts with Z completing
the last pair, the fourteen assigned contacts and X
perpendicular to Y,Z.

Try one slot in each outer context. The inner pairs can be
filled independently if in each group i all chosen slots
have the same parity of j. Indeed one member of each inner
pair then has no chosen neighbour, and members of different
inner pairs cannot be perpendicular. Thus each trial passing
the parity test must have two chosen outer slots perpendicular.
It gives a row of possible extra pairs.

Allow a pair only when its angular separation exceeds 90°.
For equal residues only opposite slots qualify. Branch on
any entry of a shortest remaining row, dropping each row
containing the added pair. Never close a four-cycle. Triangles
are allowed. An empty row rules out a branch. If all rows
are hit, keep the resulting graph on 25 vertices, discarding
duplicate labelled edge lists. Every such graph is excluded
by [squared_intervals.hpp](../squared_intervals.hpp) at
depth one.
