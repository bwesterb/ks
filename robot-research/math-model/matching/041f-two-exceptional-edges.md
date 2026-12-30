# Two exceptional shared edges with private neighbours

**Theorem, computer-assisted.** Consider distinct real rays in
dimension three and a specified list of orthogonal triples. Each
covered ray occurs once or twice. Require one selected ray per
listed base and forbid selecting perpendicular rays. Among the
covered rays, suppose all those occurring twice have only their
four mates as perpendicular neighbours, with the following
exceptions.

* Two distinct shared rays h,g each have one additional
  perpendicular neighbour.
* Their respective additional neighbours p,q are private, meaning
  that they occur once. They may be the same ray.

Then any such list on at most 30 covered rays is colourable.

This deals with the split case of M = 2 and B = 0 in
[045c](../threshold/045c-counting-shared-rays-once.md). A pair
between two shared rays and the case with both extra neighbours
at one shared ray are separate questions. Uncovered rays can be
assigned zero.

The proof uses the matching reduction of
[041e](041e-two-extra-ends.md). Two missing edges can first break
Hall's condition at a set with exactly one surplus neighbour.
We will match almost all of that set to reduce the remaining
number of bases. A second ingredient is a squared-projection
argument on a Tutte obstruction when there is just one way to
cover the boundary of an odd component.

## 1. Short lists of boundary rays

In the graph of bases an edge is a shared ray. A boundary ray
of a component occurs in exactly one of its bases. At an
internal degree-two vertex this is the unique third slot. A
singleton is one base with three boundary rays. Separate
components below use disjoint sets of rays.

**Lemma 1.** Suppose a component is a five-cycle of bases. There
are also five singleton bases. One can make pairwise nonorthogonal
choices, one from the boundary of the cycle and one from each
singleton, under either of the following restrictions.

* Forbid one arbitrary slot in each of two different singletons.
* Forbid one arbitrary slot in one singleton, and restrict the
  cycle choices to the two endpoints of any edge and the vertex
  opposite it.

In particular the second result holds if any four cycle choices
are available.

The table gives the lemma in the first two rows and several
other small cases in the same format. The digits give the
available slot counts in the singletons. The list supplies
one further choice. Each row guarantees pairwise nonorthogonal
representatives. One can omit any singleton, or have additional
choices, by padding with disjoint bases or discarding options.

* Fᵣ means any r distinct rays outside the singleton bases.
* Aᵣ means r such rays with two whose common perpendicular
  is outside the singleton bases. This holds for adjacent
  boundary positions.
* P5 and P3 are the two five-cycle lists of the lemma.
* T3 uses the graph with three paths of lengths 2,3,3 joining
  two vertices. Take the three boundary positions adjacent
  to one end.

| Slots | List | Inputs | Square-free | Nonempty support family | Interval tests |
|---|---|---:|---:|---:|---:|
| 22333 | P5 | 884372 | 123080 | 110223 | 9498 |
| 23333 | P3 | 1285167 | 189218 | 101998 | 4752 |
| 2233 | A5 | 1280 | 572 | 450 | 0 |
| 2333 | F4 | 1449 | 654 | 176 | 0 |
| 2333 | A3 | 1449 | 654 | 176 | 0 |
| 2333 | T3 | 1449 | 654 | 176 | 12 |
| 223 | F3 | 18 | 15 | 10 | 0 |
| 233 | F2 | 18 | 15 | 1 | 0 |

**Check.** Two distinct rays have a unique common perpendicular.
Thus no four-cycle is possible, and two disjoint bases have at
most one perpendicular pair across them. The program
[boundary_lists.cpp](boundary_lists.cpp) enumerates the pairs
across available singleton slots. For each pair of bases choose
presence or absence. Name the available slots within each base
in order of their first use. Edges involving discarded slots
can be ignored.

List all independent selections on the singletons. In a failure
each further choice must hit every selection by perpendicularity.
Take a minimal subset of its hits still doing this, called its
support. To enumerate these, branch at the first unhit selection
on which member of it belongs to the support, excluding earlier
members in later siblings. At most one slot per base can occur
in a support. Two hits cannot already have a common neighbour
in the singleton graph, since the further choice would be a
second one.

Try a support for every further choice, permitting repetitions.
Any two have at most one hit in common. Adjacent positions, or
the designated pair in Aᵣ, have none in common. For P5 rotate
so the first mask is smallest and reverse if necessary so the
second is no larger than the last. For the F and A lists these
rules already exclude all assignments of supports. For the other
rows build the required triples of the indicated graph, add the
hits, and reject squares. Apply the
[squared-cosine interval test](../squared_intervals.hpp)
of [028](../active-rays/028-fifteen-active-rays.md) at depth
one to the remaining graphs. All are excluded. This test needs
only retained perpendicularities and allows coincidences at
nonedges.

## 2. Component sizes and safe choices

Use the graph K of bases for **all** shared rays, including h,g.
As in [041](041-shared-rays.md), K is simple, subcubic and has
girth at least five. Write D for the vertices exposable by a
maximum matching, A for their outside neighbours and C for the
remainder. By [041b §1](041b-one-exceptional-ray.md), C admits a
perfect matching. Components of D are odd and factor-critical,
so deleting any vertex leaves a perfect matching. For nonempty
W in A, let N(W) be the components of D adjacent to W. Then

    |N(W)| ≥ |W|+1.                                             (1)

Let s count singleton components. In a nonsingleton F write d
for its order and b for the number of boundary rays. It is
bridgeless of minimum degree two as in 041e. The b vertices
of degree two give all its boundary rays. Thus b is odd and
the number of rays in the component is (3d+b)/2.

| d | Minimum b | Minimum rays | Upper bound on s |
|---:|---:|---:|---:|
| 5 | 5 | 10 | 6 |
| 7 | 5 | 13 | 5 |
| 9 | 5 | 16 | 4 |
| 11 | 3 | 18 | 4 |
| 13 | 3 | 21 | 3 |
| ≥15 | 1 | 23 | 2 |

Here are details on the slight strengthening of §3 of 041.
An odd subgraph with all its vertices originally of degree three
and an edge cut of size three has either one vertex or at least
eleven. Indeed on d vertices it requires (3d−3)/2 internal edges.
At d = 3,5,7 this contradicts girth or the bound
Σ deg² ≤ d(d−1) from counting paths of length one and two.
At d = 9 it would have twelve edges, impossible by
[045c §5](../threshold/045c-counting-shared-rays-once.md)
using the eight-vertex obstruction of
[045b §5](../threshold/045b-odd-cycles.md). This same argument at
d = 9 excludes b = 3. If b = 1 then the sole boundary ray is
forced to one just by parity on F. Each selected internal ray
covers two vertices. By
[037b](../prescribed/037b-forced-one.md) this takes at least
23 rays. The bound applies since every colouring for all
geometric triples also colours the listed ones.

A boundary position is **safe** for an internal edge h when
deleting that vertex leaves a perfect matching avoiding h.
Every degree-two endpoint of h is safe.

**At least two choices.** If b ≥ 3 there are at least two safe
positions for h. To prove this, omit any one degree-two vertex
v from consideration. Attach a new vertex z to all other
degree-two vertices and delete h. We claim the resulting graph
has a perfect matching. Use the criterion proved in 041 §1.

Suppose deleting a set S of size t leaves at least t+2 odd
components. If z belongs to S, deletion of the other t−1
vertices in F leaves at most t−2 odd components when t ≥ 2
by factor-criticality. Removing h can add at most two, and
for t = 1 use that h is no bridge.

Otherwise at least t+1 odd components avoid z. All vertices in
these components originally had degree three except possibly v.
Their edge cuts in F have size at least three, except the one
containing v has size at least two. This uses parity and the
absence of bridges. Thus the sum of the cut sizes is at least
3t+2. The only possible contributions are the at most 3t
incidences at S and the two ends of h. Equality would use all
degrees at S, so no degree-two vertex is in S. It would also
use h between two of the counted components. The union of the
counted components and S would have no edge to the remaining
vertices of F. These include the neighbours of z, contradicting
connectivity. This proves the claim. When b = 1 the unique
position is safe by [041e §2](041e-two-extra-ends.md).

**Small components.** On a five-cycle the three safe choices
are P3. At order seven the component is a seven-cycle or the
graph of T3. Indeed if b = 5, suppressing the degree-two vertices
gives three paths between the degree-three vertices, since a
loop would leave a bridge. The lengths sum to eight and each
pair sums to at least five, forcing 2,3,3. Write the paths as
UaV, UbcV and UdeV. The following lists follow by matching
after deleting the indicated vertex. The edge types are taken
up to symmetry.

| Omitted edge | Safe positions |
|---|---|
| Ua | a,c,e |
| bc | a,b,c |
| Ub | a,b,d,e |

Thus four singleton bases with one forbidden slot can be
covered together with a safe choice, using T3, A3 or F4.
A seven-cycle also gives four safe positions by deleting
alternate vertices of the path left after removing the edge.

We need a few cases of avoiding two internal edges at once.
On an odd cycle deleting the edges leaves an odd path and an
even path, allowing one exposed position. For the rows below
[safe_exposures.py](safe_exposures.py) checks when two omitted
edges leave no possible exposed degree-two vertex.

| d | b | Graphs | Factor-critical | Edge pairs | Exceptions |
|---:|---:|---:|---:|---:|---:|
| 7 | 5 | 6 | 6 | 168 | 6 |
| 9 | 5 | 90 | 60 | 3300 | 24 |
| 9 | 7 | 108 | 84 | 3780 | 96 |
| 9 | 9 | 1 | 1 | 36 | 0 |
| 11 | 3 | 33 | 33 | 3465 | 0 |

At order seven the exceptions use bc and de. At order nine
**at least one of the two edges has four or more safe positions**
in every exception. The check builds all graphs with the
degree-two vertices labelled first, filling the neighbourhoods
in index order. It forbids edges creating a triangle or square.
When choosing a new neighbour, still eligible vertices with
equal degrees required and identical neighbours so far are
interchangeable by swapping their labels. The counts may
include isomorphic graphs. Perfect matchings are tested by
trying every mate of the smallest remaining vertex.

**The unique boundary.** Suppose b = 1 and both exceptional
edges are internal to F with p = q the sole boundary ray.
They can be avoided simultaneously. Let v be the vertex of p.
If F without v,h,g has no perfect matching, deleting a further
set S of t vertices leaves at least t+2 odd components. All
vertices of these components have degree three in F. Each
cut has size at least three. Their total size is at most

    3t + 2 + 4,

from S, v and the two deleted edges. Thus every cut has size
three. By the order bound above every nonsingleton among these
odd components has at least eleven vertices. Since d ≤ 19 there
is at most one such component.

There are therefore at least t+1 singleton vertices. Sum the
squared overlaps with p over the triples at these vertices.
Each contributes one, but all this weight must go along edges
to S. The other possible incident edges are h,g and the edges
at v, all perpendicular to p. The triples at S can receive at
most t. This contradiction proves the assertion.

## 3. Extending choices and handling a tight set

Everywhere below, a choice means one boundary ray per component
of D, with all chosen rays pairwise nonorthogonal. Such choices
exist before imposing further restrictions by §§3–5 of 041.
Those arguments use only the component shapes, ray counts and
actual perpendicularities.

Use the extension of 041e §1. The chosen edges into A give a
partial matching. Extend it to cover A, retaining the matched
components though possibly changing their chosen edges. In a
matched component take the new edge and in an unmatched one keep
its original private choice. Complete by internal matchings
after one deletion and by a perfect matching of C. New selections
are shared, and the only possible conflicts left are h with p
and g with q. In particular **avoiding both p and q among the
initial choices suffices**.

An edge between A and D will be called a crossing edge. Edges
internal to A or between A and C are unused. The following
variants follow from (1) and the alternating path proof in 041.

* One component of D can keep its specified choice and internal
  matching. Remove it and, for a crossing choice, remove its
  matched vertex of A. Hall's condition still holds.
* A single crossing edge can instead be forbidden if absent
  among the starting choices. In particular if g is crossing
  and p was avoided, forbid g only when q was selected.
* If F is the only nonsingleton, fix its exposure and matching
  and colour the s singleton bases and all bases in C together
  with its boundary choice. In the applications of this variant h,g
  are internal to F or C and the internal matching in F avoids
  any exceptional edge there. The colouring can use ordinary
  C-to-A edges. Remove the vertices they cover in A as well.
  No chosen singleton crossing uses those vertices, and the
  remaining matching to singletons extends as before.

Two restrictions can break Hall's condition. Take either two
crossing edges h,g to be forbidden, or one component F to be
held fixed and one crossing edge g outside F to be forbidden.
If deleting those two items leaves Hall's condition false,
take a minimal deficient set W of A, of size r. By (1),
N(W) consists of r+1 components. In the first case two of
these, say H,G, have h,g respectively as their only edges
to W. In the second case the two are F and G, with only g
from G to W. These statements follow since at least two
neighbours had to be lost.

Call the other r−1 components U. For **any** w in W, the
vertices of W except w can be matched to U by minimality.
When w is covered separately, use these matching edges to
cover U. No other vertices of A need N(W). Indeed for every
subset Z of the remaining vertices, (1) applied to W together
with Z gives

    |N(Z) outside N(W)| ≥ |Z|.                                  (2)

Thus the matching outside W extends with the same rule for
preserving matched components. When a component of N(W) uses
an edge to A outside W, remove its covered vertex in A first.

We use two elementary consequences of
[025b](../cap-cover/025b-seven-cannot-cover.md). Up to seven
bases can be covered with any one ray prescribed. In particular
one can forbid any two slots, by prescribing their common
perpendicular. For one slot take any perpendicular. The
prescribed ray may be adjoined and later ignored. Also a
specified slot in one of eight disjoint bases can be avoided
by prescribing a different slot of that base and covering
the other seven.

The cost of C outside the rays of D is at least 5 if nonempty,
at least 9 for four vertices and at least 12 for six or more.
Indeed it costs three rays per vertex minus the internal edges.
At four vertices it is a forest. At six there are at most six
edges by the squared-degree bound, and for eight or more use
the degree bound three. Its order is even.

## 4. Only singleton components

Here s ≤ 10. For s ≤ 7 avoid p and q. For s = 8, C has at most
two vertices. Thus at most one exceptional edge can be internal
to C, say h. Avoid p. If g crosses and q was chosen, forbid g
in the extension. The same proof works when C is empty or has
no exceptional edge.

For s ≥ 9, C is empty. With at most one crossing exception use
the extension in §3. With both crossing, the same extension
works unless forbidding both breaks Hall's condition. In fact
one need only forbid a crossing edge if its private neighbour
was selected. Consider the deficient W of §3.

If s = 10, all three slots of every vertex of W come from D,
since all 30 rays are already there. But H and G have only
one edge each to W, so N(W) can supply at most 3(r+1)−4
edges. This is less than 3r.

If s = 9 and r ≥ 2, select h and match the rest of W to U.
There are 9−r ≤ 7 singletons left including G. Forbid g and p
in them. No other slot of these singletons occurs in W, and
(2) completes the matching outside W.

If s = 9 and r = 1, colour W and all nine singleton bases by
[036](../frame-average/036-ten-bases-always-colour.md). Keep the
choices on W,H,G. They may also cover vertices of A outside W,
which can be removed. Extend to the rest by (2). All new shared
edges are ordinary and any retained private choice was in the
original colouring, so no conflict is introduced.

## 5. One nonsingleton F

Here s ≤ 6. A fixed boundary choice of F can be combined with
the s singleton bases by 025b. We consider which additional
restrictions may be needed. Throughout, deleting a private
slot from the boundary choices matters only if it occurs there.

### Both exceptions internal to F

Try to expose a degree-two vertex avoiding both edges and use
the preceding observation. If b = 1 and p = q is the unique
boundary ray this works by §2. For the other b = 1 cases,
avoid whichever exceptional edge has that boundary ray as its
extra neighbour, or either edge if neither does. There are at
most two singletons. After the fixed boundary choice there are
at least two options on each, and forbidding one more slot
still leaves a solution since there is at most one contact.

For b ≥ 3 the only cases needing attention after the checks of
§2 are the following. Choose an h-safe position, relabelling
the exceptions as needed, and avoid q. If q itself belongs to
F, take a safe position different from it and use 025b. If q
is in a singleton, apply the indicated rows of §1.

* At order seven the exceptional pair is bc,de. The positions
  safe for bc are a,b,c. On the five-cycle UbcVa these give
  exactly P3. The other two positions of this cycle are not
  needed. Use 23333 with P3.
* At order nine choose the orientation with four safe positions
  and use 2333 with F4.
* At order eleven with b ≥ 5, and for larger orders, s ≤ 3.
  Use 233 with F2, since there are at least two safe positions.

### One exception internal to F

Take h internal. If g is unused, take any safe choice for h.
If g is internal to C, first suppose C has two or four vertices.
Then s+|C| ≤ 7. Prescribe a safe choice and colour these remaining
bases by 025b, applying §3. If C has at least six vertices,
then s ≤ 2 and b ≥ 3. Choose a safe position avoiding q.
The remaining singleton choices allow one more forbidden slot
as above.

Let g be crossing. If it touches F, take a safe choice for h
and cover the singletons with it. If that choice is g, the
prescription automatically avoids q. Otherwise g is unused
when retaining the chosen exposure.

Suppose g touches a singleton G. Take a safe choice and cover
the singletons. One can retain this choice and forbid g if
necessary unless excluding F and deleting g together breaks
Hall's condition. In that case take W,U of §3. Here U consists
of singletons.

If a safe position of F has an edge to W, use it and match
the rest of W to U. These crossings are ordinary. On the
remaining singletons forbid just g in G. This suffices by
025b and (2).

Otherwise use g and match the rest of W to U. The r covered
singletons include G. No safe position touches W. We must
choose a safe position for h and cover the s−r remaining
singletons while avoiding q. Here b ≥ 3, since with b = 1
the unique boundary position is safe and F touches W. If q
is in F there is another safe position, after which 025b
suffices. For q in a remaining singleton we have precisely
the following bounds.

| d | Remaining singletons | Applicable list in §1 |
|---:|---:|---|
| 5 | ≤ 5 | P3 |
| 7 | ≤ 4 | T3, A3 or F4 by §2 |
| ≥ 9 | ≤ 3 | F2 |

Equation (2) completes the matching. If the safe position is
crossing, its vertex of A is outside W and removed first.

### Neither exception internal to F

If both are internal to C, then for |C| = 4 use 025b on C and
the singletons with a boundary choice prescribed. For |C| ≥ 6
we have b ≥ 3, and avoid p,q on the boundaries as follows.

* For s = 0 choose any remaining position.
* For s = 1 we have d = 5 or 7. When both forbidden slots lie
  on F, choose there first. Otherwise take a permitted singleton
  choice. It hits at most (d−1)/2 boundary positions by §3 of
  041e. With b ≥ 5, even one further deletion leaves an option.
* For s = 2 necessarily d = 5. With a deletion on F, choose
  there first and cover the two singletons, on which there
  is at most one deletion. With no deletion on F, cover the
  singletons first. Their two choices hit at most four positions.

If only h is internal to C, avoid p and forbid g if crossing
and needed. There are at most five singletons. When p is on
F, choose a different position and use 025b. In the possible
exception b = 1 with p the sole position, F costs at least
23 rays. Then C is a single matching edge, s = 0 and A is
empty by (1), leaving no place for g. For p in a singleton,
use P3 at order five, F4 at seven, and F2 at larger orders.
Indeed s is at most 5,4,3 respectively, and b = 1 does not
fit with both C and a singleton.

It remains to consider h,g both crossing. With fewer crossing
exceptions the extension of §3 suffices. If either touches F,
choose it and cover the singletons by 025b. This avoids its
private neighbour, allowing the other crossing to be forbidden
if necessary. Otherwise take the deficient W of §3, since
without a deficiency there is no obstruction. The components
H,G are distinct singletons.

Select h and match the rest of W to U. Forbid p and g in the
remaining components. If F belongs to U, the remainder consists
of at most six singletons and 025b suffices. Otherwise there
are s−r singletons left, including G, as well as F. We can
orient the names so p does not occur in G. Indeed if p is
in G and q in H, the two distinct rays p,q would both be
common perpendiculars to h and g.

For b ≥ 3 the table below applies. A deletion on F can leave
any four positions of a five-cycle, which contain P3. An
order-seven component has adjacent boundary positions by its
description in §2.

| d | s−r at most | p in another singleton | p on F |
|---:|---:|---|---|
| 5 | 5 | 22333, P5 | 23333, P3 |
| 7 | 4 | 2233, A5 | 2333, F4 |
| ≥ 9 | 3 | 223, F3 | 233, F2 |

If p is elsewhere only the deletion of g matters. Finally if
b = 1 then s = 2 and r = 1. The rays h,g lie in the sole base
of W. Neither p nor q can occur in the opposite singleton.
Indeed a mate of g perpendicular also to h would be the third slot
of W and could not be private. Nor can p and q both be the
sole boundary ray, since that too would be a private common
perpendicular. Orient to keep that boundary ray. It leaves at
least one choice in G after g is forbidden. Complete by (2).

## 6. Multiple nonsingleton components

Aim to avoid p,q among all boundary choices. Recall that an
exterior ray can hit at most (d−1)/2 boundary positions in a
component of order d. The positions hit form an independent set
since adjacent positions already have the edge between them as
their unique common perpendicular. Use a perfect matching after
deleting a vertex outside that independent set.

Three nonsingletons must be three five-cycles with no singletons.
Take choices in order of increasing number of available options
after the two deletions. The initial sizes are at least 3,4,5
respectively, so the two hits per previous choice cannot prevent
this. Four nonsingletons do not fit.

Suppose two remain. By the costs of §2 they both have at least
five choices before deletions, except possibly an eleven-vertex
component with three choices paired with a five-cycle, and then
s = 0. For s = 0 any two lists of size at least two suffice
by the four-cycle exclusion. If just one choice remains on one
side, all five positions on the five-cycle are available and
at most two are hit.

For s = 1 the possible orders are 5 with 5,7,9, or 7 with 7.
If no singleton slot is deleted, choose a compatible pair
first and the singleton last. Otherwise choose a surviving
singleton slot first.

* With a nine-vertex component, if two singleton alternatives
  are available, take one leaving at least two boundary choices
  there. Indeed the alternatives hit disjoint sets and there
  were at least four choices after the other possible deletion.
  The five-cycle also retains at least two choices. If the
  singleton is forced, it hits at most four positions on the
  larger component. The five-cycle retains at least three, and
  any remaining choice on the larger one is compatible with
  some choice there.
* In the other cases each component retains at least two choices
  unless it had a deletion. When there is such a deletion, use
  the two alternatives as above on that component.

This suffices by the four-cycle exclusion.

Now s = 2 allows orders 5 with 5 or 7. If no singleton slot
is deleted, there are at least three compatible pairs between
the components. Indeed three or more choices remain on the
second side and each hits at most two of at least three choices
on the first. At most two pairs can block the two singleton
bases by §3 of 041e. Both singletons would have to be forced
to their mutual prohibition. The deleted slots would have to
be paired across the bases in one of two ways according to
which chosen ray hits them, determining the two choices.

If only one singleton slot is deleted, choose an alternative
there having no contact with the other singleton. At most one
boundary slot was deleted from the two nonsingletons. Thus at
least two positions on the five-cycle and at least one on the
other side survive. If just one survives on the other side,
the deletion was there, so at least three remain on the
five-cycle. Choose a compatible pair and then cover the final
singleton. The two-deletion cases on singleton slots are the
first six rows of the check below.

For s = 3 both nonsingletons are five-cycles and C is empty.
If at most one singleton slot is forbidden among p,q, use
rows 7–10 below. They cover two deletions on the cycles and
one on a cycle together with one in a singleton. Missing
deletions can be added freely up to these counts.

Suppose p and q are distinct singleton slots. If neither
exceptional edge is internal to a cycle, avoid p using row 10
and forbid g if crossing and necessary. Otherwise take h
internal to the first cycle. Retain the choice at one of
the endpoints of h and its internal matching. Both positions
are safe, so this avoids h. Only q needs to be forbidden.
The last two rows below use the known contact between h and
p. They give a choice in both cases, according as p is in
the same singleton as q or in a different one. This completes
the proof.

### Check for the two components

The program [two_components.cpp](two_components.cpp) puts the
listed triples on a first five-cycle, the second graph and the
singletons. The second graph is a cycle of the indicated length,
or 0 for the graph on paths of lengths 2,3,3. Boundary masks
use consecutive bits from the low bit, in cyclic order for
cycles. Mask 31 gives the entire list of five. For two deletions
on one five-cycle, 7 and 11 represent the two possibilities up
to symmetry. In the last two rows the first cycle uses consecutive
positions 0,1. Their common edge h has index 6. The singleton
bases start at indices 20,23,26. Slot 22 is q, and the column
p denotes the extra neighbour of 6 when used.

| Second | First mask | Second mask | Slots | p | Nodes | Interval tests |
|---:|---:|---:|:---:|---:|---:|---:|
| 5 | 31 | 31 | 22 | — | 4887 | 0 |
| 5 | 31 | 31 | 13 | — | 4418 | 0 |
| 7 | 31 | 127 | 22 | — | 12824 | 0 |
| 7 | 31 | 127 | 13 | — | 16590 | 0 |
| 0 | 31 | 31 | 22 | — | 11424 | 0 |
| 0 | 31 | 31 | 13 | — | 17349 | 718 |
| 5 | 7 | 31 | 333 | — | 259896 | 0 |
| 5 | 11 | 31 | 333 | — | 259181 | 0 |
| 5 | 15 | 15 | 333 | — | 240649 | 0 |
| 5 | 15 | 31 | 233 | — | 1017887 | 0 |
| 5 | 3 | 31 | 233 | 21 | 30678 | 0 |
| 5 | 3 | 31 | 233 | 23 | 38034 | 0 |

For each row enumerate selections of one ray per list. In a
counterexample any selection still independent in the partial
graph must have some additional perpendicular pair. Try each
possible first such pair, excluding earlier pairs in later
siblings. A pair joined by a three-edge walk cannot be added,
since this would give a square. Use a selection with the fewest
possible additions. If there are none, the branch is resolved.
If all selections have been blocked, use the same interval test
as in §1 at depth one. All 718 such tests exclude the case.

## 7. Reproduction

Run from this directory with a C++17 compiler and Python 3.10+.
The scripts use no input databases. The C++ programs stop with
a nonzero status on an unresolved case.

```sh
g++ -std=c++17 -O3 boundary_lists.cpp -o /tmp/ks-boundary-lists
/tmp/ks-boundary-lists
python3 -B safe_exposures.py
g++ -std=c++17 -O3 two_components.cpp -o /tmp/ks-two-components
/tmp/ks-two-components
```
