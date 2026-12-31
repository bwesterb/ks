# Two full triples and seven binary pairs always extend

**Theorem, computer-assisted.** Prescribe a real ray x at one in
dimension three. Require at most one selection on each perpendicular
pair and exactly one in each of at most **nine** listed orthogonal
triples. Suppose at most two of the listed triples consist entirely
of active rays, meaning distinct from x and nonorthogonal to it.
Then a colouring exists.

Thus a list of nine triples forbidding x at one needs **at least
three full triples**. There is no bound on the number of rays.
Extra unlisted geometric triples are allowed.

We use [056al](056al-splitting-repeated-slots.md) to work with
independent slots, even if some of the twenty active slots use the
same underlying ray. Two full triples give just **nine** choices
to test. We call these cells. A directed acyclic graph records
which long options in the seven pairs are forced in each cell.
This makes the search small enough to use a direct interval test
at the end.

## 1. Projections and terminal conflicts

A counterexample has exactly nine distinct listed triples, all
missing x, by [027c](../zero-arcs/027c-nine-required.md).
It has exactly two full triples by
[056aj](056aj-eleven-binary-pairs.md). The other seven are binary
contexts after discarding horizontals.

Use 056al and retain an inclusion-minimal set of **slot contacts**
still preventing choices of one slot per context. Every retained
contact is between disjoint original triples. Every slot needs
one, and at most one binary context can have either endpoint
meeting only one contact. Two contexts give at most one contact.

Take x vertical and represent each active ray by its planar
slope as in [056ah](056ah-one-full-triple.md). Call the six full
slots roots. In binary context i write Tᵢ for the longer slope and
Sᵢ for its opposite −Tᵢ/|Tᵢ|². Break ties arbitrarily. Since all
binary pairs are disjoint, no two short options can be in contact.
For each retained contact with Sᵢ put an arrow from the other
endpoint to Tᵢ. The source is a root or a long option. In either
case Tᵢ is the orthogonal projection of the source onto its planar
line. Its length is strictly smaller since the two original triples
are disjoint. Thus the arrows form a directed acyclic graph.

Call all remaining contacts terminal. They join two roots, a
root and a long option, or two long options.

A cell selects one root from each full context. Start with those
roots and follow all arrows. These choices are forced. If no
terminal contact has both endpoints reached, take every reached
long option and the short option in each remaining pair. This
avoids every retained contact. Consequently **each cell must
reach both ends of a terminal contact**. Conversely that condition
on the nine cells suffices to obstruct every formal choice.

## 2. Enumerating arrow graphs

The [checker](two_full.cpp) labels roots 0 through 5, long options
6 through 12 and their respective short options 13 through 19.
For every root and long option v use the mask M(v) of cells which
reach it. The root masks are the three rows and three columns of
the 3 × 3 array. At a long option use the union of the masks of
its immediate predecessors.

Every long option has an incoming arrow since its partner
requires a contact. For every incoming arrow there must be a
**private cell** in its source mask absent from the masks of
all other inputs at the target. Otherwise deleting the contact
preserves the target mask, all subsequent masks and the terminal
cover, contradicting minimality. At most one option can have
only a single input by 056al.

Order masks by cardinality and then by integer value. Along
arrows they are nondecreasing. Ties on an arrow require that
the target have only one input. We can therefore enumerate the
long options in mask order. Among equal masks put any target with
just one input last. Other targets with the same mask have no
mutual dependencies, so put them in order of integer predecessor
mask, using the indices already fixed. For each new long option
try all nonempty subsets of roots and earlier long options as
inputs, subject to the preceding tests and §3.

Permute the three roots in each full context and optionally swap
the contexts. This permutes the nine cells. Require the sorted
list of masks to be lexicographically least under these 72 maps.
A prefix failing the test cannot lead to a least list since
inserting further images can only decrease the first elements
of the sorted image.

## 3. Geometric restrictions with possible repeated rays

Keep a graph on the twenty slots. Include edges within full
contexts and within binary pairs. Add arrows and terminal
contacts as undirected edges between the actual slots of the
contact. For an arrow to Tᵢ the slot is Sᵢ.

Two distinct binary slots cannot be equal as rays. Two different
slots of one full context cannot be equal either. Also, contexts
linked by a contact are disjoint, excluding any equality between
their slots.

In any square of this graph some two opposite vertices must
represent the same ray by uniqueness of a common perpendicular.
A square involving a within-context edge is impossible. Indeed
consider two successive edges, one within a context, with the
other either within that same context or going to a disjoint
one. The outer slots are different in both cases. Applying
this at either end of the given edge rules out both possible
equalities. For a square of contacts require at least one of the
two equalities to remain possible by the preceding tests.

In particular, when enumerating inputs to Sᵢ, compare it to
each earlier Sⱼ. Their common neighbours, including Tⱼ if
present in the new input list, must all be the same ray. Thus
if there are at least two such neighbours, Tⱼ is impossible,
at most one can be a long option, and its context cannot already
be linked to the context of a root among them. This is the
earlier square test used while constructing the arrow graph.

## 4. Covering the cells

After the arrows are fixed, try all terminal contacts passing
the geometric tests. One with ends v,w hits the cells of
M(v) ∩ M(w). Branch on an unhit cell with fewest remaining
options. An option skipped in earlier positions of this branch
is excluded from later children. Prune if a selected terminal
contact loses its last privately hit cell.

The number of possible terminal edges fits in one 64-bit mask.
Initially there are at most 9 + 6·7 + 21 = 72 possible pairs.
Each of at least thirteen incoming arrows forbids at least one
different terminal pair, namely the pair of its source and target,
since the two contexts already have a contact.

### Essential arrows

For every cell and vertex it reaches compute which single arrow
deletions would make the vertex unreachable. A root has the
empty set. At a long option take all inputs reachable in that cell.
For each such input take the corresponding set at the source
together with that input arrow itself. Intersect over the inputs.

For each cell keep the set of arrow deletions which would render
every terminal contact hitting that cell ineffective. For a new
hit intersect with the **union** of the deletion sets at the two
ends of the terminal contact. The initial set used in the code
may omit arrows whose source is unreachable in the cell, since
deleting such an arrow cannot help there.

If some arrow is absent from the union over cells, prune. It
could never be essential. This test is also applied to each
terminal option individually before starting the cover search.

### Remaining contact demands

At a root require one incident contact. At a long slot require
two except in the single permissible deficient binary context.
If a short slot has just one contact that context is already
identified. Reject when the available edges cannot meet the
demands. Also sum the remaining demands. Since every added
terminal contact must hit at least one new cell and supplies just
two endpoints, the sum cannot exceed twice the number of unhit
cells. Check the original degree conditions again at the end.

## 5. Geometry at a terminal graph

Use a formal horizontal normal for each binary pair and include
x. This gives 28 labelled rays with possible coincidences.
The following test uses squared inner products of unit
representatives, including heights measured against x. Start
all intervals in [0,1] and set the known perpendicularities
to zero.

In addition to the constraints of
[028b](../active-audit/028b-context-search-and-rigidity.md),
each long option has height at most 1/2. There is a second
improvement. For any root or long option r consider the shortest
paths of arrows from it to both ends of a terminal contact.
Allow empty paths. If both ends are reachable and the two
path lengths sum to t, then

    height(r) ≤ cₜ = pₜ/(1+pₜ),       pₜ = cos(π/(t+1))^(t+1).

There can be no such obstruction with t < 2. Indeed the turns
along the two paths have cosines multiplying to the product
of the endpoint lengths divided by |r|². Their angular sum is
at least the separation of the two ends. Add the complementary
angle to π, whose cosine is the reciprocal of the product of
the endpoint lengths since their slopes have dot product −1.
The cosine product is now 1/|r|² and the angle sum at least π.
Use concavity of log cos as in 056ah. Common initial steps can
be counted twice. The code uses the table from 056ah and
[056ai](056ai-ten-binary-pairs.md) through t = 7.

Enforce the unit sum on each triple seen by any fourth ray,
the corresponding upper bound one on sums at perpendicular
pairs, and the length-three path product of 028b. For this
use the outward integer arithmetic in
[squared_intervals.hpp](../squared_intervals.hpp). Contract
for up to 32 passes, then split a widest height among the
roots and long options. Both halves include the midpoint.
Reaching depth 64, running out of splits or exhausting the node
limit would leave an unresolved graph.

## 6. Reproduction

Run in this directory with assertions enabled.

    g++ -std=c++20 -O3 two_full.cpp -o /tmp/ks-two-full
    /tmp/ks-two-full

The numbers of arrow prefixes, including the empty one, are

    1, 2, 11, 97, 1071, 13390, 182086, 2625294.

The terminal searches visit **7,186,431** nodes. The geometry
test receives **39** graphs with all binary endpoints of contact
degree at least two and **1,339** graphs with one deficient
binary context. Counts include repeated labellings. It refutes
all of them in **109,882** interval boxes. This proves the theorem.
