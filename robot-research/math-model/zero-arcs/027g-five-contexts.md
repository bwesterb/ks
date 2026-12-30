# Two prescribed rays and five other bases

**Theorem, computer-assisted.** Let x,y be unit representatives of
two distinct real rays in dimension three. If

    |x·y| ≥ 0.69,

then any five required orthogonal triples can be met by an independent
set containing both rays. This permits arbitrary overlaps of the
triples. In an uncolourable family any two rays missed together by
at most five required triples therefore make an angle **greater than
arccos(0.69), about 46.37°**. In particular this covers the threshold
1/√2 used in [041d](../matching/041d-five-loose-bases.md) even at
five bases.

Two more conclusions of the proof are useful separately.

* Mark any subset of the rays available. Suppose each of five
  distinct triples has at least two available members. With **at most
  two** triples reduced to two available members, an independent set
  of available rays always meets all five. The proof uses the
  absence of four-cycles and the unique completion of a perpendicular
  pair only. A complete list of 24 necessary patterns is obtained
  for failure when more triples are reduced.
* For |x·y| ≥ 0.645, if selecting x,y leaves an unmet triple with
  only one available ray, an extension over five triples always
  exists. Thus any obstruction with overlap from 0.645 up to
  0.69 must start with one of those 24 patterns.

These are sufficient conditions for extension. Sharpness of the
five-base bound remains open. Run `python3 -B five.py` with assertions
enabled in this directory.

## 1. Two kinds of obstruction

Orient x,y so their inner product is positive. Select them and
repeatedly take the sole available member of an unmet triple
whenever possible. Each selection removes all triples it meets
and makes its perpendiculars unavailable. By the four-context
lemma of [027e](027e-propagating-margins.md), an obstruction must
either block a triple entirely during these forced selections or
start with five distinct unmet triples having at least two
available rays apiece.

A blockage using fewer than five triples already implies the
stronger bound in [027f](027f-two-terminals.md). Otherwise there
are four forced selections before the blocked triple. Use the same
cause lists and equivalence test as in 027f. The
[generator](terminals.py) gives **100 classes**. Each class
uses five labelled triples. In the first four triples the last
slot is the forced ray. The entries in a row specify which earlier
selection is perpendicular to each of the other slots, or to
each slot in the last triple. A cause 0 or 1 prescribes a slot
perpendicular to x or y. All other causes prescribe edges between
slots. Labelling coincident occurrences separately does not change
the necessary identities in §3.

## 2. Five contexts, at least two available per triple

This step works for arbitrary global availability. Call the sets of
available slots contexts, either pairs or full triples. Identify
repeated available rays as vertices. A mandatory edge joins any two
members of a context. No further edge may create a triangle on a
mandatory edge, by uniqueness of the common perpendicular. For a
pair the third ray was unavailable throughout. For a full triple
it is already the third vertex of the context. No four-cycle is
allowed, even with chords.

### Generating the five contexts

The [checker](five_patterns.py) constructs all possible context
incidences up to relabelling. The bipartite graph on contexts and
their member rays has no cycle with fewer than five context nodes.
Two contexts cannot share two rays. Three pairwise intersections
on distinct rays give a triangle on those rays, already ruled out
by the completion condition. Four successive distinct intersections
would give a four-cycle of rays.

In a forest one can grow the contexts from an initial context in
each component, adding at most one old vertex each time. If there
is a cycle it uses all five contexts. There can be no further
identifications, since any additional connection to this cycle
would give a shorter cycle. Grow four successive contexts and
close the cycle by adding a context on two old vertices. These
vertices must have old graph distance at least four. These rules
may generate extra candidates, which is harmless. To identify
equal incidences under relabelling, record for each vertex the
indices of its contexts, sort these lists as a multiset and minimise
over permutations of the context indices.

### Adding perpendicularities

For each incidence pattern list all possible assignments using
one vertex per context. A vertex may be used for more than one
context. Discard assignments containing a mandatory edge and
record the pairs of vertices within each remaining assignment.
An obstruction requires extra edges hitting every remaining
assignment. Keep a minimal such set of edges. For an unhit
assignment try each legal edge in it, banning earlier choices in
the later branches. Reject edges creating a forbidden triangle or
a four-cycle. When all assignments are hit, check that each used
edge has its own assignment hit just by that edge. Finally group
equivalent edge sets under permutations preserving the context
incidences.

| Pairs | Context incidences | Patterns after extra edges | Source assignments |
|---:|---:|---:|---:|
| 0 | 20 | 0 | 0 |
| 1 | 48 | 0 | 0 |
| 2 | 76 | 0 | 0 |
| 3 | 74 | 1 | 1 |
| 4 | 44 | 8 | 47 |
| 5 | 17 | 15 | 83 |
| Total | 279 | 24 | 131 |

This proves the assertion on arbitrary availability. Run
`python3 -B five_patterns.py` to print the 24 patterns as context
lists and extra edges.

### Sources

Now take the availability after selecting x,y. Assign each pair a
source x or y perpendicular to its unavailable third member. The
source then lies in the span of that pair. Two distinct pairs that
meet cannot have the same source, since the common member determines
the other member by projection of the source. Neither source can
be a vertex of the unmet triples.

If all pairs admit the same source then all five contexts span that
source, so [027c](027c-nine-required.md) gives a transversal. Every
vertex of these contexts is compatible with both initial selections.
Thus we need only use assignments involving both sources. Identify
these under source interchange and permutations preserving the
pattern with its extra edges. This gives the last column of the table.

## 3. Projecting different test vectors simultaneously

The remaining test is an inequality on the inner products of a
short list of vectors. It applies to both the forced lists and the
five-context patterns. Let V₀ = x and V₁ = y. For every vertex j,
write Qₐⱼ for the orthogonal projection of Vₐ onto that ray.
Thus the following **vector equations** hold.

* For a full triple, its three projections sum to Vₐ for every a.
* For a pair of source Vₐ, its two projections sum to Vₐ.
* For a forced-list slot perpendicular to Vₐ, Qₐⱼ = 0.

In two of the five-context cases we add a third test vector
V₂ = Q₀₀ and all its projections. Then Q₂₀ = V₂ and Q₂ⱼ = 0 at
every neighbour of vertex 0. No condition on the length of V₂ is
needed. The two cases have pattern numbers 20 and 21 in the order
printed by the checker, with sources 0110 in the order of the four
pairs.

For each **ordered** pair of test vectors the following are zero.

    (Qₐⱼ − Vₐ) · Qᵦⱼ                         for every j,
    Qₐᵢ · Qᵦⱼ                                for every edge i,j.

Indeed the first vector of the first line is perpendicular to ray j,
and both test vectors use the same rays. Mixed products between the
two or three families of projections are important here.

### Certificate format

Use p = 645/1000 for forced lists, p = 690/1000 for the other
patterns. Begin with the form

    p (‖V₀‖² + ‖V₁‖²) − 2 V₀·V₁.

For each line of [five.txt](five.txt), the first field is the cause
list or the pattern number and sources. The second field is the
number of test vectors. The remaining fields in units of 10⁻⁹ are
coefficients of zeroes added to the form. In lexicographic order
of (a,b), take first the vertex expressions above in vertex order,
then the edge expressions. Use all within-context edges first, in
context order and then slot order. Then use the extra edges in
their printed order, or the inter-triple edges in occurrence order
in a forced list. A last coefficient multiplies ‖V₀‖²−‖V₁‖².

The [verifier](five.py) eliminates the vector equations by ordinary
substitution with a common scaling to avoid fractions. If the
current coefficient row of a relation is r with pivot rₖ, a row v
is replaced by rₖ v − vₖ r and column k dropped. This parametrises
all solutions by scaling the remaining free variables. It then
checks positive definiteness of the resulting symmetric form by
integer elimination. Apply the scalar result to each coordinate
and add. Since the initial vectors are unit, the expression is
strictly positive. This proves x·y < p in every obstructed case.

The 231 certificates comprise 100 forced lists, 129 two-vector
patterns and 2 three-vector patterns. They were found by semidefinite
optimisation. Verification uses only integer arithmetic. The
computer-assisted proof awaits
formalisation.
