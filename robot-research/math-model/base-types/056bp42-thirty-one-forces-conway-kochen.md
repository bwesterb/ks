# Thirty-one contacting basis pairs force Conway–Kochen

Take distinct real rays in dimension three. On a list of T
distinct bases write J for the number of disjoint basis pairs
with a perpendicular ray pair across them. Write E for the
number of different ray pairs so witnessed.

**Theorem, computer-assisted.** Suppose a KS family of order
at most 31 contains nine bases with **J = 31**, or ten with
**J = 38**. Then the entire family is the
[Conway–Kochen 31](../../experiments/local-minimality/ck31.txt)
up to a common orthogonal transformation.

There are exactly four such nine-base lists, all equivalent
by symmetry. Every one has E = 24. Their union is the unique
ten-base list attaining 38 and has E = 25. One may start with
an uncolourable partial specification and count contacts on
any list of geometric bases, since adding the remaining
basis and pair constraints preserves uncolourability.

## 1. Consequences for small KS families

The following upper bounds on J apply to **every** sublist.
The last two columns improve averaging from the sharp
maxima of [056bp40](056bp40-sharp-contact-pairs.md).

| Order | T = 9 | T = 10 | T = 11 | T = 12 |
|---|---:|---:|---:|---:|
| At most 31 | 31 | 38 | 45 | 54 |
| At most 30, or different from Conway–Kochen | 30 | 37 | 45 | 54 |

Indeed summing J over single deletions counts each pair
T−2 times. Thus ten bases with J = 38 must include nine
with J = 31. In any eleven at most one deletion can leave
38. Hence 9J ≤ 38 + 10·37 = 408 and J ≤ 45. Another
averaging step gives J ≤ 54 on twelve.

These are inequalities on raw incidence counts. For every
perpendicular pair xy of rays covered by the list, let r(x)
and r(y) denote their listed multiplicities, and b be one
if a listed basis contains both, zero otherwise. Then

    J = Σ (r(x)−b)(r(y)−b).

A basis on x outside their possible common basis is disjoint
from any such basis on y, by uniqueness of the common
normal. This proves the formula. Thus through 30 rays the
bound 30 for nine bases now counts every witness, improving
on [056bp39](056bp39-nine-through-thirty-one.md) when
witnesses repeat.

## 2. Old graphs

At nine bases with J = 31, 056bp40 gives J ≤ 25 on each
eight and 056bp39 gives E ≤ 30. Use the **745** old graphs
of [056bp41](056bp41-repeated-nine.md). Exactly one is
isomorphic to the graph on the 25 old rays of the following
nine triples in Conway–Kochen. Use the order of the
function `triples` in [thirty_one_graphs.py](thirty_one_graphs.py)
and number from zero.

    2, 3, 5, 10, 11, 12, 13, 14, 15

These 25 include all nineteen positions of
[049q](../fields/049q-nineteen-fixed-vertices.md), so this
case forces the full Conway–Kochen 31.

The [short list check](ck_contacts.py) on Conway–Kochen
finds the four nines by deleting any of 2, 3, 15, 16 from
the ten

    2, 3, 5, 10, 11, 12, 13, 14, 15, 16.

A quarter-turn in the first two coordinates cycles the
choices. The four lists have 19, 4 and 1 witnesses of
multiplicity 1, 2 and 4 respectively, the ten has 18, 4
and 3. Here multiplicity counts how many disjoint basis
pairs witness the given ray pair.

For every other old graph keep all its rays and minimize
the number n of additional rays preserving uncolourability.
Each old graph admits a colouring, checked directly.
As in [056bp37](056bp37-complete-seven-through-thirty-one.md),
each additional ray must occur in a basis and have total
degree at least three. In brief, a ray on no basis can
always be set to zero, and one with only its two mates as
neighbours can always be filled last. We have 1 ≤ n ≤ 9.

## 3. Assigning outside supports

Use the graph H on the additional rays. The support of an
outside ray consists of its perpendiculars in the old graph.
An anchor has an old perpendicular pair in its support.
An edge of H is mixed if its endpoints share an old
supporter. Such an edge is off every triangle of H.
Every vertex of H lies in a triangle, on a mixed edge
or among the anchors.

Use [the marked graph generator](repeated_shapes.cpp) as
in 056bp37 §2 and 056bp40 §3. It generates square-free
graphs on n vertices and marks the mixed edges and the
anchors, deduplicating by full marked adjacency matrices.
A vertex of degree d in H and mixed degree m needs at
least

    max(3−d, m + 2·[anchor])

old supporters. Indeed the mixed edges require distinct
ones and none of these can belong to an old pair completed
by the anchor. Vertices of degree below two, mixed degree
at least two and all anchors therefore belong to D,
the possible outside rays with at least two old supporters.
For anchors and nonanchors separately bound the number
requiring support size at least k by the number of candidates
of that type. Do this for every k ≥ 2. In particular
a repeated support of size at least two would determine
the same outside ray.

For the 740 graphs with fixed geometry up to conjugacy
compute D by taking common normals to old pairs, omitting
old normals. Compute also all edges among these rays. The
subgraph forced into D cannot exceed its maximum degree,
or its maximum number of anchor neighbours. Exclude an
edge between anchors if none is possible and a triangle on
these vertices if D has none.

Use the [support assignment](outside_supports.cpp) and
colour extension tests of 056bp37 §§3–5. The initial old
colour test here can take a sample of 64 when more are
available. Every successful extension is a colouring.
With a support completing several old pairs, require
**each** completed pair to be hit when the outside ray
is omitted. At a full surviving assignment, try every
independent set hitting the triangles by branching on an
unhit triangle with fewest available slots.

[The driver](repeated_outside.py) computes the geometry in
the field given by 056bp41. All tests are invariant under
the possible embeddings, since the dot products are tested
only for vanishing. Reduce integral coordinates and metric
at a verified modular root of the monic defining polynomial.
Nonzero modular products exclude perpendicularities.
For exact adjacencies in D, check modular zeros in the
original field. In the search extend modular coordinates
by common normals whenever two neighbours are determined.
A zero modular vector gives no inference. These are only
necessary conditions on any further rays.

One may permute old labels by an automorphism of the graph
when trying supports at one chosen vertex. Relabelling a
counterexample gives a counterexample on a geometry still
covered by 056bp41. This argument requires neither that
the automorphism fixes a particular embedding nor that a
sample of old colours is invariant. No colouring test
can prune an actual counterexample.

## 4. The four graphs with rotating pairs

Here one or three pairs in X⊥ remain free after fixing the
other old positions, the core. Call the members of these
pairs rotating. Each rotating member sees only X and its
partner among old rays.

An outside ray can see at most one rotating member by
uniqueness of the common perpendicular. If it sees such
a member it cannot see X, as it would then be the partner.
Nor can it see any other old neighbour of X.

Generate D by the following rule.

* For each common normal w of two core rays outside the
  old graph, include its exact core support. To include a
  rotating supporter too, w must be oblique to X and the
  rotating supporter must be the common normal of w and X.
  Both it and its partner must avoid all core neighbours
  other than X, meaning that neither is perpendicular to
  any other core ray. If this test passes, also include
  each possible one-member addition from the rotating rays.
* The only remaining supports in D consist of one rotating
  and one fixed member, with the fixed member oblique to X.
  Include them all. These positions are initially unknown.
  None can be an anchor.

Use the same marked graph test, dropping the degree and
triangle bounds within D. The counts by support size may
overestimate the available rays since different labels may
describe the same core normal. Do not assign two supports
sharing two or more members. Require exact adjacency
between two rays determined by core pairs. In the
singleton exclusion of 056bp37 §3 only use old supporters
in the fixed core. This avoids inferring that a rotating
supporter of a candidate normal must actually occur there.

[Coordinate propagation](moving_supports.hpp) now treats the
rotating old positions like additional unknown rays with
their prescribed edges. Begin with the core and all
assigned support labels determining core normals. As new
positions are inferred, enforce the incident edges to
known positions and exclude impossible proposed supports.
For symmetry at a new assignment use the old graph
automorphisms preserving the core and fixing each earlier
support as a set. Any counterexample would include one
with the least label in its orbit at this step.

## 5. Result and verification

The counts below combine the two runs. A terminal is a
full support assignment surviving the initial colouring
tests, after all hidden labels have been expanded.

| Old rays | Old graphs tested | Marked H | Terminals |
|---:|---:|---:|---:|
| 22 | 1 | 696,347 | 0 |
| 23 | 17 | 961,114 | 198 |
| 24 | 156 | 1,184,144 | 56 |
| 25 | 324 | 374,974 | 0 |
| 26 | 246 | 58,727 | 0 |
| Total | 744 | 3,275,306 | 254 |

All 56 with 24 old rays admit colourings when the full
graph is tested. For the other 198 the full graph fails
[the squared-cosine interval test](../squared_intervals.hpp)
at depth one. Thus none gives a KS extension.

Use the signatures from 056bp41 §6. Run with assertions
enabled, using GNU C++20.

    g++ -std=c++20 -O3 -march=native repeated_shapes.cpp -o /tmp/ks-shapes
    g++ -std=c++20 -O3 -march=native -DKS_DENSE_NINE outside_supports.cpp -o /tmp/ks-fixed
    g++ -std=c++20 -O3 -march=native -DKS_DENSE_NINE -DKS_MOVING outside_supports.cpp -o /tmp/ks-moving
    python3 -B ck_contacts.py
    python3 -B repeated_outside.py /tmp/ks-match9d /tmp/ks-path9d /tmp/ks-shapes /tmp/ks-fixed
    python3 -B repeated_outside.py /tmp/ks-match9d /tmp/ks-path9d /tmp/ks-shapes /tmp/ks-moving --moving

After the graph index and order, the numerical columns give
marked graphs, search nodes, calls and successes of the
initial colour test, terminals, cases past the first interval
test, unresolved cases and CPU seconds. Numeric arguments
after the executable paths may restrict a run to particular
zero-based graph indices.

With the two signature files already available, a full
replay used about 308 CPU seconds on the fixed cases
and 99 CPU seconds on the moving cases.
