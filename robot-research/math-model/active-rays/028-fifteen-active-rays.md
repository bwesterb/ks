# Fifteen active rays and a stronger degree bound

**Theorem (computer-assisted).** In real or complex dimension three
the least number of distinct rays in a GHZ proof is **15**. At equality
the rays, the state and the list of distinct contexts are unique up to
relabelling and an orthogonal or unitary transformation. In a KS set
on n distinct rays, **every ray has at least 16 other rays
nonorthogonal to it**. Equivalently,

    Δ ≤ n − 17.

The last step uses rigidity and a second colouring. The minimum alone
would give only Δ ≤ n − 16. These are local requirements. They leave
the minimum order of a KS set open.

We use [Bu, Wu and Xu, Definition 2 and Lemma 1](https://arxiv.org/pdf/2612.27917#page=2).
Their lower bound for g₃ is 14. They relate g₃ to maximum degree by
deleting a vertex and its neighbours. We give two reproducible searches
with different starting points, a hand proof of rigidity once the graph
is known, and a colouring argument that rules out equality in that
deletion bound. The [second search and hand proof](../active-audit/028b-context-search-and-rigidity.md)
can be read independently. Neither search needs a bound on the minimum
order of a KS set or a list of forbidden subgraphs from another search.

## What is counted

Fix a state ray v. A context is a set of pairwise orthogonal rays
whose span contains v. A GHZ proof is a family of such contexts
on a finite set of rays admitting no independent set meeting all the
contexts. Independence uses **all** orthogonal pairs. The state is
given separately. A ray is active if it is different from v and
nonorthogonal to v.

Delete all rays perpendicular to v from every context. Each remaining
context still spans v by orthogonal expansion. If v is listed, drop it
and all contexts containing it. Any independent transversal left by
these operations extends by choosing v if listed and assigning zero
to the deleted perpendiculars. Unused rays can also be dropped.
Thus a minimum proof uses only active rays. It needs at least three
rays, since a context on active rays has size two or three and a single
pair always admits a choice.

For comparison, a KS colouring chooses exactly one ray per required
base and never two orthogonal rays. If we insist on choosing v then
every base through v is already hit and we must discard its neighbours.
The remaining bases reduce to contexts of the preceding kind, by just
discarding the rays perpendicular to v. A colouring of this reduced
problem extends to the original system with v chosen. Consequently
in a KS set the n − 1 − deg(v) active rays support a GHZ proof.
The same reasoning applies to a system with just some bases required.

## First search, starting with the entire orthogonality graph

Take a proof with the least number of active rays and keep every
orthogonality. Add every orthogonal triple as a required context.
This only makes a colouring harder. Delete pair requirements, keeping
their orthogonal edges, until the remaining family of pairs is
inclusion-minimal subject to the contradiction. The following
restrictions are necessary.

1. The graph is connected, since a contradictory component would
   suffice. It contains no four-cycle, since two distinct rays have
   only one common perpendicular. Here even a four-cycle with a chord
   is forbidden.
2. The required pairs form a matching. Given one endpoint x, the
   other is the ray of the nonzero projection of v onto x's
   perpendicular plane. A required pair occurs in no active triangle,
   since its common perpendicular would be orthogonal to v.
3. Every ray belongs to a remaining context. Deleting any one ray
   and dropping all contexts through it must restore colourability,
   by minimality of the ray count. A degree-one vertex can always be
   restored after such a deletion, selecting it exactly when its
   neighbour is unselected. The same works for a degree-two vertex
   in a triangle, selecting it when neither neighbour was selected.
   Such a vertex has no other context by item 2. Hence minimum degree
   is at least two and all triangle vertices have degree at least three.

For each order, `geng -c -f -d2` generates the connected square-free
graphs with the required minimum degree. [check.cpp](check.cpp) keeps
those passing the triangle test. It enumerates matchings of eligible
edges covering all vertices outside triangles. First it chooses an
uncovered vertex and tries all still available partners. Once all are
covered, it can also leave a vertex unmatched. There is no assumption
that a graph has only one such matching.

For each matching the program tries to choose an independent set hitting
every triangle and matched pair. At any step branch on the available
vertices of an unhit context with fewest options. This is exhaustive,
since a transversal must choose one of these vertices. Retain the
contradictions passing both minimality tests above. For vertex deletion,
setting its bit in both masks marks the incident contexts hit and the
vertex unavailable, leaving its neighbours available.

## The geometric exclusion

For each required pair add a separate label h for its possible
completion, adjacent to the pair and to a final state label v.
Different h labels are allowed to represent the same ray. This is
important when two bases have the same discarded outcome. We do not
reapply the four-cycle test on these augmented graphs.

For unit representatives write p(i,j) = |⟨i,j⟩|². Use one variable
in [0,1] per unordered pair, fixed to zero on edges. In a fixed row,
entries on an orthogonal pair sum to at most one and entries on an
orthogonal triple sum to one. In addition every path a–b–c–d satisfies

    p(a,d) = (1 − p(a,c))(1 − p(b,d)).

Indeed, complete b,c to an orthonormal frame. Only the third coordinate
can contribute to the inner product of a and d. Taking the squared
modulus gives this formula over either field. All rules are necessary
even with coincidences of nonadjacent labels.

[squared_intervals.hpp](../squared_intervals.hpp) bounds these variables
on the integer grid of denominator 2²³. The true variables may be
irrational. For a sum use subtraction of the other endpoint bounds.
For z = ab on [0,1] use the products of the two lower and two upper
bounds. When the denominator is positive use also

    a ≥ lower(z)/upper(b),     a ≤ upper(z)/lower(b),

and exchange a,b. Round lower bounds down and upper bounds up.
Products of grid integers use at most 2⁴⁶, with room for rounding in
signed 64-bit arithmetic. Skipped constraints, early stopping and the
limit of 32 propagation passes only weaken exclusion.

An empty interval disproves the box. For each coordinate in turn
split the current box at the grid midpoint rounded down when strictly
interior. Both halves contain the cut. Propagate each half and keep
the coordinatewise interval hull of the surviving boxes. If neither
survives we have a contradiction. This search uses one sweep, the
default depth of one. No decision of existence follows from surviving.

## Counts and reproduction

| Active order | Graphs | After triangle test | Matchings | Geometry tests | Survive |
|---|---:|---:|---:|---:|---:|
| 3–14 | 2,316,538 | 693,357 | 10,516,736 | 88,582 | 0 |
| 15 | 25,757,799 | 8,365,597 | 184,280,243 | 949,386 | 1 |

Run in this directory with Python 3.10 or later, a C++17 compiler and
nauty's geng (tested with 2.9.3). Leave assertions enabled.

    python3 -B verify.py

Set GENG to an absolute executable path if needed. [verify.py](verify.py)
checks the counts by order and identifies the sole augmented survivor
by an isomorphism fixing the state. The [independent implementation](../active-audit/028b-context-search-and-rigidity.md)
requires no nauty and starts with bare contexts, then searches for
extra edges. It uses a different grid, propagation code and order of
tests. Both enumerations are finite computer checks pending formalisation.

## The exact example and what equality entails

Use the labels of [set20.json](../../experiments/minimal/set20.json)
with state 19, omitting 8,10,15,18 and the state from the active list.
The complete constraints are

    triples     (0,1,2) (0,3,4) (1,5,6) (2,11,12) (4,13,14)
                (7,9,11) (12,16,17)
    pairs       (3,7) (5,9) (6,13) (14,16)
    extra edge  (3,17).

[example.py](example.py) checks distinctness and all orthogonalities
in ℤ[t] with t = √(√2−1), reducing by t⁴ + 2t² − 1. This is exact
since √2−1 has negative norm in ℚ(√2) so cannot be a square in
that field. The script tests all 2¹⁵ subsets. There is no independent
transversal, and dropping any of the eleven contexts restores one.
This supplies existence. [The rigidity proof](../active-audit/028b-context-search-and-rigidity.md#geometric-rigidity)
shows that every placement of the survivor, including its state, is
equivalent to this one. The edge (3,17) cannot span the state since
3 already has partner 7. Edges in active triangles cannot span the
state either. Thus even if triples were added or pairs dropped in
the reduction, the original proof must have had exactly these eleven
distinct contexts.

## Why 15 active rays cannot occur at a vertex of a KS set

Suppose precisely 15 other rays are active at v. The preceding
classification identifies them with the example, including the state.
All four pair contexts must come from actual bases. Consequently the
four completion rays H = {8,10,15,18} are present. Call all rays in
the perpendicular plane of v horizontal. There may be arbitrarily
many more horizontal rays.

Set v to **zero**. Choose the active set S = {1,4,11,17} and all
four rays of H. The script verifies the following small facts exactly.

* S ∪ H is independent. S meets each active triple exactly once.
* Each s in S forbids just one possible horizontal ray, the common
  perpendicular of s and v. These four forbidden directions avoid H,
  and no two of them are orthogonal.

In the horizontal plane the orthogonality graph is a matching with
possible isolated vertices. Each edge has at least one permissible
endpoint by the second fact. Keep any endpoint already chosen in H,
otherwise choose one permissible endpoint. Leave every other horizontal
ray outside H unchosen. This preserves independence and hits every
base through v. A base avoiding v contains at most one horizontal ray.
If there is one, its active pair spans v and is among the four listed
pairs, so its horizontal ray belongs to H. Otherwise it is one of
the seven active triples. Every base is therefore hit exactly once.

This contradiction proves n − 1 − deg(v) ≥ 16. For instance, on
29 rays the maximum degree is at most 12. The rigidity argument
controls all added horizontal rays without assuming a bound on how
many bases go through v.
