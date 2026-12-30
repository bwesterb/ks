# Every KS ray has at least seventeen nonorthogonal companions

**Theorem (computer-assisted).** In a real or complex three-dimensional
KS set of n distinct rays, at least **17** other rays are nonorthogonal
to each ray. Thus

    Δ ≤ n − 18.

On 29, 30 and 31 rays this gives maximum degrees 11, 12 and 13
respectively. This strengthens the local result of
[028](../active-rays/028-fifteen-active-rays.md). No criticality or
coverage assumption is needed.

## Saturating the remaining contexts

Choose a state v among the rays. A ray different from v and
nonorthogonal to it is active. The others except v are horizontal.
By 028 there must be at least 16 active rays. Suppose there are
exactly 16. Consider all orthogonal triples on those rays and **all**
orthogonal pairs spanning v, whether or not their horizontal completion
was present. They have no independent transversal. Indeed a transversal
would colour the original set with v selected.

If any 15 of the active rays already give a contradiction, they
are the unique pointed system of 028. [030b](030b-extending-the-fifteen.md)
shows that a KS set containing it needs at least 20 active rays.
For this application only the first step of 030b is needed. Its
53-ray closure admits a colouring with v = 0. If the single extra
active ray is outside the closure, no base avoiding v can contain
it, so it can simply be set to zero. The remaining horizontal pairs
are free to complete.

Otherwise deleting any active ray and all its incident contexts
restores colourability. Keep all active triples, minimize the required
pairs by deletion and then minimize the remaining extra edges subject
to uncolourability, retaining every edge of a required context.
Vertex deletion and individual pair deletion still restore colourability.
All vertices remain covered, since an uncovered ray could be deleted
without affecting existence of a colouring. These are precisely the
hypotheses used in [028b](../active-audit/028b-context-search-and-rigidity.md#reductions-for-a-minimum-proof)
for the search starting with contexts. This argument needs only
minimality within the given active rays.

## Enumeration on 16 active rays

Run these commands from this directory. The programs need Python 3.10
or later and a C++20 compiler, with assertions enabled.

    g++ -O3 -march=native -std=c++20 ../active-audit/classify.cpp -o /tmp/ks-ctx
    /tmp/ks-ctx 16 > /tmp/ks-ctx16
    python3 -B sixteen.py contexts /tmp/ks-ctx16
    python3 -B closure.py

The classifier's default run for 028b is unchanged. With argument 16
the counts are as follows. They include repeated labellings.

| Bare patterns | Nodes | Minimal covers | Geometry tests | First survivors |
|---:|---:|---:|---:|---:|
| 149,459 | 129,854,086 | 8,657,183 | 2,249,155 | 336 |

For the 336 survivors [sixteen.py](sixteen.py) adds the formal
completion labels and state, and runs [filter.cpp](filter.cpp) using
the [squared-cosine rules of 028](../active-rays/028-fifteen-active-rays.md#the-geometric-exclusion).
The second grid has denominator 2²³. As well as individual midpoint
tests, allow recursive bisection up to depth 34. Both closed halves
are always required to fail for a split to prove exclusion. The code
also uses the coordinatewise hull of surviving boxes after a sweep,
as in 028. An exhausted budget is inconclusive, so only exclusion
of both halves counts. Exactly one input survives.

## Why the remaining graph is enough

In the labels of the surviving context search, the required contexts
and extra edge on the active rays are

    pairs     (0,1) (2,3) (4,5) (6,7) (8,9)
    triples   (0,2,4) (0,6,10) (3,8,11) (10,11,12)
              (5,12,13) (9,13,14) (7,14,15)
    extra     (1,15).

Give the five pairs formal horizontal completions 16 through 20 in
the order displayed. The state label is 21. As in 028, labels for
horizontal directions need not denote distinct rays. Every admissible
placement of the active rays and state determines these directions.
There is no need to prove realizability or rigidity of this graph.

The checker adds each of the 93 missing orthogonalities between
active rays separately and tests by the depth-one rule of 028.
All 93 are impossible. Thus no extra edge can have been deleted in
this case. All eligible pairs spanning v are already listed, since
a triangle edge is ineligible and 1 already has partner 0.

## Colouring every possible placement

Set v to zero. Choose the active rays 0, 8, 12 and 14, and the
horizontal directions 17, 18 and 19. We may adjoin any missing
completions. This hits each of the seven triples and each of the
five completed pairs exactly once in the displayed graph.

For every chosen active x write h(x) for its common perpendicular
with v. It is the only horizontal direction forbidden by x.
The following 21 tests again use just depth one.

* For the three pairs of chosen horizontal directions add their
  mutual perpendicularity as a proposed edge. Each fails.
* For the twelve combinations of a chosen active ray and a chosen
  horizontal direction, propose an edge between them. Each fails.
* For the six pairs of chosen active rays x,y, propose h(x) ⟂ h(y).
  Use the existing completion label when available. Otherwise
  introduce a fresh label adjacent to x and v, and likewise for y.
  Each augmented graph fails.

Thus the chosen directions really are independent, and the horizontal
directions forced to zero contain no orthogonal pair. This works
even if some formal horizontal labels coincide. In particular any
completion forced to zero by a chosen active endpoint cannot coincide
with a chosen horizontal direction by the second test.

In the horizontal matching keep the chosen directions and complete
each remaining pair by choosing an endpoint that is not forbidden.
Assign zero to every remaining ray. As in 028, a base through v
is thereby hit, and a base avoiding v is an active triple or the
completion of an eligible pair. All are hit. This proves the theorem.

## Cross-check starting with complete graphs

The graph-first search of 028 also works on 16 active rays. Starting
with every graph and keeping every orthogonality avoids any dependence
on minimality of the extra edge set. From this directory use nauty's
geng, a C++17 compiler and Python 3.10 or later.

    g++ -O3 -march=native -std=c++17 ../active-rays/check.cpp -o /tmp/ks-g16
    set -o pipefail
    geng -c -f -d2 16 | /tmp/ks-g16 16 > /tmp/ks-graphs16
    python3 -B sixteen.py graphs /tmp/ks-graphs16

The 369,575,341 input graphs leave 128,875,255 after the triangle
test. There are 4,123,936,760 covering matchings and 11,735,666
geometry tests. Depth one leaves 412. The strict projection order
of [026f](../flat-winners/026f-no-36.md#geometry-at-a-root) on the
chosen pairs leaves 404. Here each pair spans the state, so if x
and y are different endpoints outside a common pair and y is
perpendicular to the mate of x, then p(v,y) < p(v,x). Equality
would force x = y by projecting v along the mate. The routine
`strict` removes sinks and rejects cycles of such inequalities.
The depth-34 test on the 404 leaves the same one graph up to a
state-preserving relabelling. The two starting enumerations are
independent. Both use the same last interval and extension tests.
