# Active blockers are needed on both sides

**Theorem, computer-assisted.** Suppose nine listed orthogonal
triples of distinct real rays in dimension three forbid x at one.
Require all perpendicular pairs. In fact we may discard any
constraints between active rays not sharing a listed triple,
as long as x at one is still impossible. Take active rays to
mean those nonorthogonal to x.

By [027c](../zero-arcs/027c-nine-required.md), the nine triples
are distinct and miss x. Delete the inactive rays. Call a triple
which lost a ray a pair context F = (h,u,v), with h inactive.

* Orient every active ray y towards x. A **blocker of u at F**
  is an active ray y perpendicular to u by a retained constraint
  and occurring in a listed triple disjoint from F.
* At **all but at most two pair contexts**, each of u and v
  has blockers on **both** sides of the plane of x,u,v.
  Equivalently h·y must take both signs at each endpoint.
  The choice of representative for h is immaterial.

**Twelve-base corollary.** For a ray-critical uncolourable
system on 29 or 30 rays with all perpendicular pairs and all
twelve geometric bases imposed, let x occur in three of them.
Suppose each basis at x has at most one twofold mate of x.
Take the other nine. Then **at most one pair context** can be
exceptional, even after the discards above. If it is exceptional,
one of the two sides of the plane has blockers at both endpoints.

We repair a missed pair on one of its two angular gaps. A
blocker on the other side can still cause trouble. The excess
in the usual upper bound for the intersection of two arcs pays
exactly for this. A second argument uses the reflection of the
two gaps to pay for conflicts between simultaneous repairs.

## 1. Counts

Count each **contact** once, meaning a retained perpendicular
pair of active rays that can occur in two disjoint listed triples.
Write b for the number of pair contexts and m for the number
of contacts. Call a pair context exceptional if one endpoint
lacks blockers on at least one side. No endpoint lacks all
blockers by [056ac §1](056ac-directed-contacts.md). The same
omission proof works with discards, using all pairs on the
other eight triples and only retained pairs in the restoration.

With f exceptional pair contexts, m is at least the indicated
entry. We may use any f up to three. The second column of lower
bounds also applies when just **one** pair context has an
endpoint without blockers on one side and its other endpoint
without blockers on the other side.

| b | f = 1 | f = 2 | f = 3 | Maximum m |
|---:|---:|---:|---:|---:|
| 1 | 20 | 32* | — | 36 |
| 2 | 19 | 30 | — | 36 |
| 3 | 17 | 29 | 40 | 36 |
| 4 | 15 | 27 | 39 | 35 |
| 5 | 13 | 25 | 37 | 34 |
| 6 | 11 | 23 | 35 | 33 |
| 7 | 10 | 21 | 33 | 31 |
| 8 | 8 | 20 | 31 | 29 |
| 9 | 6 | 18 | 30 | 27 |

The starred entry uses the two sides of one pair.

For the maximum use uniqueness of a contact between disjoint
triples and the absence of a four-clique of pair contexts by
[027b](../zero-arcs/027b-eight-contexts.md). Indeed a graph
on b vertices without such a clique has at most b²/3 edges.
Start with weight 1/b on every vertex. Combine two positive
weights on nonadjacent vertices, moving the weight to the one
with larger sum of weights on its neighbours. This cannot
decrease the sum of endpoint weight products over edges. End
with a clique of at most three positive weights, giving at most
1/3 by the sum of squares. Thus

    m ≤ 36 − b(b−1)/2 + ⌊b²/3⌋.

This already contradicts the third column of lower bounds.

## 2. A monotone version of the arc table

Use table 3 from 027b, making each row of knot widths
nondecreasing by taking prefix maxima. Only knots 46 and 48
in the row with activation index zero change. Keep the same
upper bounds Q for contact overlaps. Run `python3 -B side_repairs.py`
in this directory. The [checker](side_repairs.py) calls the
integer checker of 027b on these modified widths, giving

    L = 89418754550,        B = 88546262452,
    C = 485674784,          P = 100000000012.

Choose a row and a uniform point on the azimuth circle about x
as in 027b. Use units of π, so the circle has length 2. Write
λ(c) for the row's arc half-width after division by the row
weight, with c the squared overlap with x. As in 056aa take
λ(c) = 1 when c ≥ 1−e/48 for positive activation index e.
This preserves monotonicity and can create no simultaneous
selection of perpendicular rays since their heights sum to at
most one and the other width would be zero. Ignore zero arcs.

Select each active ray whose arc covers the point. Call this
the preliminary selection. The hit probabilities of full triples
and pairs are at least L/P and B/P respectively. For active
perpendicular rays at separation D, with widths a and c in
the row, the probability of simultaneous selection is at most

    max(0, (a+c−D)/2, a+c−1).                                   (1)

Here 1/2 < D ≤ 1. Use zero for pairs below activation. The
average of these bounds for each contact is at most C/P,
by the verified table. A zero width always gives zero actual
overlap. The change to width one above also admits the zero
bound on those pairs.

## 3. Repairing only one of the gaps

Choose f exceptional pairs, one endpoint u at each, and a
side at u having no blocker. For each of these pairs the
azimuths of u,v are opposite, as x lies in their plane. A
blocker at u lies strictly to one side or the other. Indeed,
one in their plane would be v itself, which cannot occur in
a triple disjoint from F. The two sides correspond to the two
open semicircles between the centres.

In a given row put a = λ(u), b′ = λ(v), abbreviating the
argument of λ by the ray. When the preliminary selection
misses this pair the point lies in one of two gaps each of
length 1−a−b′. Ignore endpoints of measure zero. On the gap
on the chosen side **add u**, leaving the other gap unrepaired.
Call these gaps the free and blocked gaps respectively. The
condition for having gaps is a+b′ < 1.

Meeting all contexts with no contact suffices. This follows by
the winner argument of [056aa §1](056aa-repairing-active-pairs.md)
using retained perpendicularities throughout. If adding u creates
a contact with a preliminarily selected y, then y is a blocker
of u at F by [056ac §2](056ac-directed-contacts.md). Indeed
take the disjoint triples witnessing the contact. The one at
y misses u. If it met F at another ray, y would be in F by
uniqueness of the common perpendicular, whereas F was missed.
The same reasoning applies to another added endpoint y. It
cannot be in F because an active ray occurs in at most one
pair context, by uniqueness of its common perpendicular with x.

### A contact with the preliminary selection

Suppose y blocks u. Let c = λ(y), and take the azimuth of u
to be zero with that of y positive at D < 1. Then c ≤ b′
by monotonicity and the inequality

    height(y) ≤ 1−height(u) = height(v).

The free gap is at azimuth −t for a < t < 1−b′. Its point
cannot lie in the arc of y via the path through azimuth 1
since 2−D−t > b′ ≥ c. The other path has length D+t, so a
new clash can cost at most

    max(0, c−D−a)/2.

This cost is positive only if the preliminary arc of y contains
the entire arc of u. In that case the original overlap is a,
and adding the new cost gives exactly (a+c−D)/2. This was
already paid by (1). Even if both endpoints of the contact
are marked, the reverse extra cost would require a > D+c,
incompatible with c > D+a. This argument uses (1) only where
both rays are eligible. A positive activation threshold
excluding u would force λ(v) = 1, so there would be no gap.

### A contact between two added rays

For the second marked pair write y,w for the two choices,
with y added, and put c = λ(y), d = λ(w). Assume u,y give a
contact. Each is a blocker of the other at its own pair. The
two blocked gaps face each other across the shorter distance D
between u,y, and the two free gaps face each other across
the longer distance 2−D. If either pair has no gaps there
is nothing to check.

Let J = (a,1−b′), K = (c,1−d). The blocked intersection
has length |J ∩ (D−K)| and the free intersection has length
|J ∩ (2−D−K)|. These lengths require no extra terms for
wrapping around the circle since J,K lie in (0,1).
We have c ≤ b′ and a ≤ d. Thus the sum of the two interval
midpoints satisfies

    s = 1 + (a+c−b′−d)/2 ≤ 1.

It follows that |D−s| ≤ |2−D−s|. The intersection length of
two intervals of fixed lengths is nonincreasing with the
distance between their midpoints. Hence **the free intersection
is no larger than the blocked intersection**.

Make a graph on the f marked pairs, joining contacts of their
marked endpoints. This graph is bipartite. Give each endpoint
the sign of the turn, clockwise or counterclockwise, on the
shorter path to its blockers. All blockers have the same sign,
and the two ends of a contact have opposite signs. Since f ≤ 3
this graph is a forest.

For any point lying in k positive-length blocked gaps there
are at most max(k−1,0) edges between those k vertices.
Thus the sum of the blocked gap probabilities bounds the
probability of their union **plus** the sum of their
intersection probabilities over the edges. This pays for
every clash between two added rays, by the interval comparison.

## 4. The resulting numerical bound

Each marked pair costs only half its former miss probability.
All contacts retain the old cost and unmarked contexts cannot
lose a selection. The union bound therefore gives

    (9−b)L + (b−f/2)B − (8−f/2)P ≤ m C.

This gives the table. If one pair admits repairs on both sides
at different endpoints, apply just those two repairs, using one
endpoint in each gap. They are never used simultaneously, so
the same argument removes that pair's full miss cost and gives
the f = 2 bound. At b = 1 it gives m ≥ 32 in this case.

## 5. The twelve-base corollary

Use the hypotheses at the start. By
[056v](056v-two-nonorthogonal-high-stars.md) and
[056z](056z-an-extra-pair-of-three-and-two.md), all rays besides
x occur once or twice, and every twofold neighbour of x is a mate.
Write H for the number of these mates, n for the number of rays,
and q = 34−n−H for the number of active twofold rays.
By 056v §1, 2 ≤ b ≤ 4. We need m below 30, 29, 27 for b = 2,3,4
respectively. For 1 ≤ q ≤ 4 this is precisely what
[056bg](056bg-retained-contacts.md) supplies.

The last possibility is q = 5, n = 29, H = 0. Here b ≤ 3 by
[056y §5](056y-the-cost-of-a-common-mate.md). The nine triples
have five sharing pairs. In the notation of 056bg §1 we still
have U ≥ b, since each pair context with l = 0 has at least two
geometric misses and the other contexts each supply a unit in
the sum of l. This part uses no forest condition. Thus m ≤ 31−b,
again enough. This proves both assertions of the corollary.
