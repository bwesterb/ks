# Counting shared candidates and both mates of a private replacement

**Result.** The parity argument of [045c](../threshold/045c-counting-shared-rays-once.md)
extends to arbitrary multiplicities. At a ray in at least three bases,
the expected candidate cost is at most 446582 per extra neighbour
and per shared mate, independently of how many other mates it has.
The two averages can also use the sharper reflection savings below.
The [size bounds in 046g](046g-extra-pairs-with-high-rays.md) use
only counts of types of shared rays.

Take finitely many distinct real rays in dimension three covered by
listed bases. Impose exactly one 1 in every listed base and at most
one per perpendicular pair. An extra pair is perpendicular and belongs
to no listed base. At a ray let

* r count incident bases and m extra neighbours,
* z count shared mates in all incident bases and j the largest
  number of shared mates in **one** of these bases.

A ray is private for r = 1, ordinary shared for r = 2 and high
for r ≥ 3. In a base B let q(B) count its shared rays.
All probabilities use units of 10⁻⁷.

## 1. Two inequalities

Assume uncolourability. For the savings table also assume m ≥ 1
at private rays and at shared rays with z ≤ 1. Both conditions
follow from ray criticality. If a private ray with no extra neighbour
is deleted, it can always be restored. At a shared ray with no extra
neighbour and only private mates, delete that ray, then restore it
at 1 with all mates set to 0. With exactly one shared mate, delete
the private ray in the base with that mate. If both remaining rays
are 0, select the shared ray being tested and put all its private
mates at 0. Otherwise restore the deleted ray at 0.

Write E for the number of extra pairs, M = Σ_shared m,
d = 2E−M, H = Σ_private (m−2)₊ and o for the number of
simple cycles of the base-ray incidence graph visiting an odd number
of bases, counted without orientations or starting points. Put

    A = 155524,    K = 145450,
    F = 122963 Σ_{r=2} z + 446582 Σ_{r≥3} z.

Let U be the shared cost of §2. Use the two savings D,D′
of §3 at every base, counting private rays with m = 1 there. Then

    10⁷ ≤ A d − 129284 H + Σ_shared U − Σ_B D,                      (1)
    25·10⁷ ≤ 25 K d − 63500 H + 17 Σ_shared U
               + 8 (446582 M + F) + 25·48530 o − 17 Σ_B D′.          (2)

The saving in either sum before multiplication by 17 is at least

    71000 p₁ − 35500 t,                                             (3)

where p₁ counts private rays with m = 1 and t counts high-ray
occurrences in bases with two shared rays. This follows row by row.
One may restrict t to such bases whose private ray has m = 1.

## 2. Upper costs for raw winners

Take a uniform direction u and orient extra pairs and pairs of
shared mates towards greater strength |u·x|. Ignore ties.
A sink has no stronger neighbour in this graph. If every base
contained a sink, we could select all shared sinks and a private
sink in each unmet base. Thus some base has no sink. As in
[046b](046b-sinks-and-candidates.md), let P′ₓ count directions
where x wins some sinkless base. These masses sum to at least
10⁷. Each is bounded by the raw mass Pₓ of winning some base
and losing to some blocker, meaning a neighbour in the oriented graph.

For winning a specified base and losing to any of k perpendicular
blockers use

    V(k) = min(404402, A min(k,2) + 26240 (k−2)₊).

The linear pieces are [011](../twelve-bases/011-bowtie-bound.md).
The cap follows by subtracting the event of strength above
1/√2 from the event of winning, of probability 1/3.
Private rays use V(m). For a shared ray put k = m+z and use
the circle cost of [019](../four-bases/019-no-four.md), rounded up,

    C(r,k) = ceil(10⁷ ((2r+k)G(2r/(2r+k)) − 2rG(1))/2),
    G(u) = 4 asin(sin(πu/4)/√2)/π.

At r = 2 the code ab gives the two shared-mate counts,
larger first, so a = j and a+b = z. Use the table below for U.
The first three rows are [046](046-reflected-repairs.md),
also using the circle bound for large k.

| Code | m = 0 | m = 1 | m = 2 | m = 3 | Later |
|---|---:|---:|---:|---:|---:|
| 00 | — | 234938 | 469875 | 562925 | min(kA,C(2,k)) |
| 10 | — | 382500 | 545985 | min(kA,C(2,k)) | same |
| 11 | 2A | 535000 | min(kA,C(2,k)) | same | same |
| 20, 21, 22 | 2A+V(k−2) | same | same | same | same |

In the last row, losing to a mate in the wholly shared base requires
winning the other base and costs at most 2A. The remaining events
win the wholly shared base and lose to one of k−2 blockers.

At r ≥ 3 use the minimum of the applicable costs

    C(r,k),
    ceil((m C(r,2) + z C(r−1,2))/2),
    C(r−1,2) + V(k−2)                       if j=2.                  (4)

For the middle cost consider a single blocker. In the circle
calculation the angle is taken modulo π in units of π/2. At height
G′(u) the blocker covers an arc of length u. The winning set
has period one and length at most r(1−u) per period. The blocked
arc fits in one period. Thus we integrate the minimum of u
and r(1−u), giving half the two-blocker circle bound. For a
shared mate we can omit its own base, leaving r−1 winning bases.
The last cost follows by the same wholly shared base argument as in
the last row of the table, with r−1 other bases now.

## 3. Savings by base

Use hi in a code for a high ray. The columns count private rays
with m = 1. Each entry is (D,D′) for (1) and (2) respectively. With
no such private rays use (0,0).

| Shared codes in this base | One | Two | Three |
|---|---:|---:|---:|
| none | (187901,120221) | (215703,218050) | (233285,234809) |
| 00 | (114641,103767) | (162482,196246) | |
| 10 | (145865,133206) | (178553,239143) | |
| 20 | (187901,155626) | (215703,279084) | |
| hi | (114641,80389) | (142382,156539) | |
| 10,10 | (71451,71959) | | |
| 10,11 | (89991,113995) | | |
| 10,21 | (114641,155626) | | |
| 10,hi | (35725,36233) | | |
| 11,11 | (132027,156031) | | |
| 11,21 | (144353,185339) | | |
| 11,hi | (77761,78269) | | |
| 21,21 | (187901,228887) | | |
| 21,hi | (114641,155626) | | |
| hi,hi | (0,508) | | |

**One improvement used in 046g.** If the two high rays in the last
row both have r = 3, m = 0 and three incident bases with q = 2,
one may use D = 54000. See §5.

Before proving the table we give the candidate estimate needed
for the second column of each pair.

## 4. Parity choices when a candidate can branch

As in 045c take all rays of strength above 1/√3 as candidates.
A base has one or two. Make a graph on candidate rays, joining
the two in each base with two and marking the sole candidate
in any base with only one. A candidate is marked exactly when its
degree in this graph is less than r. For a candidate let e count
its extra neighbours which are also candidates. Charge it

* e/2 if shared or marked,
* (e−1)₊/2 if private and unmarked.

An ordinary shared candidate pays a further 1/2 if marked and
joined to another shared candidate. A high candidate pays a further
s/2, where s counts its neighbours in the candidate graph that
are shared. We claim the sum is at least 1 whenever the graph is
bipartite. Here we use ordinary probability units.

Each component must select one of its parity classes. This
convention allows a component on a single vertex, with one class
empty. Add a unit clause to force the class of each marked vertex.
Forbid choosing both endpoints of any extra pair by a clause,
discarding tautologies. Two endpoints in one class give a unit
clause. The clauses are unsatisfiable, since otherwise the chosen
candidates give a colouring. Take an inclusion-minimal unsatisfiable
subcollection.

### Two facts about the minimal subcollection

There are more clauses than variables used. Otherwise take a
smallest nonempty set X of variables incident with at most |X|
clauses. Those incident clauses can be matched into X. Indeed, for
a subfamily having neighbours Y properly contained in X, there
are more than |X−Y| clauses meeting X−Y, all outside the subfamily.
This gives Hall's condition. Assign the matched variables to satisfy
all clauses meeting X and use minimality for the rest, a contradiction.

Each literal occurs at most twice, counting a unit as two copies
of the literal. To see this, give a clause (a or b) the implications
¬a → b and ¬b → a. Some complementary literals are mutually
reachable. Otherwise order the strongly connected components
topologically and make a literal true if its component comes later
than that of its complement. The paired implications ensure a
satisfying assignment.

Choose paths both ways between the contradictory literals. Together
they must use every clause by minimality. Thus a literal of every
variable is in this strongly connected component, and both are there
by reversal and complementation of implications. Now take **any**
literal a and simple paths both ways between a and ¬a. Again every
clause occurs. A clause containing a supplies only arrows leaving
¬a or entering a. Hence it must occur as the first or last step of
the path from ¬a to a. A unit containing a already makes every
other clause containing a redundant. This proves the incidence bound.

### Accounting for the private leaves

If opposite marks force different classes in a component, they are
shared and have shared neighbours on the path between them.
Their two half charges suffice. Otherwise call a component forced
if its marking clause is retained, and free if used but unforced.
A forced component has just one marking clause in the subcollection,
and every retained extra-pair incidence there is at a vertex in the
selected class. An incidence in the other class would be redundant.
Let b count free components and f forced components. The number
of retained extra pairs is at least b+1 by subtracting f marking
clauses from the clause bound.

For each component, start with half the number of these extra-pair
incidences in it. The basic charges lose at most a half per unmarked
private leaf involved. Such a leaf has degree one. There can be at
most two involved in each class by the literal bound. We can afford
two losses in a free component and none in a forced component.
We check that the further charges cover any excess.

* With no high vertex the component is a path or a cycle. Two leaves
  suffice for a free component. In a forced nontrivial path a marked
  endpoint is shared and at most one private leaf remains. If this
  leaf is selected, the marked end has a shared neighbour.
* With at least two high vertices, each has a shared neighbour along
  a path to another. The two half charges cover the excess, at most
  two halves in either kind of component.
* With one high vertex x, two shared neighbours of x again suffice.
  If x has none, all private leaves in this component are in one
  class. In the forced case x itself is marked and no leaf is selected.
  With just one shared neighbour, all but at most one private leaf
  are adjacent to x, hence in one class. For a free component,
  at most three leaves matter and x covers the extra half. For a
  forced component marked at x, at most the one more distant leaf
  can be selected. A mark elsewhere must be a shared endpoint
  with a shared neighbour towards x, giving the second half.

Summing gives at least (b+1)−b = 1 as claimed.

### Expectations

An odd candidate cycle uses distinct rays and bases, giving a
cycle counted in o. By [045b](../threshold/045b-odd-cycles.md)
the probability of any specified cycle being all candidates is at
most (3√2−4)/16. Thus the expected charges Cₓ in units of 10⁻⁷ satisfy

    8 Σ Cₓ ≥ 8·10⁷ − 25·48530 o.

A perpendicular pair are both candidates with probability
(2−√3)/3, so half a charge costs at most 446582. At an ordinary
shared candidate the additional half charge also requires that
neither mate in the other base be a candidate. The single-mark
calculation of 045c bounds it by 122963 per shared mate. Hence

    Σ_shared Cₓ ≤ 446582 M + F.

At a private ray these charges are exactly those of 046b. The
calculation there uses only the one incident base and the extra
neighbours. In particular

    17 Pₓ + 8 Cₓ ≤ 25 [K m − 2540(m−2)₊],
    Cₓ ≤ 446582 m − 323600.

These prove (1) and (2) before the savings. They also show that for
a private ray with m ≥ 2

    (25 [K m − 2540(m−2)₊] − 8 Cₓ)/17 ≥ max(Pₓ,159764).               (5)

The last constant follows at m = 2 and the lower bound is
nondecreasing in m.

## 5. Two ways to reflect at the same private ray

Let v be a private ray with m = 1 and sole blocker z. In its base
{v,x,w}, let θ ∈ [0,π/4] be the angle from z to the nearer of x,w.
Use the single-blocker formula of 046,

    L(θ) = Pᵥ = 10⁷ [f(θ)+f(π/2−θ)−f(π/2)],
    f(t) = 2 asin(sin(t/2)/√2)/π,       dᵥ = A−L(θ).

The raw saving at v before any reflection is dᵥ. For (2) use

    dᵥ + [25K − 17A − 8 c(θ)]/17,

where c is the candidate upper bound from 046b, increasing to
at most 122963. With h as in [045](../threshold/045-two-averages.md),

    c(θ) = 10⁷ [h₀ − h(θ) − h(π/2−θ)]/2.

Suppose x wins this base alone and loses to some blocker. Set
a,b,c to the strengths of x,v,w respectively, so a ≥ b,c and
a ≤ 1/√2. Reflect u in the plane perpendicular to x. The winning
and losing conditions at x are unchanged. If the smaller strength
of z in the two directions is below b, then v is a sink in at
least one, saving half this mass at x. Bound the bad directions
where the smaller strength is at least b as follows.

* **Near**, x is nearer to z. We require a cos θ − c sin θ ≥ b.
  Call the bad mass bound from (5) of 046b Jₙ.
* **Far**, w is nearer to z. We require |a sin θ − c cos θ| ≥ b.
  The positive branch is negligible, since
  a sin θ ≤ √(b²+c²) cos θ ≤ b+c cos θ.
  The negative branch requires b ≤ c(cos θ−sin θ) by a ≥ c.
  Use this necessary condition to obtain the upper bound J_f.

For a specified single blocker beating x, replace J on either side
by j = min(J/2, J_old). Here J_old is the one-blocker upper bound
from §4 of 046. Indeed its bad event contains both actual bad events
since |a sin θ − c cos θ| ≤ a cos θ − c sin θ. The half bound
holds because, with a,b,c fixed, a blocker perpendicular to x can
beat it for at most one relative sign of the b,c projections.
The smaller projection is at most max(b,c). Both necessary
conditions above depend only on a,b,c.

### Savings at the winner x offered by v

All savings below are given before the factor 17 for (2).
For a private x of m = 1 take

    [L(θₓ) − j]₊/2.

Here θₓ is x's own angle, whereas j uses v's angle and the side
of x. For a private x of m ≥ 2 take

    [2A − J]₊/2 for (1),           [159764 − J]₊/2 for (2).

Indeed the reduction from the raw mass is at least [Pₓ−J]₊/2.
Substitute the upper price V(m) or (5), using that the remaining
charge is nondecreasing in Pₓ. Both prices are at least the
constants displayed in the respective expressions.

For ordinary shared x use the following lower bounds on the saving.
In this table J and j are evaluated on the correct side at v.

| q(B) | Code of x | Twice the saving |
|---:|---|---|
| 1 | 00 | [min(79414−j,158827−J)]₊ |
| 1 | 10 | [226976−J]₊ |
| 1 | 20 | [2A−J]₊ |
| 2 | 10 | [min(71452−j,208697−J)]₊ |
| 2 | 11 | [min(A−j,223952−J)]₊ |
| 2 | 21 | [2A−J]₊ |

To check this, at most V(m+q(B)−1) of Pₓ can occur on winning
the opposite base, since only the extra neighbours and shared
mates in B can beat x then. Subtract this and J from Pₓ, take
the positive part and halve. Use j when only one blocker could
beat x on winning B. If there are several offers in B, take
the largest saving. Savings in the two bases of x use disjoint
unique wins. Subtracting these at most two positive parts divided
by two leaves a nondecreasing function of Pₓ, so we may substitute
U from §2 throughout.

The entries follow by subtracting V from U. For example, at
q(B) = 2 and code 10 the difference is 382500−2A = 71452 with
one possible blocker when m = 1, and 545985−337288 = 208697
when m = 2. At k ≥ 5 the large-k entries of §2 are at least
662112 by monotonicity of the circle cost and V ≤ 404402.
At k = 4 their price is 622096. For codes 20,21 the difference
is exactly 2A.

High rays need give nothing for the table in §3. For its stated
improvement take a high x of the specified form. Here U = 704812.
When x wins at least one of the other two bases its raw event costs
at most 535000. Indeed treat the shared mate in B as a single extra
blocker, leaving code 11 on those two bases. This bound from 046
depends only on the indicated local blockers. Use a third of the
positive part instead of half since three disjoint unique wins
are possible at x. The same monotonicity argument applies. Thus
each high ray can give

    [169812−Jₙ]₊/3

on **either** side, since the near bad condition contains the actual
far one. If θ ≤ π/10 then dᵥ ≥ 54424 by 046b. Otherwise
Jₙ ≤ 2dᵥ + 16000 by (5) there. Adding the two offers to dᵥ gives
at least 54000 in both ranges.

### Directed arithmetic

The [checker](pressure.py) uses 128 equal θ intervals. In each, take
the increasing L and c at the right endpoint, and the decreasing
bad bounds at the left endpoint. When v both offers and receives a
saving the expression involving its own L is still nonincreasing
in L, since the reduction at v has slope at most 1/2.

For Jₙ and J_old reuse the directed 046b and 046 integrals. For
J_f use their folded azimuth t, with b,c proportional to cos t,sin t.
The range for a is from

    max(H(cos t),H(sin t)) to 1/√2,        H(y) = y/√(1+y²).

Integrate its length with density 2/π on the same grid of width
π/320, keeping a whole cell whenever its right endpoint might
satisfy cos t ≤ sin t(cos θ−sin θ). The trapezoid gives an upper
bound since the lower endpoint is concave on either side of π/4.

For one private ray with m = 1 check both assignments of sides
to its mates. For two, check both angle intervals independently
and the four assignments of sides. Each takes the other's offer
and the third ray takes the better offer. For three, at each ray
use the mean of the other two offers and drop the positive parts.
This gives a total addition to the three initial savings of

    Σ_v [ L(θᵥ)/2 − (jₙ(θᵥ)+j_f(θᵥ))/4 ].

The minimum can be checked one angle at a time. This proves §3
and completes (1) and (2). Run `python3 -B pressure.py` from this
folder. It uses standard Python with the directed arithmetic from
046 and 046b.
