# A private replacement in the two-candidate experiment

**Theorem.** Take n distinct real rays in dimension three covered by
T required orthogonal triples. Impose at most one 1 per perpendicular
pair and exactly one per required triple. Assume uncolourability, and
that every ray belongs to one or two required bases. An extra pair is
a perpendicular pair in no required base. Suppose each ray in just one
base belongs to at least one extra pair, as holds for a ray-critical
system. Then the number E of extra pairs satisfies

| n | T = 12 | T = 13 | T = 14 |
|---:|---:|---:|---:|
| 29 | **E ≥ 24** | **E ≥ 19** | **E ≥ 13** |
| 30 | **E ≥ 26** | **E ≥ 21** | **E ≥ 15** |

The proof uses two spherical averages, a reflection, counting paths
of length two and the two-stars obstruction. No search of incidence
patterns, extra pairs or colourings is needed.

## 1. A graph inequality for every n and T

Call the rays in one base private and those in two centres. Make a
graph G with the bases as vertices and one edge per centre. Write
w = 3T−n and let d be degree in G. Define

    W = Σ_B binomial(d(B),2),
    L = Σ_{BC in G} (3−max(d(B),d(C))),
    o = number of simple odd cycles of G.

At a centre record the two counts of centre mates as a type ij with
i ≥ j. Thus the endpoints of its edge have degrees i+1, j+1.
Write cᵢⱼ for the number of these centres. At any ray let m count
its extra neighbours. Put

    p = number of private rays with m ≥ 1,
    H = Σ_private (m−2)₊,    M = Σ_centres m.

In this section and the next, **private rays with m = 0 are allowed**.
The useful inequality is

    416070 E + 299300 W + 65092 L + 27361 o
      ≥ 10⁷ + 116381 p + 116017 H + 10 c₀₀ + 5 c₁₀ + 9008 c₁₁.       (1)

This eliminates M. In [046](046-reflected-repairs.md), when private
rays with m = 1 are scarce, the winner estimate can be close to one.
The [candidate estimate](../threshold/045c-counting-shared-rays-once.md)
is strongest when M is small. A large M forces shortfalls in the
private degrees at fixed E, so an upper bound on M from the first
estimate and a lower bound from the second can be combined.

The main step is to keep the saving for private rays with m = 1
**inside the second estimate**. We use 10⁻⁷ units and the notation
A = 155524, R = 71000 and U⁺ from 046. Put p₁ = #{private m = 1}.
In addition to (2) of 046 we have

    25·10⁷ ≤ 25 (145450 (2E−M) − 2540 H − 48280 p₁)
              + Σ_centres [17 U⁺ + 8 (446582 m + 122963 (i+j))]
              + 25·48530 o.                                         (2)

To see (1) from these two inequalities, use

    p₁ = 2p + H − 2E + M,
    Σ_centres U⁺ ≤ A M + Q,
    Q = 311048 W + 79420 L − 13 c₀₀ − 7 c₁₀ − 10992 c₁₁.

The upper bound is the one in 046, equivalently (1) there with the
base counts regrouped. Thus

    10⁷ ≤ 453048 E − 142000 p − 200284 H + Q − 71000 M,
    25·10⁷ ≤ 9686500 E − 2414000 p − 1270500 H + 17 Q
               + 16·122963 W + 25·48530 o + 1373314 M.

Multiply by 1373314 and 71000 respectively, add, divide by 3148314
and round each coefficient upwards on the right. This gives (1).

## 2. Why both estimates can use the saving

### An orientation rule

Make a graph on the rays with the extra pairs and all pairs of
centres in a common required base. Orient every edge arbitrarily.
A sink is a vertex with no outgoing edge.

**In an uncolourable system some required base has no sink.** Indeed
the sinks are independent in this graph. If every base contains one,
select all centre sinks. In every base still uncovered select a
private sink. This is a colouring. The rule itself works for any
multiplicity if every ray in more than one base is called a centre.

Orient edges towards the stronger endpoint using absolute projection
on a uniform direction u. Ignore ties of measure zero. Let Pₓ be the
raw mass in 046, namely that x wins some base by strength and is
beaten by some blocker, a neighbour in the graph just defined.
Replace this by Pₓ′, the mass that x wins some base **without a
sink**. Then Pₓ′ ≤ Pₓ and Σ Pₓ′ ≥ 10⁷.

All savings from §2–3 of 046 remain valid. Indeed an available
private mate there is a sink, so x cannot contribute to Pₓ′ through
that base. We only deduct savings when x wins a unique base.
Here a private mate v with sole extra neighbour z suffices whenever
|u·v| > |u·z|, without any further threshold on z.

### The candidate cost

Let Cₓ be the expected charge in §3 of
[045c](../threshold/045c-counting-shared-rays-once.md), in the same
units. A candidate has projection in absolute value above 1/√3.
Each base has one or two candidates. The graph joining the two
candidates of each such base is made of paths and cycles. The Hall
argument of 045c on their parity choices and the odd-cycle mass of
[045b](../threshold/045b-odd-cycles.md) give

    8 Σ Cₓ ≥ 8·10⁷ − 25·48530 o.

At centres use Cₓ ≤ 446582 m + 122963 (i+j) as in 045c. At a private
ray put K(m) = 145450 m − 2540 (m−2)₊. We use the private bound
from 045b,

    17 Pₓ + 8 Cₓ ≤ 25 K(m).                                        (3)

Here the marks of 045b are exactly the m extra neighbours, with
each counted once. We will also use two direct bounds, for m ≥ 1,

    Cₓ ≤ 446582 m − 323600,
    Cₓ ≤ 122963 when m = 1, and then Cₓ ≤ 84500 if θ ≤ π/10.         (4)

Take any one extra neighbour with angle θ ∈ [0,π/4] from the nearer
mate. In (2) of [045](../threshold/045-two-averages.md) keep just
this neighbour in the intersection being subtracted. This gives

    2 Cₓ ≤ 10⁷ ( m h₀ − h(θ) − h(π/2−θ) ).

The functions here are those of 045. Since h is convex the sum
decreases to 2h(π/4). Use 10⁷ h(π/4) ≥ 323600 and the directed
values at π/4 and just above π/10 for the other bounds.

### Keeping the private saving

We need 25·48280 = 17R units of saving per private v with m = 1,
relative to (3) and the centre bounds. Since
17A + 8·122963 ≤ 25·145450, we may use the raw accounting of 046
whenever the only private rays paying for the saving have m = 1.
This includes the pairs and triples of such rays, and the transfers
from the two centre mates when v is alone. A private mate with m = 0
is automatically a sink, so that case follows too.

It remains to consider a base with a single private v of m = 1
and another private x with m ≥ 2. Use θ for the angle at v, and
write dᵥ = A−Pᵥ. For θ ≤ π/10 use Pᵥ ≤ 101100 by the increasing
single-blocker function of 046. By (4),

    17 Pᵥ + 8 Cᵥ ≤ 17·101100 + 8·84500 ≤ 25 (145450−48280).

For θ ≥ π/10 the reflection in 046 across the plane perpendicular to
x gives

    Pₓ′ ≤ (Pₓ + J₁)/2,             J₁ ≤ 2dᵥ + 16000,                 (5)

where J₁ counts directions with a = |u·x| ≥ b = |u·v| and
a ≥ c, the absolute projection on the third mate, satisfying

    a ≤ 1/√2,           a cos θ − c sin θ ≥ b.

Indeed when the last inequality fails, v is a sink in at least
one of the two reflected directions. This is the only change in the
reflection test. The numerical bound in (5) follows from §4 of
046 using the constant top 1/√2, doubled density, and just the
second branch of K(t) there as the additional lower threshold.
That branch solves a cos θ − c sin θ = b. Its concavity gives the
same trapezoid upper bound with no curvature correction. It suffices
to check 12 intervals of θ using monotonicity.

By (4), for m ≥ 2,

    25 K(m) − 8 Cₓ ≥ 17·159000.

Together with (3), this lower bound is at least 17 max(Pₓ,159000).
The saving after using Pₓ′ is therefore at least

    17 (max(Pₓ,159000) − (Pₓ+J₁)/2)
       ≥ 17 (159000−16000−2dᵥ)/2 ≥ 17 (R−dᵥ).

Since v already saves 17dᵥ, this completes (2). The directed checks
of (4) and (5) and the coefficient arithmetic are in
[mixture.py](mixture.py).

## 3. From the inequality to the table

Here p = n−w. The graph G is simple, subcubic and of girth at least
five by the common perpendicular property. On a triangle the three
shared rays would give the same base. A square would give two common
perpendiculars. We first record a small geometric fact to make the
degree count self-contained apart from the two-stars obstruction.

### Two impossible subgraphs

Every subgraph on v vertices and e edges satisfies

    4e² ≤ v Σ d² ≤ v²(v−1).                                        (6)

Indeed each vertex sees distinct neighbours and vertices at distance
two, and then use Cauchy. There is **no** subgraph with (v,e) equal
to (8,10) or (9,12). In either case removing any vertex of degree
below two would violate (6). Hence the degree counts are forced.

* For (8,10) there are four degree-three vertices and four degree-two
  vertices. The former induce a forest with two or three edges by
  counting their remaining slots. With three edges the forest is
  a tree and there is one edge between degree-two vertices. The other
  two degree-two vertices must each join two degree-three vertices at
  distance at least three in the tree. At most one pair is eligible,
  and repeating it gives a square. With two edges, each degree-two
  vertex must join a different pair of degree-three vertices, avoiding
  pairs at distance one or two. The two edges must be disjoint for
  four pairs to remain. The resulting graph has two disjoint edges
  joined by all four paths of length two between their endpoints.
  These edges represent two shared rays with a perfect matching of
  their four leaves in perpendicular pairs. This is the dilation
  obstruction of [020](../threefold/020-two-stars.md), also A in
  [022](../loose/022-flat-realizations.md).
* For (9,12) the six degree-three vertices induce exactly six edges
  by counting slots and (6). The three degree-two vertices each join
  a pair in this graph at distance at least three. The six-edge graph
  is a six-cycle or a five-cycle with a pendant edge. Indeed the
  graph contains a cycle, and (6) rules out six edges on five vertices.
  In the pendant case all three pairs would need its leaf, which
  has only two free slots. In the six-cycle case the three pairs are
  opposite vertices. Dropping one degree-two vertex gives (8,10).

### Odd cycles and degree counts

A connected component with cycle rank k = e−v+1 has at most
2^(k−1) odd cycles for k ≥ 1, since odd cycles belong to the odd
part of its binary cycle space. By (6), components with ranks at
least 2, 3, 4, 5 need at least 8, 10, 12, 14 edges respectively.
For each rank test one fewer edge in (6) using v ≤ e+1−k. The
right side divided by e² increases with e in this range. The
ten-edge rank-three case has v ≤ 8 and is impossible by the first
subgraph exclusion. A cyclic component costs at least five edges.
Thus o ≤ 1 for w = 6,7, o ≤ 2 for w = 9,10 and o ≤ 8 for w = 12,13,
including disconnected graphs.

Let a,b,c count the vertices of degree 1,2,3 in G. Set s = a+b.
Then

    2w = a+2b+3c,        W = 2w−s,        L ≤ s.

The last inequality follows by replacing the maximum in L by the
average. For each of the six rows test E one below the claim,
using the odd cycle bound, and drop H and the cᵢⱼ terms in (1).
The excess of the left over the right decreases with s if L = s.
At s = 6 for T = 12,13 or s = 5 for T = 14 it is already negative.

For the remaining s use c = (2w−a−2b)/3 and remove all leaves. The
result has b+c vertices and at least w−a edges. Apply (6) and
the two subgraph exclusions. Here is the full remaining arithmetic.
For an upper bound on L, let e₃ count edges induced by the c cubic
vertices. There are w−3c+e₃ edges between lower degrees. Only
edges between leaves contribute a second unit to L. Use (6) on
the cubic vertices, or e₃ ≤ c−1 for 1 ≤ c ≤ 4.

| n | T | E tested | (a,b,c) | L at most | Excess at most |
|---:|---:|---:|---|---:|---:|
| 29 | 12 | 23 | (2,3,2) | 3 | −74435 |
| 29 | 12 | 23 | (5,0,3) | 0 | −269711 |
| 30 | 12 | 25 | (1,4,1) | 3 | −73657 |
| 30 | 12 | 25 | (4,1,2) | 2 | −138749 |
| 29 | 13 | 18 | (2,3,4) | 2 | −47573 |
| 29 | 13 | 18 | (5,0,5) | 0 | −177757 |
| 30 | 13 | 20 | (1,4,3) | 2 | −46795 |
| 30 | 13 | 20 | (4,1,4) | 0 | −176979 |
| 29 | 14 | 12 | (0,4,6) | 1 | −676 |
| 29 | 14 | 12 | (3,1,7) | 0 | −65768 |
| 30 | 14 | 14 | (2,2,6) | 0 | −64990 |

Each excess is negative. This proves the claimed lower bounds.

## 4. Using the full estimates in a search

For ray-critical systems with the graph of bases known, keep M as an
integer between 0 and 2E. Let Q(r) = Σ Kᵢⱼ(r)cᵢⱼ, with the four
values of r and prices in 046. Use the private cost bounds as
lines meeting at m = 2. With K = 145450 and R′ = 48280 this gives

    10⁷ ≤ 2(A+t)E − 2tp + (r−t)M + Q(r)
                                    for t = −129284, 0, R,

    25·10⁷ ≤ 50(K+t)E − 50tp + 17 Q(r) + 16·122963 W + 25·48530 o
                  + [17(A+r) + 8·446582 − 25(K+t)] M
                                    for t = −2540, 0, R′.

Intersect the upper and lower bounds on M, using every r and t.
The integer lower bound on E improves over
[029b](../lower-extras/029b-unequal-bases.md) as follows.

| n | T | Patterns | Same | Gain 1 | Gain 2 | Gain 3 | Improved over 046 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 12 | 53 | 38 | 15 | 0 | 0 | 11 |
| 30 | 12 | 28 | 15 | 13 | 0 | 0 | 9 |
| 29 | 13 | 426 | 122 | 286 | 18 | 0 | 113 |
| 30 | 13 | 218 | 42 | 161 | 15 | 0 | 57 |
| 29 | 14 | 3480 | 0 | 1935 | 1531 | 14 | 784 |
| 30 | 14 | 1913 | 0 | 998 | 907 | 8 | 407 |

As in 046 these comparisons count all incidence patterns before
other tests, including geometrically impossible ones. Run
`python3 -B mixture.py` for the theorem and `python3 -B joint.py`
for this optional comparison with the graph generator.
