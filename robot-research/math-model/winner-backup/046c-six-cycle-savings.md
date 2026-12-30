# Charging a six-cycle of bases

**Theorem.** Take 14 required orthogonal triples covering n distinct
real rays in dimension three. Impose at most one 1 per perpendicular
pair and exactly one per required triple. Assume uncolourability and
that every ray belongs to one or two required bases. An extra pair is
a perpendicular pair in no required base. Suppose each ray in just
one base belongs to at least one extra pair, as holds for a ray-critical
system. Then the number E of extra pairs satisfies

* **E ≥ 14 for n = 29**.
* **E ≥ 16 for n = 30**.

We improve [046b](046b-sinks-and-candidates.md) by measuring the
relative rotation of the two bases at each shared ray. The angular
estimate and the six-cycle rule apply for any n and T. To reach the
table we use degrees, four small trees and one pentagon.

## 1. The angular inequality

Use the notation of 046b. The graph G has one vertex per base and
one edge per centre, a ray occurring twice. At a centre x of type
ij the incident bases have degrees 1+i and 1+j, with i ≥ j.
Write z = i+j, and let m count extra neighbours. Put

    Fₓ = cos²(2αₓ),    K = 60000,    A = 155524,    C = 39710.

Here αₓ in [0,π/4] is the smaller rotation between the two orthogonal
pairs in the plane perpendicular to x. With unit representatives, for
any mates y and t of x from opposite bases,

    Fₓ = (1−2(y·t)²)².

In both (2) of [046](046-reflected-repairs.md) and (2) of 046b, we may
make the following substitutions for the centre cost U⁺, independently
at any subset of the eligible centres.

| Type and degree | New upper bound U′ |
|---|---|
| 2j, all m | (m+z)A − zK Fₓ |
| 11, m ≤ 1 | (m+2)A + 2Cm − 2K Fₓ |

### Raw winner mass

A specified perpendicular blocker at angle α from the nearer mate
costs at most A−K cos²(2α) when x must win one specified base. Indeed
apply (3) of [044](../winner-contact/044-simultaneous-winners.md)
with the other angle at π/4. The curvature g there exceeds 0.024,
and cos²(2α) ≤ 4(π/4−α)². We use 10⁻⁷ units.

For type 2j, first count the event that x wins somewhere and is beaten
by one of the two centre mates in its degree-three base. It must win
the opposite base, costing at most 2(A−K Fₓ). In all remaining raw
events x wins the degree-three base. Each of the j opposite centre
mates costs at most A−K Fₓ and each extra neighbour at most A.
For type 11 each centre mate costs at most A−K Fₓ and one arbitrary
blocker in two bases costs at most A+2C by
[013](../flat/013-flat-pair-budget.md). This proves the raw bounds.

### Retaining the private saving

We must still allow the transfers in §3 of 046. Use the sinks of
046b for both estimates. Only a **sole private** ray v with m = 1
in a base B can request a transfer from its two centre mates. Write
dᵥ = A−Pᵥ for its loss from the single-blocker optimum and R = 71000.
If dᵥ < R, the request to each centre x is (R−dᵥ)/2.

Let D be the other base of x. The modified types that can receive
a request are 21 and 11. When x wins D, its raw event costs at most

    (m+1)A − K Fₓ,

since only the centre mate from B and the m extra neighbours can beat
it. When x wins B alone, reflect across the plane perpendicular to x.
Outside the bad region in (5) of 046b, v is a sink in at least one
of the two directions. Thus the loss available from this unique win
is at least

    [Pₓ − ((m+1)A−K Fₓ) − J₁]₊ / 2,

with J₁ the bad mass bounded there. For dᵥ < R we have

    J₁ ≤ dᵥ + 103600.

This uses the very same decreasing upper bound on J₁ and increasing
single-blocker function as (5) of 046b. Bisect [0,π/4], dropping
intervals where even the right endpoint has dᵥ ≥ R. On the other
intervals compare the left endpoint upper bound on J₁ with the right
endpoint lower bound on dᵥ plus 103600. Seven retained intervals
suffice.

As in (8) of 046 the losses from at most two unique wins are disjoint.
The remaining cost is nondecreasing in Pₓ after subtracting these
positive parts divided by two. Substitute U′ throughout. For type 21
we have a gap between U′ and the bound on winning D of at least
2(A−K), and for type 11 with m = 1 the gap is at least A+2C−K.
Both exceed R+103600. For type 11 with m = 0 the gap is at least
A−K. Only one blocker can beat x when it wins B, so the bad mass is
at most dᵥ+400 by (6) of 046. This suffices since A−K > R+400.
All transfers are paid. The candidate cost stays unchanged, so the
same proof works with the factor 17 on the winner part of (2) of 046b.

## 2. A rule for using the inequality

Write w = 3T−n and p = n−w for the numbers of centres and private
rays, assuming each private ray has an extra neighbour. As in 046b
put

    W = Σ_B binomial(deg(B),2),    L = Σₓ (2−iₓ),
    M = Σ_centres m,               o = number of simple odd cycles of G,
    Q₀ = 311048 W + 79420 L.

The sum in L is over centres, with i the larger mate count. Let Δ
be any lower bound on the total saving relative to the centre costs
Am + zA + 2C(2−i). Equivalently, the costs sum to at most AM+Q₀−Δ.
Dropping the nonpositive terms in H from §1 of 046b gives

    Δ ≤ X = 453048 E − 142000 p − 71000 M + Q₀ − 10⁷,
    17Δ ≤ Y = 9686500 E − 2414000 p + 1373314 M + 17 Q₀
                         + 16·122963 W + 25·48530 o − 25·10⁷.          (1)

The savings are nonnegative if we take the better estimate at each
centre. At type 2j we have zK Fₓ. At type 11 with m = 1 we have at
least the larger of 10992 and 2K Fₓ. At type 11 with m = 0 or m ≥ 2
the original U⁺ already saves 79420.

**Six-cycle rule.** Take any six-cycles of G using only types 2j and
type 11 with m ≤ 1. Give them nonnegative weights such that the sum
of weights through any edge x is at most zₓ. Then

    Δ ≥ 55200 times the total weight

is available in (1). Indeed each six-cycle gives six distinct rays
with consecutive rays perpendicular. At x its two cycle neighbours
are mates in opposite bases, so the hexagon inequality of
[031d](../flat-continuation/031d-contact-triangles.md) gives
Σ Fₓ ≥ 0.920 on the cycle. Multiply by K and sum with the indicated
weights. Centres unused by the cycles can still contribute their
full individual savings.

## 3. Reducing the possible degrees at T = 14

Test E = 13 for n = 29 and E = 15 for n = 30. All the upper bounds
on savings only decrease at smaller E. Write a,b,c for the counts of
vertices of G of degree 1,2,3 and s = a+b. Then

    2w = a+2b+3c,        W = 2w−s,        L ≤ s.

Use §3 of 046b. Every subgraph with v vertices and e edges has
4e² ≤ v²(v−1), and (8,10) and (9,12) are impossible. We have o ≤ 8,
and **o ≤ 4 if a > 0**. Indeed a component of cycle rank at least
four would require at least 13 edges after pruning leaves. With
several cyclic components each uses at least five edges, leaving
at most eight for any single component.

Use (1) of 046b first, dropping all penalties except the p term.
At s = 7, even with L = s and o = 8 the excess is negative, and it
decreases for larger s. For s ≤ 6 remove all leaves, retaining b+c
vertices and at least w−a edges. Apply the subgraph tests. The
c cubic vertices induce at most h = floor(c√(c−1)/2) edges, also
at most c−1 for 1 ≤ c ≤ 4. Thus at most u = w−3c+h edges have
both degrees below three. Only an edge between leaves adds a second
unit to L. Testing L ≤ u+min(u,floor(a/2)) and o ≤ 8 leaves

| n | (a,b,c) | W | u | L at most |
|---:|---|---:|---:|---:|
| 29 | (0,4,6) | 22 | 1 | 1 |
| 29 | (2,3,6) | 21 | 1 | 2 |
| 29 | (5,0,7) | 21 | 0 | 0 |
| 30 | (1,4,5) | 19 | 2 | 2 |
| 30 | (4,1,6) | 19 | 0 | 0 |

For s = 5, use o ≤ 4. This excludes L = 0 by (1) of 046b. In the
row (2,3,6) the two leaves cannot be adjacent since removing them
would give (9,12). Thus L ≤ 1. In the row (1,4,5) a leaf joined
to a degree-two vertex would give (8,10) after deleting the two.
So every contribution to L here comes from a type 11 edge.

With s = 5, L = 1 and o ≤ 4, (1) gives X ≤ −54948 if M ≥ 4.
For M ≤ 3 the bound is Y ≤ −16714 at n = 29 or Y ≤ 17838 at n = 30.
In the latter case one type 11 edge gives 17Δ ≥ 17·10992. Thus
only (0,4,6) and (1,4,5) with L = 2 in the latter row remain.

## 4. The pentagon at n = 30

The five cubic vertices induce five edges, hence a pentagon. The
leaf attaches directly to it, say at vertex 0 of the cyclic ordering
01234. A degree-two vertex cannot join two pentagon vertices, whose
distance is at most two. Consequently the four degree-two vertices
lie in two paths of length three joining the remaining four pentagon
vertices in pairs. Each pair is nonadjacent by girth, giving paths
from 1 to 3 and from 2 to 4.

Here M ≥ 3 since M ≤ 2 gives Y ≤ −5336. Then X ≤ 95472. One of the
two type 11 centres must have m = 1, since 2·79420 > X. Take its
path and the length-three arc on the pentagon between the endpoints.
The resulting six-cycle has only this type 11 centre and types 2j.
We may give it weight two. Thus Δ ≥ 110400 > X, a contradiction.

## 5. The trees at n = 29

In (0,4,6) two adjacent degree-two vertices would yield (8,10) after
deletion. Thus L = 0. The six cubic vertices induce a graph F with
five edges. Each of the four degree-two vertices joins a different
pair at distance at least three in F, allowing infinite distance.
Call such a pair a connector. Every vertex of F needs 3−deg_F
connector ends. If F contains a cycle it is a pentagon with an
isolated vertex. All four connectors would need this isolated vertex,
which has only three slots. Thus F is a tree.

* On the path 012345, vertices 3 and 2 force connectors 03 and 25.
  This leaves 04 and 15 or 05 and 14.
* With one hub and arms of lengths 1,1,3 the first internal vertex
  on the long arm has no eligible connector. With arms 1,2,2 and
  edges 01 02 23 04 45, vertices 2 and 4 need connectors to the
  opposite leaves. Vertex 1 then needs both remaining connectors.
* With two hubs and edges 01 02 03 14 15 the four leaves need all
  four connectors across the two sides.

Number the degree-two vertices 6,7,8,9 in connector order in each
row. The matching column lists five edges in G. The last column
lists six-cycles by their successive **vertices** in G. A factor
of two means weight two, and unmarked cycles have weight one.

| Edges of F | Connectors | Matching | Six-cycles |
|---|---|---|---|
| 01 12 23 34 45 | 03 25 04 15 | 01 36 27 48 59 | 2×012348, 019548, 2×123459 |
| 01 12 23 34 45 | 03 25 05 14 | 01 36 27 58 49 | 012758, 019436, 2×063458, 2×127549 |
| 01 02 23 04 45 | 25 34 13 15 | 01 26 47 38 59 | 2×018374, 2×019562, 237456 |
| 01 02 03 14 15 | 24 25 34 35 | 01 26 57 48 39 | 026483, 027593, 2×146275, 2×148395 |

In each matching the chosen edges are at distance at most three
in the line graph. Thus the corresponding rays are pairwise
nonperpendicular. At distance two, perpendicularity would force
one ray to be the third mate in the base of the other ray and their
common neighbour, contradicting disjointness of matching edges.
At distance three, perpendicularity would give a square of rays.

If M ≤ 2, select these five centres. They meet all ten nonisolated
bases. At most two rays of the four isolated bases are forbidden.
Choose ordinary winners on those four bases. A forbidden ray wins
with probability 1/3, and two specified bases have perpendicular
winners with probability at most 2A/10⁷ by uniqueness of the contact
and the single-blocker estimate. Since

    2/3 + 6·2A/10⁷ < 1,

some direction gives a colouring. Thus M ≥ 3, giving X ≤ 247680.
All centres have type 21 or 22. In the table each edge has total
weight at most its z, three or four respectively. Each row has total
cycle weight at least five. Hence Δ ≥ 276000 > X, finishing the proof.

Run `python3 -B hexagons.py` with assertions enabled to check the
constants, degree arithmetic, matchings and cycle weights. The
three-variable geometric inequality uses the separate directed
checker in 031d.
