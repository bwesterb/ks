# A base with degree sum at least thirteen

**Theorem.** In a real ray-critical KS system with at most 30 rays
and at most 14 bases, some base has degree sum at least **thirteen**.
In its coordinate frame at most **n−10** rays have all coordinates
nonzero. This extends §5 of [048](048-averaging-base-frames.md).
The proof here does not need the classification of interior sets.

Count all geometric pairs and bases. We use the notation of 048.
The ingredients are the reflected winner estimate of
[046](../winner-backup/046-reflected-repairs.md), the result M ≥ 3
of [041h](../matching/041h-shared-pair.md) and its predecessors,
and elementary matching and degree counts. The only table in the
new argument uses three small integer loops in
[degree_rows.py](degree_rows.py).

## 1. What a ceiling of twelve would cost

Suppose each base has degree sum at most twelve. As in 048 §2 every
ray has degree at least three, and a ray in three bases could be
selected along with the deletion of all its private mates. Thus
every ray belongs to one or two bases.

Form the graph whose T vertices are the bases, joining two by their
shared ray. This is a simple subcubic graph of girth at least five.
Let ℓ,a,b,c count its vertices of degrees zero, one, two, three
respectively. Thus a+b = s counts mixed bases, p = 3ℓ+2a+b private
rays and w = 3T−n edges.

Call an edge exceptional if the corresponding shared ray has extra
neighbours. Its extra degree m is one or two. Both incident bases
are mixed, since 5+4+4 > 12. No two exceptional edges meet since
5+5+3 > 12. If m = 2 its two ends are leaves. An ordinary edge at
a leaf must go to a cubic vertex. Indeed if the two bases have no
other shared ray, select the edge and restore its four private mates
with value zero. If there is exactly one other shared ray, use the
private deletion argument for type 10 of 046. In each case criticality
rules out the edge.

By 041h we have M = Σ_shared m ≥ 3. In particular s ≥ 4. To check
independence from 030c, the only relevant use of 037b in
[041f §2](../matching/041f-two-exceptional-edges.md) would concern a
component with one boundary ray. By [041g §1](../matching/041g-one-exceptional-edge.md)
it would need at least thirteen vertices. With at most fourteen
vertices in all, strict expansion leaves no vertices in A of that
decomposition. Outside this component there is at most one isolated
vertex. All edges inside have a cubic endpoint so there are no
exceptional edges, contrary to the hypotheses in 041f.

In each base the sum of private m is at most twice its number of
private rays minus the sum of shared m there. Hence

    2E ≤ 2p−M,      p₁ = 2p+H−2E+M ≥ 2M+ε+H,

where ε is M modulo two. In particular p ≥ 7.

Use A = 155524 and charge units 10⁻⁷. The private contribution in
046 (2) is at most

    311048p − 226524(2M+ε) − 200284H.

At ordinary edges the 046 charge is A times the number z of shared
mates. At each exceptional edge subtract its share 453048m of the
private loss from the charge U⁺ of 046. Relative to Az the resulting
savings are

| Ends | m | Saving |
|---|---:|---:|
| two leaves | 1 | 218110 |
| two leaves | 2 | 436221 |
| leaf and degree two | 1 | 226072 |
| both degree two | 1 | 229096 |

Using Σ z = 4w−2s and 2p+4w = 6T gives

    10⁷ ≤ A(6T−2s) − 218110M − 226524ε − 200284H.                (1)

There is an additional loss of at least 7962 per exceptional edge
that does not join two leaves.

At 6T−2s = 70 the excess over 10⁷ before H and additional losses is
5826, 14240, −430394 and −421980 for M = 3,4,5,6 respectively. Further
increments of two in M decrease this by 436220. Therefore 6T−2s ≥ 70
and equality requires at least two isolated edges. Indeed with at most
one edge joining two leaves we would lose at least 7962 for M = 3
or twice that for M = 4.

At T ≤ 13 this forces T = 13 and s = 4. The two isolated edges use
all four mixed bases. There are w−2 ≥ 7 more edges, so a cubic
component on at most nine vertices is required. This is impossible
since a vertex of such a component has three neighbours and six
different vertices at distance two.

## 2. Fourteen bases

Now T = 14, n ≥ 25 since p ≥ 7, and s ≤ 7. Let f(v) bound the number
of edges induced by any v vertices. Use the smaller of 3v/2 and
v√(v−1)/2 rounded down by counting vertices at distance at most two.
For v = 8,9 use 9,11 by
[046b §3](../winner-backup/046b-sinks-and-candidates.md).
At v = 10 use 13. Indeed with 14 edges removing a vertex of degree
two or less leaves at least twelve edges on nine vertices. With
15 edges deleting adjacent vertices leaves ten edges on eight.

There are at most K = w−3c+f(c) edges with both ends mixed. At most
U = min(⌊a/2⌋, f(b+c)+a−w) edges join two leaves, by removing all
leaves. Thus K,U ≥ 0 and K+min(K,U) ≥ M ≥ 3. If s = 7 then U ≥ 2
by the equality test above. The full arithmetic is below. For each n
use 0 ≤ a ≤ 7, 0 ≤ b ≤ 7−a, ℓ = (2n−42−2a−b)/3, c = 14−ℓ−a−b.
Keep nonnegative integers satisfying these tests, or run
`python3 -B degree_rows.py`.

| n | ℓ | a | b | c | K | U |
|---:|---:|---:|---:|---:|---:|---:|
| 25 | 0 | 2 | 4 | 8 | 2 | 1 |
| 26 | 1 | 1 | 5 | 7 | 3 | 0 |
| 27 | 2 | 0 | 6 | 6 | 3 | 0 |
| 27 | 1 | 3 | 3 | 7 | 2 | 1 |
| 28 | 2 | 2 | 4 | 6 | 2 | 1 |
| 29 | 3 | 1 | 5 | 5 | 3 | 0 |
| 30 | 4 | 0 | 6 | 4 | 3 | 0 |

In every row M = 3. All K edges between mixed vertices are
exceptional. The cubic vertices induce a graph F with exactly f(c)
edges. For U = 1 there is an isolated edge with m = 2. Any degree-two
vertex off the exceptional edges has both neighbours in F. This
excludes the fourth and fifth rows. Their seven or six cubic vertices
have eight or six induced edges respectively, and at least one or two
such degree-two vertices respectively would give ten edges on eight
vertices.

## 3. Covering the cubic vertices

A matching of ordinary edges can safely cover their incident bases.
No extra pair touches the corresponding rays. Each degree-two vertex
on an exceptional edge has just one private ray and it has m = 1,
since the base has degree sum at most twelve. We will also use the
fact that two disjoint bases have at most one perpendicular pair
between them. Two bases sharing a ray have no further perpendicular
pairs between their remaining slots.

**25 rays.** Remove the isolated edge and its two vertices. Delete
the one remaining exceptional edge, keeping both vertices. The
remaining ordinary graph has degrees 1,1,2,2 and eight threes. We
claim it has a perfect matching. Otherwise, by the criterion in
[041 §1](../matching/041-shared-rays.md), deleting some t vertices
leaves at least t+2 odd components. In each odd component on v
vertices with e internal edges count the deficit 3v−2e. By the
bounds on f this is at least three, with equality only at v = 1
or v ≥ 11. In total the deficits are at most 6+3t from the original
degree shortfall and the cut. Thus equality holds everywhere.
A component of order eleven would require an isolated vertex with
t = 0, impossible. Every odd component is a singleton. All deleted
vertices have degree three with all their edges to these singletons.
Any even component would be cubic with at least ten vertices,
impossible since t ≥ 1. Thus 12 = 2t+2. The seven singletons on one
side of this bipartite graph account for 2+3·3 = 11 pairs of their
five neighbours, forcing a four-cycle. This proves the claim. Use
the matching and one private ray in each base of the isolated edge.

In the remaining rows U = 0. All six mixed vertices are paired by
three exceptional edges. Thus every degree-two vertex has a unique
neighbour in F. A leaf has two private slots.

**26 rays.** F has seven vertices and eight edges. It has minimum
degree two since on six vertices at most six edges are possible.
Its two cubic vertices are joined by three internally disjoint paths
of lengths 2,3,3. Indeed a bridge would separate two cycles, and the
path lengths sum to eight with pairwise sums at least five.

Use ordinary edges to match the two cubic vertices of F to two
distinct neighbours. Match the other three internal path vertices
to their external degree-two neighbours. This leaves two degree-two
bases requiring their private choices. Their five possible private
rays can be labelled so the choices are one from {x,y,z} and one
from {x,u,v}, distinct, by the common neighbour on the short path.
Each has just one extra neighbour.

Choose a nonperpendicular pair which does not hit both private slots
of the leaf, where hitting means perpendicularity. Indeed if all
four pairs involving x fail, x must hit one leaf slot and y,z,u,v
must all hit the other. Then y,u work. The chosen two rays give at
most two bans in total on the leaf and the isolated base. With the
leaf still nonempty, we can avoid the one possible prohibition
between these two lists. If either list has just one choice, the
other has at least two.

**27 rays.** Here F has six vertices and six edges. It is a hexagon
or a pentagon with a pendant edge, since there is a cycle and the
girth is at least five. On the hexagon match every vertex to its
external degree-two neighbour. In the pendant case use the pendant
edge and match the other four cycle vertices to their external
neighbours. The two remaining degree-two bases at the pendant tip
can both use their private choices. These choices cannot be
perpendicular since they would complete a four-cycle of rays with
the two shared rays at the tip. They give at most two bans in total
on the two isolated bases, which again suffice for a solution.

**29 rays.** F is a pentagon. Match its five vertices to their five
external neighbours. On the leaf use a private choice of m = 1,
which exists since the exceptional ray there has degree five.
On the three isolated bases there remain at least two choices each.
Choose independently between two in each list. The chance of a
conflict is at most 3/4 by the unique prohibition per pair of bases.

## 4. Four isolated bases on 30 rays

Here F is a tree on four vertices. Before treating its two shapes,
observe that H ≤ 1 by (1), since 6T−2s = 72 and M = 3. Thus there
is at most one private ray of m ≥ 3 in the entire system.

**A list fact.** Suppose four disjoint bases are subject to at most
three bans on individual slots. At two bans or fewer there is a
solution. With three bans failure requires one of the following.

* All three slots of one base have been banned.
* Two bans occur in one base, leaving a ray f with m ≥ 3.

To see this, if every base has at least two choices and one has three,
keep two choices each on the first three bases. At least two of
the eight assignments work there, and at most one assignment can
ban all three slots of the last base. If a single choice f is left
in some base, select it. With two bans in total, the other three
lists still have size at least two. With three bans, at worst the
other lists had sizes 2,3,3 before selecting f. Unless f hits all
three lists, they still have sizes at least 2,2,2 or 1,2,3 up to
permutation. The latter case works by choosing in increasing order
of list size. This proves the fact for isolated bases, where the
hits in question are extra neighbours.

**Path.** Match each vertex of F to one external degree-two neighbour.
At each end of the path this leaves a choice of two bases to be
covered privately. The two respective private choices can be made
nonperpendicular since each has only one extra neighbour. There are
at most two bans on the isolated bases.

**Star.** Each of the three outer vertices has two external
neighbours. The three exceptional edges pair these neighbours across
outer vertices since a pair at the same vertex would give a triangle.
Thus there is one exceptional edge for each pair of outer vertices.
For each such edge i let hᵢ be its ray and Pᵢ the two private rays
at its ends. The two members of Pᵢ are nonperpendicular.

For any two distinct edges i,j either of the following prescriptions
can cover the nonisolated bases, provided the prescribed rays are
compatible.

1. Select hᵢ together with Pⱼ.
2. Select all four rays in Pᵢ and Pⱼ.

In either case match the hub of F to the outer vertex common to the
two pairs. Match the other two outer vertices to their remaining
external neighbours. These three ordinary edges complete the cover.

Each hᵢ has one extra neighbour. If this lies outside the isolated
bases, choose a Pⱼ for j different from i avoiding this neighbour.
The first prescription then costs at most two bans. If all hᵢ hit
isolated bases but a private choice does not, use its pair with
another edge, again giving at most two bans.

It remains that every hᵢ and every member of every Pᵢ hits an
isolated base. All prescriptions are compatible. Write Bᵢ for the
base hit by hᵢ. Neither member of Pᵢ can hit Bᵢ by uniqueness of the
contact between disjoint bases. Assume all prescriptions of the
first kind fail. In the second failure case of the list fact, both
the ray f and its base B are the same in all occurrences, since H ≤ 1.

* If Bᵢ = Bⱼ for distinct i,j, use each of hᵢ with Pⱼ and hⱼ with Pᵢ.
  Neither triple can put three bans on one base. Thus both pairs of
  private choices must hit B twice leaving f.
* If the three Bᵢ are distinct, fix j and try both hᵢ with i different
  from j. If Pⱼ hits two different bases, each trial needs hᵢ to hit
  B to give a second ban there. This is impossible. Thus Pⱼ hits one
  base twice. At least one of the two trials has hᵢ hitting another
  base. Therefore Pⱼ hits B twice leaving f. This holds for every j.

In either case take the second prescription with two pairs hitting
only B and leaving f. Select f. The three remaining bases each have
at least two choices, which suffice. This contradiction proves the
theorem.
