# Ten geometric bases forcing a one need 25 rays

**Theorem, computer-assisted.** On at most 24 distinct real
rays in dimension three with ten geometric bases and all
perpendicularities, any ray can be given zero.

This is independent of the general order-18
enumerations in [051g](../connectivity/051g-low-degree-mates.md)
and [051j](../connectivity/051j-five-horizontal.md). Here the
restriction to ten bases gives nine bases whenever we try
selecting a mate of the designated ray.

## 1. Two local costs

Suppose exactly nine geometric bases cover 22 rays. Try
selecting an external ray v, requiring only these bases and
every perpendicular pair. Write h for the number of neighbours
of v and k for their total multiplicity. We need the following
necessary conditions for failure.

* If h = 3 then k ≥ 5.
* The case h = 4 is impossible.

As in [056bm](056bm-external-zero.md) each of the nine bases
and every active ray is necessary. Distinct slots in the
same basis cannot both be perpendicular to v. Thus h ≤ k,
and k ≤ 6 by [056am](056am-two-full-triples.md). At h = 4
and k = 4 use the order-18 log of [056bi](056bi-two-zero-cost.md).
Among the graphs with nine contexts keep all required active
triangles and the formal horizontal labels. The 2,398 graphs
reduce to 606 by relabelling. None survives depth 34.

For the other cases use the search of 056bm with the indicated
number of active vertices and horizontal groups. At h = 3 and
k ≤ 4 every group has size at most two. At h = 4 and k ≤ 6
it has size at most three. Apply the following additional cut
to the upper bound on contacts in [056bj](056bj-nine-base-cost.md).

Choose any one group with p pair contexts. Let G consist of its
2p active endpoints and A of all active vertices. Write r′ for
multiplicity outside the group. Count the rays outside G in A
with just one occurrence and whose sole basis meets G. Call
their number c. Then

    m ≤ binomial(9−p,2) − Σ_w binomial(r′(w),2) + |A|−2p−c.

Indeed the first two terms count all disjoint pairs of bases
outside the group. The other contacts use a group basis. Each
must join an endpoint to an active vertex outside G, as no two
endpoints are perpendicular except mates in a pair. Each outside
vertex can see at most one endpoint by uniqueness of the common
perpendicular with the horizontal label. The c counted vertices
cannot contribute, since their unique basis meets that endpoint's
pair.

Use the [driver](twenty_two.py) with [this cut](group_bound.hpp)
from this directory and the order-18 log `/tmp/k04` of 056bi,
keeping assertions enabled.

    python3 -B twenty_two.py --k04 /tmp/k04
    python3 -B twenty_two.py 3
    python3 -B twenty_two.py 4

| h | k | Bare graphs | Search nodes | Covers | After minimality | Interval tests |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 404 | 803,700,185 | 17,723,914 | 17,620,491 | 3,685,745 |
| 3 | 4 | 110 | 3,503,995,810 | 55,704,668 | 54,837,697 | 8,746,152 |
| 4 | 5 | 78 | 1,216,766,067 | 20,543,100 | 19,633,978 | 2,977,915 |
| 4 | 6 | 18 | 995,365,027 | 9,903,472 | 9,760,317 | 816,004 |

No terminal graph survives.

## 2. At least two mates with only one outside neighbour

Suppose u cannot be given zero. By [056bk](056bk-costs.md)
we have exactly 24 rays, all covered. Indeed an uncovered ray
other than u could be deleted and restored at zero. An uncovered
u could itself be switched off by
[036](../frame-average/036-ten-bases-always-colour.md).

Write r for the multiplicity of u. We have r ≥ 2 by
[056bm §3](056bm-external-zero.md). Each neighbour occurs
once by [027c](../zero-arcs/027c-nine-required.md), since
selecting it is impossible. Call the r bases through u its
wings and let R be the 23−2r other rays outside the wings.
For a mate v of u write D(v) for the set of its neighbours
in R. These sets are nonempty. Otherwise omit the wing of
v, give u zero by
[057c](../type-costs/057c-one-and-two-terminal-table.md)
and restore v if needed. The sets are disjoint by uniqueness
of the common perpendicular. By
[037](../prescribed/037-horizontal-choice.md) each has size
at most three.

The nine bases left by omitting the wing of v cover 22
rays. They still forbid v at one, with h = 1+|D(v)| in
§1. Consequently |D(v)| ≤ 2. We can now use
[051k](../connectivity/051k-degree-four.md).
Every mate has degree at most four, and after deleting any
ray other than u there are at most nine bases, allowing
u zero by 057c. Hence r ≤ 3.

Call a D(v) a singleton or a double according to size.
For every double we have

    k = (r−1) + Σ_{z in D(v)} r(z) ≥ 5,

where r(z) is the multiplicity in R. Thus it consumes at
least 4−r repetitions. The entire excess in R is

    Σ_{z in R} (r(z)−1) = 3(10−r)−(23−2r) = 7−r.

At r = 2 there are at most two doubles, and at r = 3 at
most four doubles. In both cases at least two mates have
singletons.

## 3. Two ways to use the singletons

At a mate v consider the nine bases after omitting its wing.
The other wings are pair contexts completed by u.
Use the contact conventions of
[056ae](056ae-blockers-on-both-sides.md). If two different
remaining wings contain singleton mates we have two low
pairs. The same two-repair lower bound applies if one remaining
wing contains both singleton mates and their blockers, oriented
towards v, lie on opposite sides of u⊥.

In this last case either wing with both singletons gives such
a test at **one of the two mates of each other wing**, by
[056bk §5](056bk-costs.md). Indeed orient the two blockers
towards u. Their projections in u⊥ are perpendicular, one
along each mate of their wing. On the two axes of any other
wing, the products of their projected coordinates are nonzero
and opposite.

For either test the lower bounds on the contact count m follow
from 056ae. At six pairs use instead the stronger estimate of
[056by §2](056by-six-pairs-in-two-planes.md). Its proof works
for any six pairs with two repairs. If both repairs are at one
pair, use the two different endpoints on the two gaps. They
are never added simultaneously, so no additional contact cost
is needed.

| k | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|
| Minimum m | 30 | 29 | 27 | 25 | 27 |

Contacts at a remaining wing use one of the neighbours in
D of its two mates. All other contacts use disjoint pairs
of bases within R.

## 4. Three wings

With r = 3, either test leaves two other wings, together
contributing at most six contacts since two of their four
mates have singletons. The seven bases covering R have at
least four intersecting pairs from the repetition excess.
Hence

    m ≤ 6 + 21−4 = 23.

At least one test exists. When two singletons lie in different
wings take either mate of the third wing. When they lie together
use the projection argument of §3. Since every test requires
m ≥ 25, three wings are impossible.

## 5. Two wings

If each wing contains a singleton, give their two neighbours
in R zero by [051c](../connectivity/051c-sharp-two-zeros.md)
on the nineteen rays of R. The two corresponding mates can
be chosen, giving u zero.

Thus one wing has both singleton mates and the other both
doubles. Take the two-repair test from §3, using as pole a
mate v of the double wing and writing w for its mate. The
five repetitions in R include at least two in each of D(v)
and D(w).

Every repeated ray z of D(w) needs an active neighbour outside
its bases in R. Indeed it is perpendicular to no other mate
of u. Otherwise the two mates would share z and u as common
perpendiculars. In particular it is active at v. Suppose
it has no active extra neighbour. At each occurrence every
slot needs a directed blocker by 056ae. Thus at least two
different bases through z would have to contain another
repeated active ray. If only one did, z would have no
blocker there. Rays in D(v) are inactive. No two rays in
D(w) can occur together in R, since w would be the third
ray. Outside the two doubles there is at most one repeated
ray, which cannot occur with z twice. This proves the claim.

The eight bases covering R give at most 28−5 = 23 disjoint
pairs. Each extra contact at a repeated z in D(w) consumes
at least r(z) pairs for just one contact. Even when a contact
accounts for both ends, r(z)r(z′)−1 is at least the sum of
the two repetition costs. Thus the repetitions in D(w) cost at
least two further units. Including the two singleton blockers,

    m ≤ 2 + 23−2 = 23.

Again this contradicts m ≥ 25, finishing the proof.

## 6. Consequence for arrows at twelve bases

Consider a ray-critical KS family with twelve geometric bases
on n = 29 or 30 rays. Any two-basis predecessor set of
[056bh](056bh-cubic-arrows.md) leaves ten bases forcing
its target to one. Thus those two bases lose at most n−25
rays when deleted. In particular two loose bases cannot be
predecessors together. At n = 29 a loose predecessor forces
the other predecessor to have only one private slot.

Together with [056bm §3](056bm-external-zero.md) this extends
the last conclusion of [056bl](056bl-forced-zero.md) to
30 rays. All arrows from loose bases to private targets hit
distinct bases. The graph on loose bases consists of stars
directed outwards, isolated mutual pairs and isolated vertices.

At n = 29 this also rules out **every other outgoing arrow**
from a basis B hit at a private slot by an arrow from a loose
basis A. Indeed, if the source in B were a different private
slot, its target would have predecessors A and B. The marked
pair would lose at least five private slots. The only possible
arrow from B in this situation is the reverse arrow in a
mutual pair, since a private target that is itself a source
must point back. In this argument an arrow from another slot
of B cannot point to the source in A, by uniqueness of the
contact between the two bases.

## 7. An ordinary ray with four private mates

Suppose an ordinary ray x at twelve geometric bases has four
private mates. Delete both bases through x. They lose five
rays. If x has just one extra neighbour y, the ten remaining
bases force y to one. Indeed otherwise we can select x and
restore those two bases. Having no extra neighbour at all
would allow the same restoration by 036.

Thus **at 29 rays such an x needs at least two extra
neighbours**, since the remaining 24 rays cannot force one.
