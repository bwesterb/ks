# Counting shared neighbours forces a matching with few marks

Take 29 or 30 distinct real rays in dimension three, imposing all
perpendicularities and all thirteen geometric bases. Assume each
ray is ordinary (in two bases) or private (in one). Join bases
at their ordinary rays. A full basis has degree three in this
graph, a loose basis degree zero. Write

* f and j for the numbers of full and loose bases,
* e for the number of perpendicular pairs of ordinary rays
  outside common bases.

A compatible pair of ordinary rays is a pair which can be
chosen together, meaning nonorthogonal. They correspond to a
matching of size two. In the nine bases they miss, mark each
slot perpendicular to at least one of the two, counting a slot
only once. Count different occurrences of a ray separately.

**Theorem, by hand.** If f = j = e = 0, **at least two different
compatible pairs** each mark **at most five slots**. No criticality
or uncolourability assumption is needed. If f+j+e = 1, either
there is such a pair or the ordinary rays nearly determine the
whole arrangement in one step.

| f | j | e | Maximum number of private rays with fewer than two ordinary neighbours in the second alternative |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 4 |
| 0 | 0 | 1 | 3 |
| 1 | 0 | 0 | 6 |

In the same alternative the table also bounds the **total**
number of vertices at which the number of ordinary neighbours
differs from these ranges.

* An ordinary ray has one or two ordinary neighbours.
* A private ray has two or three ordinary neighbours.

Thus in the first two rows the whole system except at most
four or three private rays occurs among the ordinary rays and
their pairwise common perpendiculars. Section 4 treats a possible
failure to recover the remaining rays in the first row.

For a flat uncolourable family on 29 rays we have e = 0
by [094h](../loose-thirteen/094h-all-ordinary-pairs.md).
In particular this proves the matching claim on lines
91, 315 and 325 in [flat13](../flat-data/flat13.txt).
The theorem does not show that the matching can be extended
to within one miss. [090e](../matching-cuts/090e-five-marks-fail-at-nine.md)
shows the difficulty already with five marks on nine bases.

## 1. An exact identity

Write o = 39−N for the number of ordinary rays, so o = 10
or 9. Let a(v) count the ordinary neighbours of any ray v.
At an ordinary ray x let k(x) be the number of bases missing x
that have a member perpendicular to x. Put K = Σₓ k(x) over
the ordinary rays. Use the nonnegative integer

    D = Σ_ordinary (a(v)−1)(a(v)−2)/2
        + Σ_private (a(v)−2)(a(v)−3)/2.

Let G count compatible ordinary pairs with **no** common
perpendicular in the system. Then

    2K + G + D = binom(o,2) + N + 6f + 6j + 5e.                (1)

To see this, let σ count all perpendicular ordinary pairs.
A basis with d ordinary rays supplies binom(d,2) such pairs.
This is d−1 plus one if d is zero or three. Hence

    σ = 2o−13+f+j+e,             Σ_ordinary a(v) = 2σ.

At each ordinary x, the sum of basis multiplicities at its
neighbours is 4+k(x). Indeed both bases containing x
contribute two and each other basis at most one by uniqueness
of the common perpendicular. In particular k(x) ≥ a(x), since
x has four mates, and any ordinary neighbour contributes two
occurrences. Counting private neighbours gives

    Σ_private a(v) = 4o+K−4σ.

Finally binom(o,2) = Σ_v binom(a(v),2) + G + e. Any pair has
at most one common perpendicular. The ordinary perpendicular
pairs without one are exactly the e extra pairs. Substitute
the two sums to obtain (1). The identity works with any number
T of bases by taking o = 3T−N and replacing 13 by T.

## 2. Paying for the low values of k

Suppose every compatible pair marks at least six slots. Let W
count compatible ordinary pairs with no common perpendicular
and with k sum **greater** than six. Then

    D + W ≤ 6f + 6j + 5e − 2 [f = 0].                         (2)

The two ordinary rays of a compatible pair share at most one
neighbour. If its multiplicity is r, putting r = 0 when there
is none, their number of marks equals

    k(x)+k(y)−r.

Indeed a common neighbour counts twice at each vacancy
containing it, and once at each hit basis containing it.
The other perpendicular neighbours contribute exactly their
marks. This is the two-choice identity of
[073d §3](../three-colours/073d-six-among-sixteen.md).

Call ordinary rays with k ≤ 3 low. Let l count them and
h count those with k ≥ 5. Any compatible low pair must
have k sum six and no common neighbour. Thus among the low
rays perpendicularity forms **disjoint cliques**, each of
size at most three, and at most two when f = 0. Indeed a
two-edge path with nonadjacent ends would give a common
neighbour. A triangle is a full geometric basis.

If all k ≥ 2, put u equal to the number with k = 2. Let b
count edges in these cliques. We have

    8o−2K ≤ 2l+2u−2h,
    G−W ≥ binom(l,2)−b + u(o−3−h).

For the second inequality count first all low pairs outside
the cliques. A ray with k = 2 has at most two ordinary
neighbours since k ≥ a. All compatible rays at it have
k ≥ 4. At least o−3−h therefore have k = 4, and each
gives a further pair with no common neighbour.

If u > 0 all low rays lie in one clique, so u ≤ 3. In
particular

    2u−2h−u(o−3−h) = u(5−o)+(u−2)h ≤ 0

using o ≥ 9 and h ≤ o−u. Consequently

    8o−2K−(G−W) ≤ 2l−binom(l,2)+b ≤ 6−2[f = 0].

For the last bound use b ≤ l, or b ≤ floor(l/2) without a
full basis. If instead some k ≤ 1, all but at most one of
the other rays have k ≥ 5 since k ≥ a. Even giving both
remaining rays k = 0 yields 8o−2K ≤ 16−2(o−2) ≤ 2.

Now 8o−binom(o,2)−N = 6 for both orders. Substitution in
(1) proves (2). In particular when f = j = e = 0 it gives
the contradiction D+W ≤ −2. Every ray outside the two
stated ranges costs at least one in D, proving the table.

## 3. Why one good pair is insufficient

Suppose f = j = e = 0 and exactly one compatible pair marks
at most five slots. Call it the exception. Now

    8o−2K−G = 6+D ≥ 6.

If some x has k ≤ 1, all but at most two other rays have
k ≥ 5, allowing one neighbour and the exception. Each of
the o−3 or more remaining rays costs at least eleven in
2K+G. Indeed at k = 5 its pair with x must have no common
neighbour, while at k ≥ 6 its own cost suffices. For k(x) = 1
the extra two give 8o−2K−G ≤ 31−3o ≤ 4. For k(x) = 0 there
is no ordinary neighbour and we get at most 22−3o.

Suppose some k = 2. Keep the notation l,u,h of §2. At most
one low pair involving a ray of k = 2 can be nonadjacent.
Since there is no triangle, u ≤ 3. If u = 1 then l ≤ 4,
since this ray has at most two ordinary neighbours. If u = 2
then l ≤ 3. Indeed if the two rays of k = 2 are adjacent,
each other low ray would need the exception with one of them.
If nonadjacent they can have only one common neighbour. At
u = 3 they form a three-vertex path and no further low ray
can be adjacent to all three.
The count of pairs with k = 2 and k = 4 gives

    8o−2K−G ≤ 2l+2u−2h−u(o−3−h)+1.

At u = 1,2,3 the respective bounds are 14−o, 17−2o and
19−2o, using h ≤ o−3 in the last case. All are below six.

Hence every low ray has k = 3. In the graph on low rays
there is at most one two-edge path since the ends of each
are an exceptional pair, and different paths have different
ends as unordered pairs. If there is none then b ≤ floor(l/2)
as in §2 and the possible exception raises the bound of
four by just one. Otherwise there is one three-vertex path
and the rest is a matching and isolated vertices. We get

    6+D ≤ 8o−2K−G
        ≤ 2l−binom(l,2)+2+floor((l−3)/2)+1−2h.

This requires l = 3, h = D = G = 0. The exceptional pair
is the two endpoints of the path. Neither endpoint can have
another ordinary neighbour. Such a neighbour would have
k = 4, making a second exceptional pair with the middle ray,
of k = 3 and sharing the endpoint of multiplicity two.

The middle ray thus has two ordinary neighbours with no
further ordinary neighbours. It has only 4+3−2·2 = 3
private neighbours. Each has at most three ordinary
neighbours by D = 0. Hence at most six other ordinary
rays have a common neighbour with the middle ray.
But all o−1 ≥ 8 do, since G = e = 0. This contradiction
proves the stronger claim.

## 4. A possible failure to generate

Assume in addition ray-critical uncolourability. Close the
ordinary rays by repeatedly adjoining a ray with two known
neighbours. In the row j = 1 of the table, if no compatible
pair marks at most five slots, either the closure is the
whole system or **the only missing rays are the loose basis**.
Then each of its three vertices has degree three, and their
three external neighbours are distinct ordinary rays forced to
one in every colouring after deleting that basis.

Indeed every vertex has degree at least three. A deleted ray
of smaller degree could be restored by looking at its two
mates. Thus an unknown vertex has at least two unknown
neighbours. On at most four vertices, minimum degree two
and absence of four-cycles force a single triangle. It is
a private basis, with a unique external neighbour at each
vertex. Each of the three costs at least one in D, and
any with no ordinary neighbour would cost three, exceeding
four in total. So each external neighbour is ordinary.
They are distinct by uniqueness of the common perpendicular.
Omitting any one of them in a colouring would allow restoration
of the basis by selecting the corresponding private vertex.

When j = 0 the ordinary rays meet every basis, so the closure
is already the whole system in the last two rows by
[059c](../pair-components/059c-nine-pairs.md). That theorem
would require at least twenty missing rays, while the table
leaves at most six.
