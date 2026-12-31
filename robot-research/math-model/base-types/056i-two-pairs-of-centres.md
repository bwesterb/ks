# Two separate pairs of centres cannot occur at eleven bases

**Theorem.** Suppose 29 distinct real rays in dimension three are
covered by precisely eleven orthogonal triples. Impose every
perpendicular pair and every geometric triple. In an uncolourable
system the graph joining centres in a common triple cannot be two
disjoint edges. This excludes
[line 5](../flat-data/flat11.txt#L5).

Here a centre occurs in two triples and a private ray in one.
The proof is by hand from the earlier results below. It uses no
new search.

## 1. A private ray at its degree bound

For any covered uncolourable system with eleven geometric triples,
[027c](../zero-arcs/027c-nine-required.md) makes every ray private
or a centre. Use the notation of
[031c](../flat-continuation/031c-bases-and-ends.md). At x let

* z be the number of centre mates in its bases,
* m the number of extra neighbours, meaning perpendicular rays
  in no basis with x,
* q the number of centres among these extra neighbours,
* k = z + m + q.

Then k ≤ 5 at private rays and k ≤ 4 at centres. On an extra
pair the two k values sum to at most seven.

Suppose a private ray v has a centre mate and m(v) = 5−z(v).
Then k(v) = 5 and q(v) = 0. **Every centre outside its basis is
perpendicular to a mate of v.**

Indeed let y be such a centre. It cannot be adjacent to v.
Rule V at equality from 031c says either y is perpendicular to
a mate of v, or v is perpendicular to a mate h of y. If the
second case holds without the first, h is an extra neighbour of
v and private. We have k(h) ≤ 2 and z(h) ≥ 1, so m(h) = 1.
Thus h points to v in the terminology of
[058 §4](../neighbourhood-types/058-deleting-a-closed-neighbourhood.md).
Every neighbour of a target is private. This contradicts the
centre mate of v.

## 2. Two disjoint edges

Call the two bases with two centres A and B. Let v and w be
their private rays respectively. There can be at most one extra
pair between their centres. Two such pairs would make a triangle
containing an extra pair, or a four-cycle. A four-cycle is
impossible since two distinct rays have at most one common
perpendicular.

Consequently at least one centre of B is perpendicular to neither
centre of A, and conversely. By §1 neither v nor w can have
three extra neighbours. Hence

    m(v) ≤ 2,      m(w) ≤ 2.

Omit A and B. The remaining **nine bases are pairwise disjoint**.
They cannot supply three rays in three different bases forming
an orthogonal triple. Any such triple would have to be A or B
and each has lost its private ray.

Count pairs of these nine bases in contact, meaning an
orthogonal pair across them. There is at most one such
perpendicularity per pair of bases. Of the E extra pairs at
least E−4 survive. The two pairs of centres, each joined by one
omitted triple, give two further contacts. By
[057f §4](../frame-cliques/057f-almost-all-contacts.md) at most
32 contacts are possible. Thus

    E − 4 + 2 ≤ 32,      E ≤ 34.

But [042c](../three-bowties/042c-marked-comparisons.md) requires
E ≥ 35 for this incidence type, a contradiction.

The stronger nine-base bound in
[057i](../frame-cliques/057i-nine-disjoint-bases.md) gives
E ≤ 32 by the same calculation.
