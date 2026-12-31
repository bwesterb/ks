# The unique seven disjoint bases with all contacts

Consider pairwise disjoint orthonormal bases of real rays
in dimension three. A contact between bases is a perpendicular
pair across them, necessarily unique. Allow transverse triples,
meaning perpendicular triples assembled across three bases.

**Theorem, computer-assisted.** Seven bases with all 21 contacts
exist. Up to orthogonal maps and relabelling there is **exactly
one arrangement**. It has four transverse triples. Its squared
cosines generate the cubic field of the positive root of

    x³ + x² − x − 2 = 0.

Any further distinct basis, allowing shared rays, makes **at
most four** contacts to disjoint members of the seven, and
four is attained.

[057e](../frame-cliques/057e-seven-dense-frames.md) excludes
the case without transverse triples. We allow them throughout
and reuse its sign method and the cost tests of
[057f](../frame-cliques/057f-almost-all-contacts.md). The
field here is also the field of the eight-base arrangement
of [057k](../frame-cliques/057k-eight-frames-and-four-more.md).

## 1. Consequences for lists

A list of nine distinct real bases, allowing arbitrary sharing
and further unlisted triples, has **at most 33 pairs of disjoint
bases in contact**. Otherwise at most two of the 36 pairs fail
to qualify. Remove one endpoint per such pair, obtaining seven
pairwise disjoint bases with all contacts. The two remaining
bases can contribute at most 4+4+1 further contacts, giving at
most 30 in total.

In particular, for any nine listed bases forbidding a pole at
one, the number m of distinct retained active contacts in
[056bp22](056bp22-three-pairs.md) is at most 33. Two available
repairs therefore require **k ≥ 3** even for arbitrary lists.
At k = 3 they require m ≥ 30. In that case the list cannot
contain seven pairwise disjoint bases with all contacts. If
it did then every contact in that seven would have to be
active. Each old slot participates, as seen below. The three
bases with horizontal slots cannot all lie outside the seven.

Likewise eight disjoint bases, allowing transverse triples,
have at most 26 contacts. At 27 or more they would contain
a complete seven, giving at most 21+4.

## 2. Contact slots

Label the bases 0 through 6, with three slots in each labelled
0 through 2. For the sole surviving pattern the entry in row i,
column j gives the slot of basis i facing basis j.

    -000112
    0-01112
    00-1122
    012-210
    0122-01
    01010-2
    011202-

Here are the enumeration details. Start from the unique
pattern on two contacting bases. Extend a pattern by adding a
new basis and choosing, for each old basis, the two slots for
their contact. Unused slots within any basis are symmetric,
so introduce them in order.

Among three bases call a coincidence the use of the same
slot of one basis for both its contacts. Exactly two
coincidences would make a square using the two slots of
the remaining basis. Exclude this by uniqueness of the common
perpendicular. Three coincidences are allowed. Also exclude
squares across four distinct bases, checking each at its
latest contact.

Apply the sign test of 057e §1 at each extension and take a
canonical representative by permuting bases and renumbering
slots by first use. These operations are implemented by
[complete_seven.cpp](complete_seven.cpp), using the
`Pattern` routines of [seven.cpp](../frame-cliques/seven.cpp)
except for the changed triangle rule.

| Bases | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Patterns | 1 | 3 | 15 | 238 | 1,341 | 363 |

At seven enumerate all signs of the transition matrices
consistent with the sign tests, orienting columns in the
matrices from frame zero to have first nonzero entry positive
and choosing the first such pattern for the matrix from 0 to 1
by 057f §1. There are 387 assignments.

[complete_seven.py](complete_seven.py) calls
[orders.py](../frame-cliques/orders.py) for 057f §2.
There are 21 contacts with four costs each. They are
negative logarithms of absolute values of nonzero entries of
frame changes and are strictly positive by disjointness.
Use the equalities and strict inequalities from matrix products
on all 84 variables. The complementary-cost part of
`propagate` uses only the first 80 of the 84 costs, still
in complete pairs. These tests require no assumption on
transverse triples. Exactly one assignment survives,
giving the displayed slot pattern.

## 3. Rigidity

Number the rays in order from 0 through 20, so basis i
has indices 3i, 3i+1, 3i+2. Use basis 4 as coordinate axes.
Basis 5 has 12 perpendicular to 15 as its contact to basis 4.
Use the normalization explained in
[056bp21 §4](056bp21-thirty-contacts.md) with positive x,y,

    G = diag(xy(1+x),x,1),
    15 = (0,1,1),   16 = (1,1,−x),   17 = (−1,y,−xy).

Complete all other rays by taking common perpendiculars of two
already determined rays each. The order and representatives
are given by `vectors` in the checker. It verifies the
defining dots and that each representative has a coordinate
of strict sign for positive x,y, using integer polynomials.
Each pair of parents is distinct in any realization.

With t = y(x+1) and P = t²(y+1)−x², two further required
zeros of the dots of these representatives are

    d(18,20) = −xP,
    d(6,8)   = −xt [(x+1)P + x²(1−t)].

Thus t = 1 and x² = y+1. Hence x > 1 satisfies the stated
cubic. The polynomial is negative at 1, positive at 2
and strictly increasing for x ≥ 1. It is also negative
on [0,1]. It has no rational root.

Conversely, at that root take y = x²−1. Then G = diag(x,x,1).
Using the exact ring of [eight_exact.py](../frame-cliques/eight_exact.py)
the checker verifies that all rays are distinct and that
their perpendicular pairs are precisely the prescribed pairs.
The transverse triples are

    (0,3,6),   (1,12,15),   (4,10,16),   (7,11,14).

All squared cosines lie in the stated field. The squared
cosine between 13 and 15 is x/(x+1), recovering x. This
proves existence, rigidity and the field assertion.

## 4. A further basis

For a ray p let its support be the indices of old rays
perpendicular to p. If there are two or more, p is a common
normal of two old rays. The support then determines p.
Considering all pairs gives 96 distinct supports. A ray p
in an old basis cannot contribute contacts to that basis,
so for such p deduct its two old mates from the count.

| Remaining old perpendiculars | 1 | 2 | 3 |
|---|---:|---:|---:|
| Normals | 3 | 87 | 6 |

If a further basis makes four or more contacts to disjoint
old bases, one slot p must contribute at least two contacts,
and some other slot q at least one. Its contact partner u
is distinct from p since its old basis is disjoint from
the further basis. Thus q is the common normal of p and u,
and the third slot is determined.

Try every one of the 96 normals as p and every old ray
different from it as u. Deduplicate by the three supports
and exclude the seven original bases. This exclusion is safe
because the support of each original ray determines it.
Ignore contacts to bases containing any of the three slots.
Exactly 66 support patterns give four contacts and none
exceeds four. They are actual frames constructed by
common perpendiculars.

## Reproduction

Run in this directory with assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 -march=native complete_seven.cpp -o /tmp/c7
    /tmp/c7 | python3 -B complete_seven.py
