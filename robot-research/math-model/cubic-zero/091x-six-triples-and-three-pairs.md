# Six active triples and three pairs on twenty rays

Fix a pole X in real dimension three. Call rays in X⊥
horizontal and rays outside both X and X⊥ active. Impose
all perpendicularities.

**Theorem, computer-assisted.** Suppose at most twenty distinct
active rays contain exactly six geometric triples. There is a
pairwise nonorthogonal selection meeting those triples and
any three specified perpendicular pairs spanning X. The three
pairs need not exhaust the pairs spanning X.

**Consequence.** In any finite family with at most nine
geometric bases missing X and at most twenty active rays,
we can select X if **at most three** of the bases missing X
contain a horizontal ray. Adjoin X if absent. There is no
bound on the number of horizontals.

Indeed take just the bases missing X, and give every horizontal
zero. At most eight bases are covered by
[027c](../zero-arcs/027c-nine-required.md). For nine with
three containing horizontals the theorem applies. With at most
two containing horizontals retain just their horizontals, giving
at most 23 rays including X and at most two neighbours of X.
Use [091p](091p-two-neighbours-on-twenty-three.md).
All removed horizontals can be restored at zero since every
basis using one of them contains X.

## 1. Proof and replay

Through nineteen active vertices apply
[091w](091w-twenty-active-at-nine-bases.md). If a contradiction
remains at twenty, deleting any active vertex permits a
solution. Each of the nine requirements is necessary by 027c.
In particular every vertex occurs, since a vertex outside the
requirements can always be given zero.

Apply [091g §§2–4](091g-ten-contexts-through-eighteen.md).
Use three disjoint pair edges, since each endpoint has a unique
perpendicular partner in its plane with X. Add six triples,
keeping all geometric active triples. Minimise the other
active perpendicularities subject to uncolourability. Search
for these by covering the rows of independent choices on the
nine initial contexts. Use the same omission, contact, sign
and interval tests as in 091g. In particular use the
nine-context bound of two deficient pairs. The formal horizontal
normals for the three pairs are allowed to coincide.

The adjacency cache now needs 190 bits, which fit in three
64-bit words. Its grouping preserves the three prescribed
pairs. The largest geometry query has 20 active labels, three
formal normals and the pole. The graph on active vertices is
square-free and has at most 48 edges by counting pairs of
neighbours. Its 21 prescribed edges leave room for at most
27 extra edges, within the row routine's capacity.

| Bare diagrams | Cover nodes | Minimal covers | Passing deletions | Surviving |
|---:|---:|---:|---:|---:|
| 119 | 5,264,377,982 | 98,136,842 | 97,481,258 | 0 |

For a replay use [nine_twenty.py](nine_twenty.py) with assertions
and a C++20 compiler.

    TMPDIR="$HOME/tmp" python3 -B nine_twenty.py

## 2. A local test for private rays

In an uncolourable family of order N let X occur in all but
ten geometric bases. Let k be the number of these ten that
contain a horizontal. Suppose a private ray w in one of the
ten bases F has just one extra neighbour and this neighbour is
horizontal. Here private means used in just one basis, and an
extra neighbour is perpendicular outside that basis.

With d(X) perpendicular neighbours of X and p private slots in F,

    k ≤ 3    implies    d(X) + p ≤ N−22.

Indeed all of F is active by [091w §2](091w-twenty-active-at-nine-bases.md).
If we could select X and meet the nine remaining bases missing X,
we could also restore F by w whenever necessary. Those nine
bases have exactly nine geometric bases on their union since X
is missing and F loses w. Their union has at most N−1−d(X)−p
active rays, and the same k bases still have horizontal slots.
The consequence above requires at least 21 active rays.

For example, on 29 rays with thirteen bases, X threefold
and k ≤ 3, the situation requires **d(X) = 6 and p = 1**.
At 30 rays with fourteen bases and X fourfold, it requires
**k ≥ 4**, since d(X) ≥ 8. The six untouched bases of
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
then give k = 4.
