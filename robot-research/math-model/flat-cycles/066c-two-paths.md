# Two paths force a pair of centres with a large neighbourhood

Take a ray-critical uncolourable family of 29 distinct real rays
covered by exactly twelve geometric bases. Impose every perpendicular
pair and geometric basis. Join two bases sharing a ray. Assume the
graph is either of these, with three more isolated bases.

* Paths on six and three vertices, [flat12 line 26](../flat-data/flat12.txt#L26).
* Paths on five and four vertices, [flat12 line 30](../flat-data/flat12.txt#L30).

A centre occurs twice and a private ray once. An extra pair is
perpendicular and in no common basis. Let E count extra pairs and
let k(v) count bases not containing v but containing a neighbour
of v.

**Theorem, computer-assisted.** E ≥ 26 and equality requires
an extra pair xy **between centres** with **k(x)+k(y) ≥ 7**.
Equivalently at least one endpoint of this pair has k = 4. In equality every centre has
at most two extra neighbours. Among private rays either all have
two extra neighbours or one exceptional ray has one or three,
with the rest having two.

In particular, at one end of this extra pair only six bases
avoid its perpendicular plane. Exactly 12−k(x)−k(y) bases avoid all neighbours of both
ends, so the count is four or five. Indeed x,y have no common
neighbour and a basis disjoint from them cannot have two
non-axis rays in different coordinate planes of this frame.
When k(x)+k(y) = 8 apply
[056az](../base-types/056az-shared-interiors.md) to their
four interior triples.

## 1. Degree splits

Use [056r](../base-types/056r-blocked-candidates.md), which gives
E ≥ 26 here. Assume equality. For each ray v set m equal to its
number of extra neighbours, q the number of centres among those,
and z the number of centre mates in its bases. Thus k = m+q+z.
By [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
k ≤ 4 at each centre and k ≤ 5 at each private ray.

There are four centres of code 10 and three of code 11. The digits
count other centres in each of the two bases in decreasing order.
Thus z is respectively one and two. Let a and c be the sorted
lists of m at the centres of these types. Use

    M = sum(a)+sum(c),       H = Σ_private (m−2)₊,       d = M+H−8.

Each private ray has m ≥ 1 and d counts those with m = 1. Use (1)
and (2) of 056r with its savings minimised separately over d
private deficits in the bases. As in [066 §2](066-two-short-cycles.md)
enumerate M,H,d, then split M among the centres and use the exact
prices for their codes and m. Here the marker rebate term R and
the odd cycle count are both zero. This leaves the following
nine rows on line 26. Omit the two starred rows on line 30.

| a | c | H | d | Deficit from §3 |
|:---|:---|---:|---:|---:|
| 1111 | 111 | 1 | 0 | 86690 |
| 1111 | 112 | 0 | 0 | 53980 |
| 1112 | 012 | 0 | 0 | 120280 |
| 1112 | 111 | 0 | 0 | 8580 |
| 1112 | 112 | 0 | 1 | 59090 * |
| 1122 | 011 | 0 | 0 | 62530 |
| 1122 | 111 | 0 | 1 | 1340 |
| 1222 | 001 | 0 | 0 | 128830 |
| 1222 | 011 | 0 | 1 | 67640 * |

## 2. Tangent prices in these nine cases

Suppose no extra pair between centres has k sum at least seven.
On such a pair both k are at least three since z,m,q are positive.
Thus both are code 10 with m = q = 1. They form a matching.
The only centres with k = 4 are code 11 with m = 2 and q = 0.
By the table there is at most one. Call such a centre saturated.

Use the angular inequality of
[040d](../turn-count/040d-multiple-centre-mates.md) with the
transfers in its §2. Use **no private marks and no reserves**.
As in 040d multiply the centre strength by 1.05 in a comparison
against a private extra neighbour unless the centre is saturated.
With twelve bases the inequality becomes

    10⁷ ≤ 15850 U + 94500 + Σ T(v).                             (1)

Here U counts disjoint pairs of bases without contact and T(v)
is the upper price after transfers below. Indeed the proof in
[042c §1](../three-bowties/042c-marked-comparisons.md) of
its (2) uses eleven only to count the diagonal terms. Replace
those by 3000·12·21/8 = 94500. All turns at a centre are eligible,
since the two code-11 centre mates are in different bases.
The fourth harmonic corrections in 040d §1 use only the endpoint
multiplicities. We detail which local price checks apply since
the k sum bound on extra pairs is larger here.

### Centres

Use the following prices. The saturated row temporarily claims
3100 per private extra neighbour even if m = 1 there. Restore
3100 d in the private sum.

| Code | m | q | Price |
|:---|---:|---:|---:|
| 10 | 1 | 0 | 374400 |
| 10 | 1 | 1 | 388500 |
| 10 | 2 | 0 | 531350 |
| 11 | 0 | 0 | 307000 |
| 11 | 1 | 0 | 517900 |
| 11 | 2 | 0 | 589900 |

Use 040d §2, with
[040c §3](../turn-count/040c-tangent-turns.md) for the first
row. The **second row is new**, using precisely the box check
of 040d §4 with one fixed blocker in the first mate frame,
none in the second and one extra blocker which is a centre.
Include the 1640 squared-difference deduction of 040d for its
four contacts. Its comparison ratio is one and no transfer
is needed there.

### Private rays

At m = 1 use 152100 and at m = 2 use 289060 as in 042c and 040d,
with one small allowance below. These estimates include transfers.
Indeed for m = 2 the comparison labels from 042c §5 are nn, bn,
bb, na, or **ab**, up to order. Here n denotes an ordinary
private comparison, a a saturated centre and b a boosted centre.
The saturated a cases use the 2625 Y addition in 040d.

The only new combination is ab. View it as nb and **add 13600**.
The strengths and turn penalty are unchanged. The extra harmonic
term costs at most 7875, the addition 2625 Y at most 2625, and
the transfer 3100. This can occur at most twice and only if a
saturated centre occurs.

At m = 3 there is no saturated centre by the first row of §1.
Thus use [040c (3)](../turn-count/040c-tangent-turns.md) unchanged
with q ≤ 2 and boosted centre blockers, giving 339700.
In particular no private-private comparison is modified even
in this case. This gives the following bound on the private sum,
including the restoration at m = 1.

    22·289060 + 50640 H − 136960 d + 3100 d + 27200 [2 occurs in c].

## 3. Summing and checking

For w extra pairs between centres, the number of missing contacts is

    U = 66 − 7 − 5 − 26 − M − w.

The seven centres give sharing pairs of bases. Each of the five
pairs of centres with a common base gives a contact between their
other bases. Each extra pair gives a contact for every choice of
base at its two ends, accounting for 26+M+w. These are all the
contacts and no disjoint pair of bases can have two.

The right side of (1) increases by

    2(388500−374400)−15850 = 12350

per pair counted by w. Hence take w equal to half the count
of ones in a, rounded down. The deficit in the table is 10⁷
minus this upper bound. Each row contradicts (1).

Run `python3 -B two_paths.py` here after checking 056r,
042c and 040d. The [script](two_paths.py) checks the degree
splits, the table arithmetic and the one additional box task
of 040d. The new price uses 571 boxes and 516 samples.
