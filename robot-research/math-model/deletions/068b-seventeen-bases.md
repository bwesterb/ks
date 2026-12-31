# Every ray can be one through seventeen bases

Let X be a ray-critical KS system of at most 31 distinct real
rays in dimension three. Impose all geometric perpendicular
pairs and bases. For x in X write H(x) for the set of deletions
v for which X minus v has a colouring selecting x. The deleted
ray must differ from x.

**Theorem, computer-assisted.** If X has at most **17 bases**,
then H(x) is nonempty for **every** x. On at most **30 rays**,
every x has at least **three** such deletions. The conclusion
depends only on the number k of bases **avoiding x**. In the
last column we distinguish the two orders.

| k | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum guaranteed ∣H(x)∣, n ≤ 30 | 13 | 12 | 10 | 9 | 7 | 5 | 3 | 3 |
| Minimum guaranteed ∣H(x)∣, n ≤ 31 | 13 | 12 | 10 | 9 | 7 | 5 | 3 | 1 |

Every ray lies in a basis by criticality, since an uncovered
one could be restored at zero. Thus k ≤ 16 at seventeen bases.
The bound k ≥ 9 is [027c](../zero-arcs/027c-nine-required.md).
When k = 16 at order 31 we still obtain two possible deletions
at degree at least four, and three at degree at least five.

For comparison [039e](../islands/039e-every-direction.md)
already gives three deletions through fourteen bases **at any
order**, by prescribing x and missing just one basis. The
[61-ray example](068-who-can-be-one.md) shows why the general
question needs a size or structure hypothesis.

## 1. A failure that costs twice

Call the d neighbours of x horizontal, and the q remaining
rays other than x active. We try to select x. Every basis
avoiding x has either three active slots or two, since it can
contain at most one horizontal. Let f and b count the full and
two-slot contexts respectively, so f+b = k. The active pairs
of the latter are disjoint. Given one endpoint, the other is
the unique ray perpendicular to it in its span with x.

For **any** preliminary subset of active rays record the
following events as subsets of X.

* For each missed context record the original three-ray basis.
* For each perpendicular pair in the subset that can occur
  on two disjoint original bases avoiding x, record the pair
  once. Call such a pair a contact.

A deletion of rays other than x meeting all recorded sets
permits a colouring selecting x. A surviving basis avoiding
x still has one of the preliminary rays. No two disjoint
surviving bases can have perpendicular preliminary choices.
Rank these preliminary rays highest, then other active rays,
then horizontals. Take the highest ray of each surviving
basis avoiding x. The
[winner lemma](../winner-contact/044-simultaneous-winners.md)
makes an independent selection meeting them all. For clarity,
process the winners from weakest to strongest, taking each
unless blocked. A missed basis would have a winner refused by
a weaker winner from a different basis. Neither winner belongs
to the other basis. Any common ray would complete their
perpendicular pair and force the bases to contain both winners.
So the two bases would be disjoint, which is impossible.
Finally select x.

Let Z count the recorded sets. It is at least one, or we
could colour X. If it is one, **every** member of the sole set
belongs to H(x). Let Z′ count recorded sets contained in H(x).
Then pointwise

    Z + Z′ ≥ 2.                                                   (1)

This is the extra unit compared with testing whether a
prescribed one is possible on X itself. If H(x) is empty,
every trial must have at least two problems, and no single
deletion can meet them all.


## 2. Pricing a context including its internal contacts

Use the random azimuth arcs of
[027b](../zero-arcs/027b-eight-contexts.md) about x. The
calculation below uses a new [table A](active16.txt) and
the existing [table B](../zero-arcs/arcs5.txt). **Each** row
of constants gives a separate bound. All prices are upper
bounds in millionths of one event except for D, a lower bound
for a saving.

| Table | Full A | Pair B | Contact C | Saving D | Miss F |
|---|---:|---:|---:|---:|---:|
| A | 116520 | 115365 | 4948 | 1865 | 111635 |
| B | 135392 | 110980 | 3148 | 1573 | 125950 |

A private slot is an active ray in exactly one context. A
perpendicular pair within a context can be a contact only if
**both** endpoints are repeated. Indeed any other basis of one
endpoint meets this context. An internal perpendicular pair
occurs in at most one context.

The full price A includes the probability of missing the
context **plus** the expected number of internal contacts
selected in it. Deduct D per private slot. Likewise for B on
the two-slot contexts. Each further contact costs at most C.
The probability of missing any context on its own is at most F.

Here are the precise inequalities for checking the prices.
At squared heights c,d,u with c+d+u = 1 write U(c) for the
selection probability and Q(c,d) for the upper bound on the
simultaneous selection of perpendicular rays. We normalize both
by total table weight. Put

    R = Q(c,d) + Q(c,u) + Q(d,u),
    m = 1 − U(c) − U(d) − U(u) + R.

The union bound with the first correction gives miss probability
at most m. Normalize the prices by a million. We check

    m ≤ min(F,A−3D),
    m + max(Q(c,d),Q(c,u),Q(d,u)) ≤ A−D,
    m + R ≤ A.

These cover two or three private slots, one private slot,
and none respectively. Similarly at c+d = 1 use

    m = 1 − U(c) − U(d) + Q(c,d),
    m ≤ min(F,B−2D),          m + Q(c,d) ≤ B.

Finally Q ≤ C throughout the triangle. The checker of 027b
verifies the continuous bounds defining Q. The extra linear
inequalities above hold on the same triangular grid by affine
interpolation. For the maximum, impose all three inequalities.
The grid respects the three permutations of the height variables.

Let e count all active perpendicular pairs. There are exactly
3f+b internal pairs. Every active ray is covered, so among
3f+2b slots there are at least p = max(0,2q−3f−2b) private ones.
Thus

    10⁶ E Z ≤ Af + Bb + C(e−3f−b) − Dp.                         (2)

The correction for internal contacts makes use of one common
triple of heights in all four terms m and Q. Charging every
internal contact at its separate worst case would miss the
bound near k = 16.


## 3. Counting pairs and bases

Write S(a,t) for the least sum of squares of a nonnegative
integers summing to t. Use values differing by at most one.
On q active vertices,

    S(q,2e) ≤ q(q−1) + 6f − max(0,S(d,2b)−4b).                   (3)

To prove this, count ordered pairs with a common active
neighbour. Each pair can be counted at most once. Every edge
outside the f triangles has no such neighbour. Subtract
2(e−3f) for those ordered pairs. There is a second loss.
At each horizontal y let mᵧ count its active neighbours.
These sets are disjoint and Σ mᵧ ≥ 2b. No two members of
one set have a common active neighbour since they already
have y. Just b unordered pairs within the sets are edges,
each completing a basis with y, and all have already been
subtracted. The additional loss is

    Σ mᵧ(mᵧ−1) − 2b ≥ S(d,2b) − 4b.

The inequality uses monotonicity of the minimum sum of
mᵧ(mᵧ−1) as the total increases. The count on the other
side is the sum of active degrees squared less 2e. Cancelling
gives (3).

If ∣H(x)∣ ≤ h, let t and l count its induced bases and edges.
Pad by isolated vertices for the count. We have

    t ≤ k,       6t ≤ h(h−1),       S(h,2l) ≤ h(h−1) + 6t,
    4 max(0,3t−h)² ≤ t²(t−1).                                    (4)

The first three follow since x is absent, triangle edges are
distinct and we can repeat the common-neighbour count. For
the last, join all bases using any shared ray by a tree on
those bases. The resulting graph on t vertices has girth at
least five and at least 3t−h edges. Use the two-step count of
[064f §2](../island-skeleton/064f-generating-islands.md).
Now

    10⁶ E Z′ ≤ Ft + Cl.                                          (5)

## 4. Replay

Run `python3 -B support.py` here with assertions enabled.
The [checker](support.py) verifies both tables, then maximizes
the sum of (2) and (5) with (3) and (4). It uses the better of
the two tables for each set of counts. To include every order
up to n, use d = n−1−q on the right of (3). Increasing d
can only relax it. Minimum degree at least three follows from
criticality since a degree-two ray in a basis is restored by
its mates.

| n at most | k | d at least | Exclude ∣H(x)∣ ≤ | Upper bound on 10⁶ E(Z+Z′) |
|---:|---:|---:|---:|---:|
| 31 | 9 | 3 | 12 | 1994703 |
| 31 | 10 | 3 | 11 | 1991175 |
| 31 | 11 | 3 | 9 | 1977751 |
| 31 | 12 | 3 | 8 | 1965419 |
| 31 | 13 | 3 | 6 | 1938243 |
| 31 | 14 | 3 | 4 | 1919035 |
| 31 | 15 | 3 | 2 | 1906703 |
| 30 | 16 | 3 | 2 | 1997912 |
| 31 | 16 | 4 | 1 | 1999840 |
| 31 | 16 | 5 | 2 | 1993674 |

All contradict (1). At degree three there is one basis and
one extra neighbour. On deleting x, that neighbour must be
the unique selected blocker. The exchange of
[068 §1](068-who-can-be-one.md) gives one possible deletion
for x regardless of k. This completes the stated result.
