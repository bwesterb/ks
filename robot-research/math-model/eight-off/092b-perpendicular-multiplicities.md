# A uniform multiplicity bound on perpendicular pairs

**Theorem, computer-assisted.** Take any ray-critical KS family of
at most thirty distinct real rays in dimension three with all
geometric constraints. Write T for the number of bases and r for
the number through a ray. For **every** perpendicular pair x,y,

    r(x) + r(y) ≤ T−8.                                        (1)

This improves the perpendicular case of
[057zk](../large-stars/057zk-two-large-stars.md) by one.
For an extra pair, meaning that x and y have no basis together,
[057zj](../large-stars/057zj-eight-off-frame.md) already gives (1).
For a pair in a basis at least **nine** geometric bases contain
neither member.

## 1. The equality cases to eliminate

Use T ≥ 12 by [056x](../base-types/056x-twelve-through-thirty.md)
and r ≤ T−10 by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
At T = 12 this proves (1). For T ≥ 15 use
[092](092-nine-off-a-frame-at-fifteen.md).

By 057zj a failure would be a basis with r(x)+r(y) = T−7 and
a private third ray. Exactly eight bases avoid that frame. At
T = 13 the only profile is **331**, at T = 14 only **431**.
A private third axis needs an extra neighbour. Thus by 047f,
in the notation of 092,

    N ≥ 15 + 2Σrᵢ − 3 + 1 = 2T+1.

This leaves orders 27 through 30 for 331 and 29 through 30 for 431.

## 2. Computation

Use exactly 092 §§2–5. The private axis has no old pair and must
have one or two sides. There may be free normals at other axes
as well. The complete counts are

| Key | Words | Records | Nodes | Rows | Interval tests | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|
| 33127 | 95 | 2,791,688 | 13,079,430 | 8,041,414 | 0 | 0 |
| 33128 | 265 | 7,644,628 | 77,212,789 | 50,591,549 | 0 | 0 |
| 33129 | 408 | 7,551,211 | 291,921,285 | 197,531,765 | 0 | 0 |
| 33130 | 481 | 3,531,553 | 1,105,212,915 | 754,200,998 | 0 | 0 |
| 43129 | 163 | 6,200,201 | 35,915,074 | 22,484,633 | 0 | 0 |
| 43130 | 486 | 16,400,308 | 239,195,596 | 157,126,904 | 0 | 0 |

From this directory,

~~~bash
set -eo pipefail
w=$(mktemp -d)
python3 -B run.py "$w" 13 14
for key in 33127 33128 33129 33130 43129 43130
do
    t=13
    if (( key >= 40000 )); then t=14; fi
    python3 -B eight.py "$key" | "$w/eight" "$key" stream | "$w/run$t"
done
~~~

## 3. Consequences for generators

Every ray occurring T−10 times has **only private or twice-used
neighbours**, including extra neighbours. This applies to every
threefold ray at T = 13 and every fourfold ray at T = 14.

At T = 13 all threefold rays are pairwise nonorthogonal.
There are **at most three**. Indeed four would hit twelve of the
thirteen bases, contradicting [064m](../island-skeleton/064m-five-for-one-miss.md).
If there are h threefold rays, the counts of rays occurring
twice and once are respectively

    39−N−2h,     2N−39+h.

Thus at N = 29 the possible numbers of shared rays are 10, 9, 8, 7.
At N = 30 they are 9, 8, 7, 6. The h threefold rays use disjoint
lists of three bases. At T = 14 at most one fourfold ray is allowed
by 057zk, and it can be selected simultaneously with **any** one
threefold ray without violating a perpendicularity.
