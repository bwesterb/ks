# Thirteen bases allow at most two threefold rays through order thirty

**Theorem, computer-assisted.** In a ray-critical KS system
of N ≤ 30 distinct real rays with T = 13 geometric bases and
all perpendicularities imposed, at most **two** rays occur
three times. Every other ray occurs once or twice.

Thus at least 37−N rays are shared. For N = 29 the possible
multiplicity counts are

| Threefold | Twice used | Private |
|---:|---:|---:|
| 0 | 10 | 19 |
| 1 | 8 | 20 |
| 2 | 6 | 21 |

At N = 30 decrease the middle column by one and increase the
last by two. This removes one multiplicity profile. The number
of profiles alone does not measure the cost of the search.

## 1. Why three threefold rays would force a small list of frames

Write r for the number of bases containing a ray. Use
[092b](../eight-off/092b-perpendicular-multiplicities.md)
and [096c](../two-misses/096c-a-bound-on-shared-rays.md).
Every ray occurs in a basis by criticality. We have r ≤ 3,
and no two rays with r = 3 are perpendicular. Call them high,
and call rays with r = 2 ordinary. An independent selection
has total weight at most T−7 = 6 with weight r−1. Thus there
are at most three high rays.

Suppose there are three. They attain weight six together,
so **every ordinary ray must be perpendicular to a high ray**.
Counting occurrences gives exactly 33−N ordinary rays.

Call two rays in a basis mates and any perpendicular pair
without a basis an extra pair. For a high ray x put z(x)
equal to its number of ordinary mates and e(x) to its number
of extra neighbours. By
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md)

    N ≥ 27,       e(x) ≤ N−27,       z(x) ≥ 30−N.

Also z(x)+e(x) ≥ 2. Otherwise the ten bases avoiding x
cover N−7+z(x) ≤ 24 rays, including at most one neighbour
of x. Prescribe zero there by
[089](../ten-bases/089-no-forced-one-on-25.md), or colour
freely with no such neighbour. Restoring x at one and its
private mates at zero gives a colouring.

We name a frame by its three multiplicities. An extra
pair of high and ordinary rays would have frame **320**,
with the third axis absent. This is impossible through
order 29 by [092c](../eight-off/092c-extra-pairs-through-twenty-nine.md).
At order 30 the first row of §3 below excludes it under the
present assumption of three high rays. That row allows
ordinary rays with **no** high mate.

Henceforth every ordinary ray has a high mate. In particular
the four bases left after selecting the three high rays
are pairwise disjoint. Root at a basis as follows.

1. If there is a **322** frame, use one maximizing z(x)
   for the high axis x.
2. Otherwise use a **321** frame. Prefer one whose ordinary
   axis y has two high mates. Among frames of the preferred
   kind maximize z(x). If there is no such link then every
   ordinary ray has exactly one high mate. Thus the chosen
   x satisfies 3z(x) ≥ 33−N.

A root exists since 33−N > 0. Ties are allowed throughout.

## 2. Enumeration

For 320 and 322 use the eight off-frame words of
[092 §§2–3](../eight-off/092-nine-off-a-frame-at-fifteen.md).
Use [words.py](words.py) for 321 where **nine** bases avoid
the frame. Here are the differences for that case.

The old pairs in each coordinate plane are supplied by the
other bases through its axis. A side is a basis avoiding the
frame with one plane ray, called its normal. The axis label
of the side specifies the plane. There are at most three
sides of each label, by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
The octant sign of a side determines the member of an old
pair, if used. A free normal occurs only on sides.

* At x the two old pairs each supply at most one occurrence
  on sides, since high rays are nonorthogonal to one another
  and 322 was given preference. Free normals here are private
  since 320 is excluded. Thus z(x) equals one plus the number
  of old side occurrences here, and e(x) counts free normals.
* At y the one old pair supplies at most two occurrences on
  sides. An old pair with three occurrences would give 322
  or two high mates in the same basis. A member used twice
  on sides is high and witnesses the preferred link. A free
  normal can occur at most twice by exclusion of 320.
* At the private axis all normals are free and can occur up
  to three times. There must be at least one, or the private
  axis could be restored at will.

With h distinct free normals, m interiors and s sides we have

    m = N−9−h ≥ 15,        p = 27−s−m,

where p counts interior occurrences beyond the first and the
bound is [047f](../interior/047f-fourteen-interiors.md).
The 9 subtracted from N counts three axes and three old pairs.
The sign and word tests are as in 092, with only sign changes
on axes since the multiplicities are distinct. Within each
plane the permutations of sides preserve the equivalence
relation of using the same old pair or the same free normal,
including which kind it is.

[three.cpp](three.cpp) uses the interior identification
procedure of 092 with R = 8 or 9 rows. In the bound from
[051l](../connectivity/051l-quadrant-switches.md) use

    d ≤ R−3−sᵢ + [the block meets a side of label i]

for each block of d rows identifying one interior, where sᵢ
counts sides of that label. Reserve two repeated occurrences
per high interior still required. A row can use at most one
high ray, whether normal or interior. After identification
test counts, degrees, root priority and mates as above.
Use all the extra-pair tests of 092c at thirteen bases.
The solver's kind 8 means that the frame has no extra pair
of opposite normals at an absent axis. The solver reads
all thirteen bases irrespective of the number R.

## 3. Counts and replay

| Key | Words | Records | Nodes | Rows | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 32030 | 501 | 1,365,381 | 4,278,585 | 2,510,051 | 0 |
| 32227 | 500 | 5,702 | 12,181 | 8,019 | 0 |
| 32228 | 887 | 824,922 | 1,825,641 | 1,122,721 | 0 |
| 32229 | 1,137 | 808,401 | 7,761,125 | 5,212,828 | 0 |
| 32230 | 1,233 | 176,841 | 10,568,618 | 7,184,805 | 0 |
| 32127 | 436 | 6,887 | 22,513 | 16,320 | 0 |
| 32128 | 2,181 | 146,030 | 1,076,968 | 732,085 | 0 |
| 32129 | 2,635 | 1,405,960 | 14,629,060 | 9,847,670 | 0 |
| 32130 | 3,221 | 2,693,964 | 88,723,926 | 59,240,008 | 0 |

No interval tests were needed. The last two digits in the
key give N. From this directory use Bash and Python 3.

~~~bash
set -eo pipefail
w=$(mktemp -d)
python3 -B ../eight-off/residual.py "$w" 13
for r in 8 9
do
    g++ -DKS_ROWS="$r" -std=c++20 -O3 -march=native three.cpp -o "$w/forms$r"
done
for key in 32030 322{27,28,29,30}
do
    python3 -B ../eight-off/eight.py "$key" |
        "$w/forms8" "$key" stream | "$w/run13"
done
for n in 27 28 29 30
do
    python3 -B words.py "$n" show |
        "$w/forms9" "321$n" stream | "$w/run13"
done
~~~
