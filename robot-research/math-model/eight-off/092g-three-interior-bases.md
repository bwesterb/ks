# Three bases of interiors at multiplicity sum seven

Use the fourteen geometric bases of a ray-critical uncolourable
system of 29 distinct real rays in dimension three. Write r(x)
for basis multiplicity and k(x) for the number of bases missing
x that contain one of its perpendicular neighbours.

**Theorem, computer-assisted.** At any basis F = {x,y,z} with
r(x)+r(y)+r(z) = 7, **at least three bases consist entirely of
rays nonorthogonal to all three axes of F**. Equivalently,

    k(x)+k(y)+k(z) ≤ 14.

This removes 2,382 of 100,135 incidence patterns even before
assigning the extra pairs. The inequality continues to restrict
which pairs may be added to a surviving pattern.

## 1. Counts in the frame

By [092e](092e-nine-at-fourteen.md) the maximum allowed sum
is seven. Only 331, 322 and 421 are possible at equality since
r ≤ 4. There are five bases through axes and nine remaining.
The frame supplies three axes and four old perpendicular pairs,
the other slots in the four bases meeting F. Every remaining
basis is either entirely interior, meaning all coordinates are
nonzero, or consists of two interiors and a non-axis ray in
one of the three coordinate planes. Call the latter a side.
Let sᵢ count sides in plane i. As in
[092 §2](092-nine-off-a-frame-at-fifteen.md),

    k(xᵢ) = 5 − r(xᵢ) + sᵢ,
    g = number of entirely interior bases = 9 − Σsᵢ = 17 − Σk(xᵢ).

Indeed the 5−r(xᵢ) bases on other axes that miss xᵢ
all contain a neighbour of xᵢ. Exactly 9−sᵢ bases are
untouched at xᵢ, giving sᵢ ≤ 3 by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).

Let f be the number of non-axis plane rays outside the four
old pairs. By coverage each occurs on at least one side. There
are 18−f interiors, so f ≤ 3 by
[047f](../interior/047f-fourteen-interiors.md). Their
27−Σsᵢ slots require exactly g+f identifications, counting
a block of size d as d−1.

## 2. Generation

Use 092 §§2–5 with nine rows disjoint from F, varying the
number of interior bases from zero through two. Include the
two-choice test of [092c](092c-extra-pairs-through-twenty-nine.md).
Here are the changes.

* Use at most three sides per label. Each uses a member of
  an old pair specified by its sign, or a new normal with
  the same sign at every use. The signatures for symmetry
  store the sorted list of signs within each old pair and
  within each new name, with repetitions. Preserve the two
  kinds separately. In row permutations require that uses of
  a single name or old pair still use one name or old pair.
  With fixed multiplicities the counts of unused old pairs
  are then determined.
* If the two members of an old pair in plane i support a
  total of h sides, require r(xᵢ)+2+h ≤ 7 by 092e. A new
  normal used h times satisfies r(xᵢ)+h ≤ 5 by 092c. A
  private axis needs a new normal. A threefold axis has
  at most two new normals.
* Identify interior slots of equal octant in blocks of
  size at most four. Each block meets at most one side
  per label i. Its number of occurrences away from those
  sides is at most 6−sᵢ, by the projection test of 092 §3
  with 9−sᵢ untouched bases.
* At every ray of multiplicity at least three, use degree
  at most eight by [030i](../active-extension/030i-twelve-at-any-order.md).
  At multiplicity four require at least three shared mates
  by 092e. Require multiplicity sum at most seven on all
  bases. The residual solver is the one for T = 14 in 092e.

| Profile | g | Words | Records | Nodes | Branch rows |
|---:|---:|---:|---:|---:|---:|
| 331 | 0 | 32 | 14,077 | 2,075,671 | 1,379,224 |
| 331 | 1 | 138 | 769,500 | 40,698,316 | 26,985,319 |
| 331 | 2 | 360 | 10,610,583 | 246,478,880 | 162,355,807 |
| 322 | 0 | 246 | 83,510 | 11,678,680 | 7,868,628 |
| 322 | 1 | 887 | 3,699,960 | 217,136,262 | 146,074,419 |
| 322 | 2 | 1,419 | 36,939,654 | 1,103,356,363 | 734,531,297 |
| 421 | 0 | 14 | 3,152 | 476,536 | 313,120 |
| 421 | 1 | 76 | 216,393 | 10,437,991 | 6,872,399 |
| 421 | 2 | 229 | 3,482,778 | 75,522,923 | 49,326,889 |

There were no interval tests and no unresolved cases. Run
[nine.py](nine.py) with assertions, Bash and a C++20 compiler.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-nine.XXXXXXXX")
python3 -B nine.py build "$w"
for k in 331 322 421
do
    for g in 0 1 2
    do
        python3 -B nine.py "$k" "$g" "$g" | "$w/nine" "${k}29" stream | "$w/run14"
    done
done
~~~

## 3. Effect on the lists

Use [count_gap.py](count_gap.py) with the cover31 archive
specified in [032b](../flat-cost/032b-which-slow-cases-survive.md).
Its earlier tests leave 163,604 of 280,530 patterns. Applying
092e removes 51,525 by the multiplicity sum and 11,944 further
patterns at a fourfold ray. This leaves 100,135, including
3,480 flat patterns and 11,962 others with no sum of seven.

At each ray take the sum of r−1 at its mates plus one if it
is private or has at most one shared mate, by
[046f](../winner-backup/046f-both-mates-and-high-rays.md).
This lower bound on k gives the following exclusions.

| Group in order of assignment | Before | Removed |
|:---|---:|---:|
| A fourfold ray | 4,742 | 238 |
| A 331 basis | 29,743 | 1,405 |
| A 322 basis | 50,208 | 739 |

Thus **97,753** patterns remain under these tests. These are
counts of incidence lists, with no weighting by runtime.
