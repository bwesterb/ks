# The field of any selection missing one basis through 30

Let X be a ray-critical uncolourable family of at most thirty
distinct real rays in dimension three. Impose every perpendicular
pair and geometric basis. Let S be **any independent set meeting
every basis except one**, F. For unit representatives set

    L = ℚ((u·v)² for u,v in S),       K = ℚ((u·v)² for u,v in X).

**Theorem, partly computer-assisted.** All signed triangle products
(u·v)(v·w)(w·u) within S belong to L. If S generates X by common
perpendiculars then **K = L**.

This removes the possible sign extension in
[064i](../island-skeleton/064i-one-square-root.md). In particular

* **Two blockers at one axis suffice.** If even one axis of F has
  two neighbours in S, then K = L by
  [064g](../island-skeleton/064g-through-thirty-one.md).
* **Two disjoint classes giving the field.** In every flat system through
  fourteen bases, any proper three-labelling off two holes gives
  two disjoint classes each determining the whole field, by
  [107i](107i-two-generating-classes.md). At 29 rays such a
  labelling always exists in this flat case. At 30 rays up to
  72 perpendicular pairs use [107e](107e-seventy-two-pairs.md).
* For any colouring after deletion of a ray of least basis
  multiplicity, the signed products of its ones cost **no**
  square root. With a private ray this is the theorem. Without
  a private ray 064i already gives K = L.

A square root can still enter the construction when S does
not generate. Then the three axes of F each have just one
blocker, and the explicit discriminant of 064i applies. At
most fourteen bases, failure of generation means exactly
that the three axes are private of degree three by 107i.
The theorem does not show that such a failure occurs.

## 1. What remains after the hand reductions

For a nongenerating S the claim on triangle products is 064i.
If S generates, the triangle products belong to K by
[049b §2](../fields/049b-the-field-of-squared-cosines.md).
Assume K differs from L. By
[107n](107n-one-interior-gives-the-field.md) every member of S
lies in a coordinate plane of F. Use the alternating paths of
[107p](107p-a-missing-sign-forces-paths.md). The following search
only uses 107p, so it checks the three-path case independently
of [107q](107q-four-paths-for-a-missing-sign.md).

Let N count rays, T bases, s members of S, q old pairs, n interiors,
R sides, m paths as in 107p. We have

    26 ≤ N ≤ 30,       T ≥ 12,       s ≥ 7,
    n = N−3−s−q ≥ 16,  R = T−1−q,    m = n−R = N−2−s−T ≥ 3.

Use [048f](../frame-budget/048f-twenty-five-rays.md),
[056x](../base-types/056x-twelve-through-thirty.md),
[064p](../island-skeleton/064p-blockers-by-octants.md) and
[097b](../six-choices/097b-six-blockers-through-thirty.md)
for the first row. No basis consists of interiors, so the second
row follows from [047f](../interior/047f-fourteen-interiors.md),
[095e](../frame-skeleton/095e-fifteen-interiors-need-a-basis.md)
and 107p. In particular T ≤ 18. At m = 3 require old pairs
in at least two different planes by 107p.

## 2. Listing the paths and the plane rays

The [generator](alternating.cpp) lists the m lengths in decreasing
order allowing ties, with sum R. Use the four projective octants
numbered as in [107j](107j-seven-at-thirteen.md). The octants
at the ends of a side give an unordered pair, with plane label
their bitwise exclusive-or. The pair also specifies the sign
of the blocker's slope. All six octant pairs must occur.

Since the labels alternate, the octants on each path are a
prefix of a repeated permutation of all four octants. For each
length there are just twelve words up to reversal, or six at
length one. Sort words of equal length and keep the least list
under simultaneous octant permutations. It is safe to reject
nonminimal prefixes. Appending further words of the same length
and sorting can only decrease the first entries of the
transformed list.

In order along the paths, partition side positions into blocks
with the same actual blocker. Number the blocks in order of
first occurrence.

* A block has a single octant pair. No two blocks may be
  consecutive together twice, by uniqueness of the common
  perpendicular.
* A repeated blocker on one path determines the reflection
  in [107p §2](107p-a-missing-sign-forces-paths.md). All
  repeated positions have the same midpoint. Conversely two
  positions symmetrical about it with the same octant pair
  have equal slopes, so are in the same block.
* On identical path words impose lexicographically nondecreasing
  lists of block numbers. To justify this order minimise the
  concatenated list over path exchanges and labellings. Its
  labels are necessarily numbered in order of first occurrence.

Each block may have an old pair at its blocker. The other
blockers have no sides, so belong to old pairs. For those
pairs only the plane needs specifying, since the two members
are interchangeable in the input graph.

Every plane ray needs an interior neighbour by minimum degree
three. For a plane ray without a side a contact is possible only
at a path endpoint. On a path of at least two sides its octant
pair is given by continuing that path one more step at the
endpoint. At length one allow either continuation. An old mate
must have such a possible contact on a path not using its blocker.
For a pair without sides require possible contacts for the two
signs on distinct paths by 107p §2.

Before the contact search apply these bounds, with r and d
denoting basis multiplicity and perpendicular degree.

* r ≤ T−10 by
  [056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
  The sum at an extra pair is at most T−9 by
  [092f](../eight-off/092f-extra-pairs-through-thirty.md),
  and at a pair in a basis at most T−8 by
  [092b](../eight-off/092b-perpendicular-multiplicities.md).
* The sum in a basis is at most T−6 by
  [057zj](../large-stars/057zj-eight-off-frame.md), improved
  to T−7 for T ≥ 14 by
  [092e](../eight-off/092e-nine-at-fourteen.md).
* At each axis there must be at least six sides of the other
  two planes by
  [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
  In particular R ≥ 9. Also d ≤ N−20 by
  [030e](../active-extension/030e-nineteen-companions.md), and
  d ≤ N−21 at r = T−10 by
  [091m](../cubic-zero/091m-forced-zero-through-twenty-three.md).

## 3. Propagating the two-plane types

Use the [092c §2 solver](../eight-off/092c-extra-pairs-through-twenty-nine.md)
with the tests there on private rays and on an axis plus one
more choice. The geometric and search rules are as in
[097b §§3–4](../six-choices/097b-six-blockers-through-thirty.md).
In particular keep every axis contact from the input. Reject
an extra pair with multiplicity sum greater than T−9. Each
branch adds a candidate extra pair among independent choices
meeting the bases, or at a vertex still needing neighbours.
The interior multiplicities are at most two.

The [driver](alternating.py) adds these rules from 107p.

* A path of at least two sides has a known type. Store it
  by its **missing** plane. An extra contact within the path,
  to a normal in the missing plane or to an interior of a
  different known type is forbidden. No path touches both
  members of an old pair.
* A length-one path starts with no assigned type. A contact
  to a second plane assigns the two planes as its type. A
  contact to a typed interior forces that type too, provided
  it contains the plane of this side. Propagate this condition
  whenever a new type is assigned.
* If the typed contact lacks that plane, the endpoint cannot
  have two such neighbours. They would determine it by their
  common perpendicular, giving it the incompatible type.

No branch reaches an interval test.

| T | Path lists | Partitions | Records | Nodes | Branch rows |
|---:|---:|---:|---:|---:|---:|
| 12 | 48,589 | 300,025 | 363,977 | 3,666,037 | 2,619,137 |
| 13 | 136,493 | 2,000,708 | 4,427,022 | 15,253,061 | 9,628,630 |
| 14 | 220,826 | 3,744,255 | 13,316,111 | 17,560,450 | 7,846,615 |
| 15 | 210,715 | 2,332,508 | 12,872,524 | 8,108,240 | 1,898,087 |
| 16 | 108,448 | 483,620 | 3,150,757 | 841,002 | 71,419 |
| 17 | 25,852 | 36,145 | 132,907 | 5,567 | 72 |
| 18 | 1,421 | 766 | 52 | 0 | 0 |

Counts of path lists and partitions are before assigning the
old pairs, summed separately for each N,T,s,q. Records count
the resulting inputs to the solver, including repeats. This
excludes the last possible loss of sign through order thirty.

## 4. Replay and a control at larger order

Use Bash, Python 3 and a C++20 compiler with assertions enabled.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/alternating.XXXXXXXX")
python3 -B alternating.py "$w" {12..18}
for t in {12..18}
do
    "$w/alt" "$t" stream | "$w/run$t"
done
~~~

There really can be a missing sign with generation. In the
411-ray example of [097a](../six-choices/097a-six-is-sharp-with-all-bases.md)
the six choices generate the axes, then every ray by the
projection words. Write z = t², so z²+z = 1. A cross-plane
squared cosine on S is z/(1+z)² = z³ = 2z−1, and all squared
cosines within S are in ℚ(z). But one signed triangle product
has absolute value t³/(1+z)³, outside ℚ(z) since z has a
negative conjugate. Hence K = L(t) differs from L. There
are 198 paths as predicted by 107p, all of length one.
