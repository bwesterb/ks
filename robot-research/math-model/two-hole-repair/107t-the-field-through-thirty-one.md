# Every generating choice gives the full field through order 31

Let X be a ray-critical uncolourable family of at most 31 distinct
real rays in dimension three, imposing all perpendicularities
and geometric bases. Suppose S is independent and misses exactly
one basis F. Define

    L = ℚ((u·v)² for u,v in S),       K = ℚ((u·v)² for u,v in X)

with unit vectors. Say S generates X if adjoining rays of X
perpendicular to two already known rays eventually gives X.

**Theorem, partly computer-assisted.** Every product
(u·v)(v·w)(w·u) on S belongs to L. If S generates then **K = L**.

This extends [107r](107r-the-field-of-any-generating-choice.md)
by one ray. It includes all sizes of S and all multiplicities.
If all squared cosines in S are rational, the product of the
three squared cosines around each triangle is a rational square.
The signed product may still be negative.

For a colouring after deleting a ray of least basis multiplicity
we now have the following alternatives.

* K = L if the ones generate, or if there was no private ray.
* Otherwise F has just one blocker in S at each axis. The
  discriminant of
  [064i](../island-skeleton/064i-one-square-root.md) gives
  the only possible extension. With linearly independent blockers,
  write p,q,r for the squared cosines between them. Then
  K = L(√((1−p−q−r)²−4pqr)).

Indeed 064i covers the case of no private ray. Deleting a
private ray leaves a selection missing just its basis, since
otherwise the deleted ray could be restored at zero. If any
axis has two blockers, adjoining that axis and using
[064g](../island-skeleton/064g-through-thirty-one.md) gives
generation. The theorem leaves open whether the discriminant
can cost a square root here.

## 1. Which paths to check

Take order 31. If S does not generate, 064i gives the signed
products directly. Otherwise they lie in K by
[049b §2](../fields/049b-the-field-of-squared-cosines.md).
Suppose K differs from L. We can exclude Conway–Kochen since
its squared cosines are rational. Each choice in S is in a
coordinate plane of F by
[107n](107n-one-interior-gives-the-field.md).

Use the notation of 107r. We have T geometric bases, s choices,
q pairs of non-axis plane rays in bases with an axis of F,
n interiors, R bases each joining two interiors to a plane
ray and m paths of interiors joined by those bases. Thus

    11 ≤ T ≤ 19,    6 ≤ s ≤ 12,      n = 28−s−q ≥ 16,
    R = T−1−q,       m = 29−s−T ≥ 4,  R ≥ max(m,8).

Indeed every ray is covered by criticality, T ≥ 11, and
[107q](107q-four-paths-for-a-missing-sign.md) gives s ≥ 6
and m ≥ 4, including s = 6. Every frame has at least fifteen
interiors by [047f](../interior/047f-fourteen-interiors.md).
At F no basis is entirely interior, so n ≥ 16 by
[095e](../frame-skeleton/095e-fifteen-interiors-need-a-basis.md).
At any ray there are at least five untouched bases, meaning
bases with no perpendicular to that ray, by
[024e](../single-centre/024e-rigidity-any-multiplicity.md).
At each axis these are the sides assigned to the other two
axes, giving 2R ≥ 15.

List the paths, partition the side positions among the
blockers, assign the q old pairs and propagate the two-plane
types as in 107r §§2–3. The extra conditions at four paths
of [107s](107s-four-paths-force-types.md) are unnecessary.
The upper bounds on multiplicities and degrees used at
order 30 must be changed.

## 2. Conditions at order 31

Let r(x) count bases at x, d(x) perpendicular neighbours and
k(x) bases missing x that contain a neighbour. Call a pair
of perpendicular rays extra if they are in no common basis.
Keep the general conditions from 107r, in particular the
logarithmic order tests, projection group bounds and Rule B.
Use the following numerical bounds.

* Each r ≤ T−9 by [027c](../zero-arcs/027c-nine-required.md).
  The sum of the three multiplicities in a basis is at most
  T−4 and the sum at an extra pair at most T−6 by
  [056](../base-types/056-six-after-deleting-a-basis.md).
* Each d ≤ 11 by
  [030e](../active-extension/030e-nineteen-companions.md).
  Each basis has degree sum at most 19 by the fifteen-interior
  bound. We have r+k ≤ T−5 by 024e. At equality the five
  untouched bases cover at least thirteen rays by
  [051l](../connectivity/051l-quadrant-switches.md).
  The sum of k at an extra pair is at most T−4 by
  [021](../transversals/021-matching-extra-ends.md). Its
  proof of (1) counts all occurrences and applies unchanged
  at higher multiplicities.

Fix a ray x. The union U of the T−r(x) bases away from it has
exactly those geometric bases. A colouring there avoiding
the neighbours of x restores x at one. Thus if nine or ten
bases miss x then U contains at least 23 rays by part 3 of
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md)
and [091w](../cubic-zero/091w-twenty-active-at-nine-bases.md).
If z of the mates of x are shared, 1+2r(x)−z rays are lost,
so 1+2r(x)−z ≤ 8. At least two neighbours must occur in U
when nine bases miss x or |U| ≤ 26, by
[057c](../type-costs/057c-one-and-two-terminal-table.md) and
[089b](../ten-bases/089b-ten-bases-through-twenty-six.md).
When z = 0 this requires two extra neighbours at x, except
possibly when ten bases miss x and r(x) = 1.

With nine bases missing x we have **d(x) ≤ 10** since at
least twenty rays in U are nonorthogonal to x by 091w.
Among neighbours of x there is at most one repeated occurrence
in U by [056by12](../base-types/056by12-three-labels-at-five.md).
Count r(y)−1 occurrences there for a mate y and r(y) for
an extra neighbour. This gives a monotone test as extra
pairs are added.

Use the private-ray and axis tests of
[092c §2](../eight-off/092c-extra-pairs-through-twenty-nine.md),
including the 26-ray version above. If just nine bases miss
x then a private ray cannot have a sole extra neighbour
perpendicular to x. Such a private ray cannot share a
basis with x, since their common neighbour would then be a
mate. Select x and meet the other eight bases by 027c,
restoring this private ray if needed.

## 3. Counts and replay

[alternating31.py](alternating31.py) adapts the generator and
solver of 107r. The columns count path lists and partitions
before adding old pairs, records sent to the solver, search
nodes and branch rows. Counts include repeats and are summed
over s and q. No node needs an interval test.

| T | Path lists | Partitions | Records | Nodes | Branch rows |
|---:|---:|---:|---:|---:|---:|
| 11 | 2,718 | 622 | 728 | 7,132,885 | 5,585,408 |
| 12 | 17,098 | 66,475 | 108,226 | 34,429,287 | 26,300,242 |
| 13 | 65,007 | 1,194,898 | 2,926,370 | 64,004,310 | 47,128,457 |
| 14 | 190,616 | 5,575,010 | 21,473,574 | 72,344,795 | 45,645,831 |
| 15 | 420,423 | 7,988,583 | 47,164,814 | 54,411,178 | 23,060,067 |
| 16 | 610,515 | 3,695,855 | 29,849,798 | 16,393,356 | 3,552,664 |
| 17 | 517,187 | 590,216 | 4,637,509 | 1,002,339 | 94,492 |
| 18 | 233,098 | 39,330 | 129,944 | 4,221 | 94 |
| 19 | 49,053 | 1,014 | 426 | 0 | 0 |
| **Total** | **2,105,715** | **19,152,003** | **106,291,389** | **249,722,371** | **151,367,255** |

Use Bash with Python 3 and a C++20 compiler, assertions enabled.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/alternating31.XXXXXXXX")
python3 -B alternating31.py "$w" {11..19}
for t in {11..19}
do
    "$w/alt" "$t" stream | "$w/run$t"
done
~~~

One can split a row by s, replacing `stream` with
`stream 31 "$s"` for each s from 6 to min(12,25−T).
