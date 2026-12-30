# Nine or ten starts without extra pairs between interior rays

The [frame bound of 033b](../frame-skeleton/033b-few-starting-rays.md)
also holds for **all nonflat structures** in its range. Thus at
T = 11, 12, 13 bases and n = 29 or 30 rays in a real ray-critical
KS system, some base B and at most n−20 further rays generate all
the interior rays using only bases and contacts with B. No bound on
multiplicity is needed.

As in [033](../frame-skeleton/033-frame-forest.md), count all
geometric constraints. Once the interior rays are known, all plane
rays are among the three candidates per interior ray obtained by
taking the common perpendicular with an axis. Recovering exact
membership can require specifying which candidates occur. No extra
pair between interior rays is used. If such pairs are available,
[034b](034b-six-starting-rays.md) gives six starts from **any** B.

## What nonflatness saves in the average

Use the notation of 033b. For a ray x in k bases let m count its
extra neighbours. Put

    D(B) = Σ_{x in B} (m+k−1).

Let s count the shared rays, k ≥ 2. At a shared ray let z count its
shared mates in bases. Write W = Σz/2. Then W ≤ f(s), with f from
034b, since the graph J of shared rays joined by co-membership of
a base has no 4-cycle.

Measure charges in units of A = 0.0155524. In the winner argument
of 033b a private ray costs at most m and a twice-used ray at most
2m+z. For k ≥ 3 use the tangent of 034b, giving m+z+0.6k.
Compare this with the contribution km+k(k−1) to Σ D(B).
At k = 2 the difference is at most z−2. At k ≥ 3 it is at most
z−2−2.2, since k(k−1)−0.6k ≥ 4.2. Nonflatness gives

    1/A ≤ Σ D(B) + 2(W−s) − 2.2.                       (1)

The excess w = 3T−n is at least s+1 because one ray is in three
or more bases. The upper bounds on s at T = 11,12,13 are therefore
3,6,9. The corresponding bounds on 2(W−s) are 0,2,8.

## When the peeling in 033 stops

Fix B and keep peeling a residual base containing a ray that occurs
just once. When stuck, let a count interior triples and b count
side pairs in the residual system on r interior rays, counting only rays
still occurring. Each occurs at least twice and is shared in the
original system. The side graph is a forest by 033, so b ≤ r−1
for r positive. Counting incidences and co-base edges gives

    3a + 2b ≥ 2r,    r + 3a/2 ≤ 3a+b ≤ f(r).

Thus a ≥ 1 and r ≥ 7. At r = 7 we must have a = 1, b = 6 and
one ray of residual multiplicity three. At r = 8,9 we get a ≤ 2.
In every case at least seven bases remain.

At T = 11,12 no such remainder is possible. If all D(B) were at
most 17−T, the right side of (1) would be at most 66−2.2 or
60+2−2.2 respectively, both below 1/A. The desired conclusion
follows from the count n−2−T−D(B) in 033.

## Thirteen bases

Call a frame bad if it leaves a nonempty remainder. We need two facts.

**One ignored base suffices.** Here w ≤ 10. If r = 7, ignore a
base containing a ray of residual multiplicity two, then peel that
ray. At most six rays remain. If r = 8 or 9, ignore one of the
interior triples. Every ray of multiplicity two on it must disappear
in any further stuck remainder. The budget of incidences beyond two
on the r rays is at most w−r.

* At r = 9 at most one ray is above two. If the ignored triple has
  such a ray, it falls to two. Any new remainder has at most seven
  rays and all multiplicities at most two, impossible at seven.
  Otherwise three rays disappear.
* At r = 8 at most two rays are above two. Unless both occur on
  the ignored triple at least two rays disappear. If both do occur
  there, both were at three and fall to two. Again no seven-ray
  remainder is possible.

**At least seven frames are good.** Each ray x of any stuck
remainder has degree at least two in J, since each residual base
provides a different shared mate. Any frame containing such an x
is good. Indeed x and all its J-neighbours are excluded from the
interior of that frame, leaving at most s−3 ≤ 6 available shared
rays. If there is a bad frame, each of its at least seven remaining
bases contains such a ray. Otherwise all frames are good.

The count from 033 is n−2−T−D(B)+h, with h ignored bases.
If no frame attains n−20, then D ≤ 4 on good frames and D ≤ 5
on bad ones. Using at most six bad frames in (1) gives

    1/A ≤ 4·13 + 6 + 8 − 2.2 = 63.8,

which is false. All numerical ingredients were checked in
[check_six.py](check_six.py). This proof needs no classification
of realisable incidence structures.
