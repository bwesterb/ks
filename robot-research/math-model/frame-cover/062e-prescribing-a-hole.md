# A prescribed hole on thirty covered rays

Use the graph of all perpendicular pairs of n distinct real rays
in dimension three. A proper labelling gives different labels
to perpendicular rays, using three labels. A hole is a ray left
unlabelled. A ray is covered if it occurs in a geometric basis.

**Theorem, using one computer-assisted integral.**

1. On 29 rays, if at least twenty are covered then two holes
   suffice. When all are covered the mean count of holes in
   the construction is at most **2.977022**.
2. On 30 covered rays one can prescribe **any** ray as a hole
   and then at most two other holes suffice. Equivalently
   every proper subset admits a proper three-labelling with
   at most two holes.
3. On 30 covered rays with at most 68 perpendicular pairs,
   two holes suffice on the entire set.

In particular, if some covered family on 30 rays needs three
holes then it is **vertex-critical for this property**. This
conclusion applies even if some of the pairs are irrelevant to
a KS contradiction. It does not assert such families exist.

The only angular calculation needed is [062d §§1 and 6](062d-two-holes-through-twenty-nine.md).
The improvement comes from the pair counts
[104b](../projective-incidences/104b-triangles-and-quadrilaterals.md)
and [104c](../projective-incidences/104c-seventy-two-by-pentagons.md).
Part 2 already follows with the shorter 104b.

## 1. When a degree-five ray costs extra

Use the random frame of 062d. Label by the largest absolute
coordinate, then erase a ray if some perpendicular neighbour
with the same label has a smaller sum of its two other absolute
coordinates divided by its largest one. Ignore ties of
probability zero. Consider the gaps in the circle of neighbours
at one ray, in degrees, with circumference 180.

By 062d the erasure probability is at most the sum of U on the
gaps, where U is concave and constant above 90°. In units of
10⁻¹² use the following upper bounds. The table comes from
[loss_arcs.cpp](loss_arcs.cpp) alone.

    a = 48,044,674,420      for 2U(45°),
    b = 54,845,757,597      for 3U(30°),
    c = 105,239,533,465     for 5U(36°),
    p = c−a−b = 2,349,101,448.

The bound d U(180°/d) by Jensen is concave as a function
of positive d. For d = 4,6 its endpoint estimates are 2a,2b.
Hence for integer d other than five use

    B(d) = (6−d)a+(d−4)b.

For clarity about rounding when extrapolating, the displayed
line is strictly above the Jensen estimate at 3 and 7, as
verified below. Concavity then gives all integer d ≤ 3 and
d ≥ 7. Degree zero costs zero.

At degree five call a ray exceptional if **every two
consecutive gaps sum to less than 90°**. Otherwise take two
consecutive gaps of sum s ≥ 90°. The cost is at most

    2U(s/2) + 3U((180°−s)/3) ≤ 2U(45°) + 3U(30°).

This follows by concavity, moving length from the larger
entries to the smaller ones. In particular every covered
degree-five ray satisfies the bound B(5). Its two mates split
the circle into two halves and one half contains at most two
gaps. An exceptional ray can therefore occur only outside the
bases. Give it the bound B(5)+p.

If m counts all perpendicular pairs and u counts the
exceptional rays, the mean number of holes is at most

    [2na + (2m−4n)(b−a) + up] / 10¹².                            (1)

## 2. Applying the pair limits

At n = 29 use m ≤ 72 by 104c. We obtain

    2.977021445316 + 0.002349101448 u.

Even u = 9 gives 2.998163358348. In particular this proves
part 1. More generally, to need three holes at 29 one must
meet the following thresholds.

| m | 72 | 71 | 70 |
|---|---:|---:|---:|
| Uncovered exceptional rays at least | 10 | 16 | 22 |

At m ≤ 68 even u = 29 suffices for two holes. At m = 69
there can be at most 27 degree-five rays by the degree
sum, and u = 27 suffices.

Now take 30 covered rays and remove a prescribed ray of
degree d. At most d others lose coverage. The remaining
number of pairs is at most min(73,76−d) by 104b alone.
Substitute in (1) with n = 29 and u ≤ d. The resulting
bound increases up to d = 3 and decreases thereafter, since
2(b−a) > p. Its maximum is

    (28a + 30b + 3p) / 10¹² = 2.997670916014.

This proves part 2. With 104c the maximum occurs at d = 4
and improves to 2.986417851108. Finally (1) at n = 30,
u = 0 and m = 68 gives 2.991497796032, proving part 3.

## 3. Replaying the constants

Use a C++20 compiler supporting signed 128-bit integers
and Python with assertions.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-062e.XXXXXXXX")
c++ -O3 -std=c++20 loss_arcs.cpp -o "$w/arcs"
"$w/arcs" 11 > "$w/q"
python3 -B - "$w/q" <<'PY'
import sys
q = dict(tuple(map(int, row.split())) for row in open(sys.argv[1]))
a, b, c = 2*q[720], 3*q[480], 5*q[576]
assert (a, b, c) == (48044674420, 54845757597, 105239533465)
assert 3*q[960] < 3*a-b
# Upper tangent at 30 degrees evaluated at 180/7 degrees.
# Use the right secant as a lower bound on the derivative.
assert 7*q[480]-480*(q[481]-2-q[480]) < 3*b-a
p = c-a-b
for n, m, u in ((29,72,9), (29,71,15), (29,70,21),
                (29,69,27), (29,68,29), (29,73,3), (30,68,0)):
    bound = 2*n*a + (2*m-4*n)*(b-a) + u*p
    print(n, m, u, bound)
    assert bound < 3*10**12
PY
~~~

The secant correction uses the two-unit enclosure in 062d §6.
The coefficient 480 is seven times the distance in sixteenths
of a degree from 30° to 180°/7.
