# Eight independent units at weight twenty-three

Take distinct real rays in dimension three with positive
integer weights w. Use all perpendicularities, and let τ(v)
count all geometric bases through v. Write α for the largest
total weight of an independent choice.

**Theorem, computer-assisted.** If w ≥ τ pointwise and the
total weight is **23**, then α ≥ **8**. Thus for total
weight W ≤ 24 under this hypothesis, α ≥ ⌈W/3⌉ except
possibly at 19 and 22. Both exceptions occur. See
[073e](../three-colours/073e-nineteen-weighted-rays.md)
through 21, [107zs](107zs-degree-two-at-twenty-two.md)
for an example at 22, and use the ordinary 45° cap at 24,
with mean 24(1−1/√2) > 7.

In particular this reproves the repair at nine bases and
four arbitrary marks from [107zg](107zg-four-marks-repair.md).
It does not require prescribing any lists in the proof.

## 1. Saturation at 22 and a bound at 26

Suppose a system as above of weight 22 has no independent
eight. Every ray belongs to an independent seven. Indeed
increase its weight by one and apply the theorem. Also any
external ray y with **no two perpendicular old neighbours**
is compatible with an old independent seven. Add y with
weight one. It creates no triangle, so the resulting eight
has to include it. This works more generally if y creates
just one basis and both its old mates have w > τ.

Consequently, in **any** failure of five-mark repair at
nine bases, every available ray can be prescribed in
a choice hitting seven of the bases. Every external y with
no pair of perpendicular available neighbours can likewise
be prescribed alongside a choice hitting seven. Use the
weights of available rays. They count occurrences in all
lists and dominate τ since every all-available basis occurs.

At W = 26 a failure to find independent weight nine implies

    q(v) ≥ 2w(v)+1                  at every vertex,
    q(v) ≥ 2w(v)+2                  when w(v) ≥ 3,

where q is the total neighbour weight. Otherwise take v of
weight r, necessarily at most eight. Its non-neighbours
other than itself have weight at least 26−3r in the first
case and at least 25−3r in the second. They inherit w ≥ τ.
Using the theorem and the bounds through 24 gives at least
9−r there. In the first case the threshold 26−3r avoids
the exceptions, while in the second 25−3r is at most 16.
An exception above either threshold also gives enough by
integrality. If the remaining weight is 25 or more, the
45° cap supplies at least eight.

## 2. Only a doubled maximum remains at 23

Suppose W = 23 and α ≤ 7. By
[107zr](107zr-weight-twenty-three.md) and
[107zt](107zt-disjoint-bases-at-twenty-three.md) the maximum
weight is exactly two. Each vertex has degree at least three
and q(v) ≥ 2w(v)+2.

Choose a doubled X of greatest degree d among doubled rays.
Its d neighbours, the labels, include a disjoint pairs, with
a ≤ 2. Let H be the graph on the n remaining rays. As in
107zr §2,

    2(d−a) ≤ n ≤ weight(H) ≤ 15,          d ≤ 9.

Every vertex of H has at least two neighbours there, lies
on at most two triangles there, and H admits no independent
six since X can be added. Generate all such graphs up to
isomorphism without four-cycles.

Apply the enumeration of 107zr §2 with r = 2. Try all
assignments of weights one and two on H consistent with the
triangle bound. The total weight left for the labels must
be at least six. Check the maximum independent weight on
H by subset recurrence, requiring at most five. Try the
labels with their remaining weights. Their disjoint sets
of neighbours in H must respect the degree, triangle and
four-cycle constraints and the bounds on q. As in 107zr,
check the independence bound for every subset of labels
and its compatible vertices of H.

The signs are checked on H and on each full graph, the
intervals only on full graphs passing signs. The table
counts inputs H and presentations before isomorphism
on the full graphs.

| n | H | Full graphs | Signs pass | Intervals pass |
|---:|---:|---:|---:|---:|
| 3–11 | 3,599 | 0 | 0 | 0 |
| 12 | 14,706 | 14 | 0 | 0 |
| 13 | 45,271 | 28 | 0 | 0 |
| 14 | 58,324 | 467 | 1 | 0 |
| 15 | 20,024 | 1,422 | 0 | 0 |
| Total | 141,924 | 1,931 | 1 | 0 |

## 3. Replay

From this directory use Python 3, C++20 and nauty. Set N
as in 107zt §3. The [driver](weight23_low.py) uses the
source of 107zr and skips the interval check on H.
The extra option in the build of geng sets the allowed
maximum independence number to five and the allowed number
of triangles through one vertex to two.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/doubled23.XXXXXXXX")
cc -O3 -march=native -DWORDSIZE=64 -DMAXN=WORDSIZE -DPRUNE=small_alpha \
   -DDOUBLES -I"$N" "$N"/{geng,nauty,nautil,naugraph,schreier,naurng,gtools}.c \
   weight_prune.c -o "$w/geng"
python3 -B weight23_low.py --solver "$w/solve.cpp"
c++ -O3 -march=native -std=c++20 -I.. "$w/solve.cpp" -o "$w/solve"
python3 -B weight23_low.py --run "$w/geng" "$w/solve"
~~~

The last command checks the totals on full graphs and
rejects any survivor. Supplying standard geng instead
will increase the input counts only.
