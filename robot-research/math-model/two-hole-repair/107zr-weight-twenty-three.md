# Weight twenty-three forces flatness

Take distinct real rays in dimension three with positive
integer weights w, total W. Use every perpendicular pair.
Let α be the greatest weight of an independent selection,
τ(x) the number of geometric bases through x, d(x) its
degree and q(x) the sum of its neighbours' weights.

**Theorem, partly computer-assisted.**

1. At **W = 20** we always have α ≥ 7, with no restriction
   on w relative to τ.
2. Suppose **W = 23**, w ≥ τ pointwise and α ≤ 7. Then
   all weights are **one or two**. Every vertex satisfies

       d(x) ≥ 3,                 q(x) ≥ 2w(x)+2.

   In particular the unweighted case has minimum degree four.
   If a vertex of weight two occurs, its non-neighbours
   other than itself have total weight at most fifteen.

An intermediate fact concerns the two weight-nineteen
exceptions of [073e](../three-colours/073e-nineteen-weighted-rays.md).
Any two external rays, each having no two perpendicular
old neighbours, are **jointly compatible with an old
independent six**. They need only be compatible with each
other if one also wishes to select both. The arithmetic test
proves there are always at least two such sixes.

The condition w ≥ τ holds for available rays of unhit bases,
weighted by the number of available occurrences, whenever
all geometric bases are used. The result at W = 23 leaves
the low multiplicities open. With the extra structure of
nine bases and four marked slots the stronger α ≥ 8 is
already known from [107zg](107zg-four-marks-repair.md).

## 1. Two local bounds

At W = 20, as in [107zh §§1–3](107zh-averaging-in-layers.md)
group all layers of the weights after generic rotations.
The sum over perpendicular pairs of the smaller weight
is at most M(20) = 42 by [104g](../projective-incidences/104g-perpendicular-pairs-through-twenty-three.md).
Thus α ≥ 20 p(42/10) > 6, using monotonicity and
p(68/15) > 3/10 in 107zh. This proves part 1.

Now use the hypotheses of part 2. If d(x) ≤ 2, lower the
weight of x and each neighbour by one. At least twenty
units remain, giving an independent seven by part 1.
Restore weights. If any lowered vertex is used we gain
one. Otherwise we adjoin x, again reaching eight.

Fix x of weight r, necessarily at most seven. Its
non-neighbours other than itself have weight
23−r−q(x), and still satisfy w ≥ τ on the restriction.
If q(x) ≤ 2r+1 this weight is at least 22−3r. For r ≥ 2
it is at most 21. By 073e it admits an independent weight
of at least 8−r, since even either exception at nineteen
admits six. Adjoin x for a contradiction.

For r = 1 the remaining weight is at least nineteen. By
part 1 and 073e the only case left is an exceptional
weighted system H of weight nineteen and q(x) = 3. Thus
x has three distinct neighbours, all of weight one. Take
two nonorthogonal ones u,v. Each of u,v is external to H,
and neither has two perpendicular neighbours there. Indeed
the four uncovered rays in either H are independent.
A perpendicular pair in H would have at least one covered
endpoint, already contained in as many bases as its weight.
An additional basis containing that pair violates w ≥ τ.

By the intermediate fact, u,v and an old independent six
supply weight eight. This proves the claimed bound on q.

### Verifying the intermediate fact

At an external ray take its set of neighbours in H. We
assume this set independent. No two members can have a
common neighbour in H by uniqueness of the common normal.
Try every set satisfying these two restrictions. For every
two sets, allowing equality, count the old independent
sixes disjoint from their union.

| Rays in H | Independent sixes | Neighbour sets | Least surviving sixes |
|---:|---:|---:|---:|
| 16 | 57 | 38 | 2 |
| 19 | 129 | 82 | 2 |

Run `python3 -B weight23.py` with assertions enabled.
The [checker](weight23.py) uses the graphs of 073e,
including its given integer masks for the nineteen-ray
example. The two sets need not be disjoint for this test.

## 2. Eliminating weights at least three

Follow [073e §3](../three-colours/073e-nineteen-weighted-rays.md#3-enumerating-from-the-non-neighbours).
Choose X of maximum weight r ≥ 3, breaking ties by maximum
degree. Call its d neighbours labels. They form a matching
of a pairs and d−2a singles, with a ≤ r. Again let H
consist of the n other vertices besides X and the labels.

Each vertex of H meets at most one label, by absence of
squares, and has at least two neighbours in H. Each
label has at least one neighbour in H, two if single.
Using §1 gives

    3 ≤ d ≤ 2(d−a) ≤ n ≤ weight(H) ≤ 21−3r.

In particular n ≤ 12. At r ≥ 6 there would be at most
seven vertices altogether, admitting a proper three-colouring
by [049zzd](../fields/049zzd-uncovered-fifteen.md).
Its heaviest class gives eight. Thus r = 3,4,5 and
d ≤ n/2+r ≤ 9.

Generate H with minimum degree two and no square. Try all
weights in [1,r] respecting w ≥ τ on H. Require maximum
independent weight at most 7−r there. Try all d and a
in the ranges, all label weights in [1,r] with total
23−r−weight(H), and the disjoint sets of neighbours in H
at the labels. As in 073e impose the triangle counts,
the absence of squares, degree at least three and the
independence bound, now **seven**, for every choice of
labels together with the remaining available vertices of H.
The upper degree bound d applies at every vertex of
weight r. Use q ≥ 2w+2 throughout. The geometric filters
are exactly those in 073e.

There are only **four** completed graphs before the final
sign test. All have n = 12 and nineteen vertices altogether.
All four fail the signs. The numbers of input H at n = 3
through 12 are respectively

    1, 0, 2, 4, 10, 30, 116, 546, 3162, 22849.

To replay from this directory use Python 3, C++20 and the
nauty `geng` generator on PATH. The source is made by
modifying [nineteen.cpp](../three-colours/nineteen.cpp).
The script checks each replacement site and rejects any
survivor.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/weight23.XXXXXXXX")
python3 -B weight23.py --solver "$w/solve.cpp"
c++ -O3 -march=native -std=c++20 -I.. "$w/solve.cpp" -o "$w/solve"
python3 -B weight23.py --run geng "$w/solve"
~~~
