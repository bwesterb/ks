# Two prescribed rays and nine bases left through order thirty

**Theorem, computer-assisted.** Use every perpendicularity and
all T geometric bases of an uncolourable family of at most
thirty distinct real rays in dimension three. Suppose **T ≥ 13**.
Take any compatible pair x,y meeting all but nine of the bases.
Mark each slot of the other nine perpendicular to x or y,
counting each occurrence once. At **most five marks** imply
an independent selection containing **both x and y** and
meeting **all but one basis**.

This includes every pair satisfying the mark bound at T = 13
with two occurrences each, or three and one, regardless of
multiplicities elsewhere. In particular it removes the
restriction on ζ in [107zz](107zz-twelve-obstructions.md).

## 1. Counting the available rays

Suppose such an extension fails. Delete uncovered rays apart
from x,y. This cannot produce a colouring since one could
restore the deleted rays at zero. Let A be the h distinct rays
available in the nine missed bases after marking. Give each
its occurrence count as weight. Their full perpendicularity
graph has maximum independent weight at most seven. These
nine bases include all geometric bases on their union since
neither x nor y is in that union.

By [107zz](107zz-twelve-obstructions.md) and
[107zzb](107zzb-minimum-degree-through-twenty-two.md) there
are exactly five marks, h ≥ 20, and all 22 available slots
are on vertices of weight one or two and degree at least
three in A.

The mates in bases through x and y are all outside A.
The two sets of mates have at most one ray in common, hence

    30 ≥ N ≥ h + 2 + 2(T−9) − 1 ≥ 2T+3.

This already proves the theorem when T ≥ 14. More generally
**N ≤ 2T+2 suffices at any order**. At T = 13 we have
h = 20 or 21.

If just one of x,y occurs in a basis, say x, then x has
eight distinct mates. This forces h = 20, and all neighbours
of y are among the mates of x. Prescribe x by
[107zm](107zm-fifteen-bases-off-a-choice.md) and adjoin y,
a contradiction. We are left with four bases split 3+1
or 2+2 between x,y.

## 2. Finding A

Use [107zy §§1–3](107zy-nineteen-available-graphs.md)
with h in place of nineteen. Choose a doubled centre X
of maximum degree d among doubled rays. Remove X and its
d neighbours, called labels. Among the labels there are
a ≤ 2 disjoint pairs. The graph H of the n = h−1−d
remaining vertices has minimum degree two, since each
vertex of H sees at most one label. Conversely each label
needs two neighbours in H, or one if paired. Thus
2(d−a) ≤ n. The neighbours of X have weight at least
five by 107zzb §1, so d ≥ 4, or d ≥ 5 when h = 21.
Consequently 12 ≤ n ≤ 15.

Generate H and restore the weights and label neighbourhoods
as in 107zy. For an extra pruning test, take any independent
subset J of labels assigned so far. Restrict its compatible
vertices in H to those no longer eligible as neighbours of
any later label. Their maximum independent weight can be
added to the weight of J and a lower bound for compatible
weight among future labels. This sum is at most seven.
For the lower bound take all remaining label weight, losing
one for each wholly unassigned pair since there is at most
one other doubled ray. If a pair straddles the cut and J
contains its earlier end, lose at most two further units,
or just one when only unit weights remain.

With t triangles on available rays, use t lists of size
three, 13−2t pairs and t−4 singletons, as in 107zy.
There are no empty lists since each prescribed ray can
block only one slot per missed basis. Use the same tests
for real determinant signs and squared-cosine intervals.

| h | n | Inputs H | Graphs | Lists pass | Signs pass | Intervals pass |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 12 | 14,706 | 6,612 | 6,612 | 1,097 | 0 |
| 20 | 13 | 45,271 | 1,037,734 | 1,033,818 | 65,634 | 14 |
| 20 | 14 | 58,324 | 3,259,632 | 3,244,701 | 195,347 | 12 |
| 20 | 15 | 20,024 | 83,525 | 83,435 | 4,198 | 0 |
| 21 | 12 | 14,706 | 0 | 0 | 0 | 0 |
| 21 | 13 | 45,271 | 112,860 | 112,548 | 23,598 | 8 |
| 21 | 14 | 58,324 | 7,925,380 | 7,846,113 | 677,834 | 244 |
| 21 | 15 | 20,024 | 14,861,783 | 14,803,909 | 1,292,057 | 178 |

Apply the Petersen identity from 107zy §3, take one
representative of each remaining weighted isomorphism type
and enumerate all choices of the pair lists on each.

| h | Petersen exclusions | Representatives | List choices |
|---:|---:|---:|---:|
| 20 | 0 | 13 | 58 |
| 21 | 82 | 212 | 1,226 |

## 3. Restoring x,y and their neighbours

Every remaining ray is a neighbour of x or y. There are
seven or eight such rays. Place the four pairs of mates
around x,y, allowing one shared mate. Complete the neighbour
sets in all possible ways. If there is a further ray beyond
the mates, it must be used at least once as a mark. Up to
interchanging x,y the cases are

| Case | Common mate | Further contact | Assignments of five marks |
|:---|:---|:---|---:|
| A | No | None | 2,104 |
| B | No | x to a mate of y | 9,436 |
| C | Yes | x to one further ray | 13,803 |
| D | Yes | None | 8,859 |

Only D is possible at h = 21. Assign the five marked slots
to the neighbours in order, allowing reuse. At each choice
use its undistinguished pairs of mates in order of first
appearance, and likewise their ends. This concerns labels
of neighbours only, leaving the order of the lists fixed.

Form the mandatory graph by adjoining these contacts and
completing every listed basis. Discard invalid triples,
repeated edges of triples, squares and any extra triangle.
Test the determinant signs on the resulting graph.

For every sign survivor make a larger conflict graph. Add
**every still possible perpendicular pair simultaneously**.
The graph on A is fixed, as are both entire neighbour sets
of x,y. For any other potential edge omit it if the endpoints
already have a path of length two or three, since an extra
triangle or a square would result. If the enlarged conflict
graph admits an independent transversal of the thirteen
bases, it colours any actual realisation. For the remaining
cases use squared-cosine intervals on the mandatory graph
with depth four. All are excluded.

| h | Case | Trials | Graphs | Signs pass | Colourings found | Excluded by intervals |
|---:|:---|---:|---:|---:|---:|---:|
| 20 | A | 122,032 | 1,082 | 168 | 134 | 34 |
| 20 | B | 547,288 | 2,924 | 68 | 28 | 40 |
| 20 | C | 800,574 | 7,292 | 132 | 80 | 52 |
| 20 | D | 513,822 | 904 | 0 | 0 | 0 |
| 21 | D | 10,861,134 | 13,316 | 60 | 40 | 20 |

## 4. Replay

Use Python with SymPy, C++20 and assertions. Start with
the nauty geng build and directory w from
[107zy §4](107zy-nineteen-available-graphs.md#4-replay).
The [driver](twenty_plus.py) generates the solvers of §2
and the inputs for the [attachment test](attach_pair.cpp).
The sign test is enlarged to room for 31 vertices. In D
a spare isolated index is unused.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
python3 -B twenty_plus.py "$w" --build
for h in 20 21
do
    c++ -O3 -march=native -std=c++20 -I.. "$w/u$h.cpp" -o "$w/u$h"
    for n in 12 13 14 15
    do
        "$w/geng" -qfd2 "$n" | "$w/u$h" 2 2 > "$w/u${h}d$n.out"
    done
done
c++ -O3 -march=native -std=c++20 -I.. -I"$w" attach_pair.cpp -o "$w/attach"
python3 -B twenty_plus.py "$w" | "$w/attach" > "$w/left"
test ! -s "$w/left"
~~~
