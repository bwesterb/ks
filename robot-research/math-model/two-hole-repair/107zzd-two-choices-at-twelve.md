# Two prescribed rays and nine bases left at twelve bases

**Theorem, computer-assisted.** Use every perpendicularity and
all T geometric bases of an uncolourable family of at most
thirty distinct real rays in dimension three. Fix any two
compatible rays x,y meeting all but nine bases. Mark each
slot in those nine bases perpendicular to x or y, counting
each occurrence once. At **most five marks** imply that
an independent selection containing **both x and y** meets
all but one basis.

This removes the last restriction on T in
[107zzc](107zzc-two-choices-at-thirteen.md).

## 1. The remaining attachments

By [056x](../base-types/056x-twelve-through-thirty.md)
and 107zzc only T = 12 remains. There are exactly thirty
rays, all covered, and removing any ray allows a colouring
by [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
By [056ay](../base-types/056ay-ten-bases-away-from-every-ray.md)
every ray has multiplicity r equal to one or two. Call
these private and ordinary respectively. The three bases
hit by x,y split 2+1, say x ordinary, y private. There
are four other mates at x and two at y. There must also
be a neighbour of y outside its basis by criticality.

Assume failure as in 107zzc §1. Again five marks are
necessary. There are h = 20, 21 or 22 available rays A.
Every other ray apart from x,y is a neighbour of at least
one of them. There are 28−h such neighbours. Begin with
the pairs of mates, then assign extra neighbours to x,y.
They share at most one neighbour in all. Assign the five
marks to neighbours, requiring that each occurs once or
twice in total. Order indistinguishable labels by first
use as in 107zzc, including any extra neighbours exclusive
to the same choice.

Use the following tests. A pair is extra if it is
perpendicular and lies in no basis. Put

    k(v) = Σ_{w ⊥ v} r(w) − 2r(v).

* On every extra pair uv at least one end is private by
  [066k](../flat-cycles/066k-no-ordinary-extra-through-thirty.md),
  and k(u)+k(v) ≤ 8 by
  [056n §4](../base-types/056n-two-threefold-rays.md).
* At every vertex k(v)+r(v) ≤ 6 by
  [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
* For every basis of ordinary rays there is an ordinary ray
  nonorthogonal to all three by
  [056av](../base-types/056av-ordinary-interiors.md).

Apply the first two tests at x,y as far as the neighbours
and their multiplicities are known. The following counts
include the bounds on the two neighbour weight sums and
the prohibition on extra ordinary neighbours of x.

| Type | Shared neighbour | h = 20 | h = 21 | h = 22 |
|---:|:---|---:|---:|---:|
| 0 | None | 690 | 255 | 0 |
| 1 | Mate at both | 745 | 750 | 180 |
| 2 | Mate at x only | 2,310 | 1,350 | 180 |
| 3 | Mate at y only | 480 | 150 | 0 |
| 4 | Extra at both | 570 | 120 | 0 |

## 2. The case of 22 available rays

At h = 20 or 21 take the 58 and 1,226 list assignments
of 107zzc §2. At 22 all available rays are private, so
the t triangles of A are disjoint. They give t lists of
size three. The 13−2t pairs must form a matching on the
other 22−3t vertices, with the remaining t−4 vertices
as singletons. Again 4 ≤ t ≤ 6.

The graph on A has minimum degree at least three by
[107zzb](107zzb-minimum-degree-through-twenty-two.md) and
at most 48 edges by
[104g](../projective-incidences/104g-perpendicular-pairs-through-twenty-three.md).
As in [107zt §1](107zt-disjoint-bases-at-twenty-three.md)
the sum of degrees on any triangle is at most thirteen
since its external neighbours are independent. In
particular the minimum degree d is three or four. Choose
a vertex X of degree d, preferring one on a triangle.
At d = 4 this preference is always possible by the same
bound. Break ties by minimising

    Σ_{u ⊥ X in A} 8^deg(u).

A vertex of degree D has D neighbours with at most one
pair among them. Outside that star there are only 21−D
vertices, each seeing at most one neighbour of the centre.
Hence (d−1)D−2 ≤ 21−D, giving D ≤ 7, or D ≤ 5 at d = 4.

Generate the n = 21−d vertices H away from X and its
neighbours. Use nauty geng with the pruning of 107zt.
Require no square, disjoint triangles, minimum degree
at least d−1 and maximum degree at most seven or five
as appropriate. There can be no independent seven, since
we could add X. Use the real determinant signs on H.

Insert X and its neighbours as in 107zt §2, now allowing
the above degree ranges. The sets of neighbours in H of
these d labels are disjoint. Their members cannot have a
common neighbour in H within one set. The sets at two
paired labels have no edges between them. An unpaired
label can complete a new triangle only from two vertices
previously in none. If X has degree three outside all
triangles, require every triangle vertex to finish with
degree at least four.

Check the independent weight bound of seven on A. For
pairs of nonadjacent labels store the independent sixes
of H compatible with each separately, requiring their
intersection empty. For three independent labels rule
out a compatible five directly. At d = 4 two labels
form a pair, so this suffices. Apply the tie test and
require a matching for the pair lists, then test signs
on A. Enumerate all suitable matchings on survivors.

| n | Inputs H | H passing signs | Full graphs | Tie and matching | Signs pass |
|---:|---:|---:|---:|---:|---:|
| 17 | 1,048,738 | 903,263 | 2,101,467 | 773,702 | 314 |
| 18, X in triangle | 2,870,131 | 2,460,696 | 369,180,853 | 100,283,851 | 22,398,463 |
| 18, X outside | Same | Same | 675,987 | 440,113 | 1,077 |

The full counts are before isomorphism. They include
only the edge bound and the bound on t in addition to
the insertion tests. The numbers of list assignments
for n = 17 and 18 are 886 and 64,034,868 respectively.

## 3. Testing colourings on the joined graph

Join A to the attachments of §1 as in 107zzc §3. At
h = 22 the six neighbours of x,y are five ordinary rays
and one private ray. First group assignments by which
mark, if any, belongs to that private ray. This fixes
the neighbour weight lower bounds at every vertex of A.
For each group apply the k bounds of §1 within A before
making any joins. Include all contributions from the
marks of each list, exempting the edges of pair lists
from the extra-pair test. This explains the reduction in
trials at h = 22.

After the graph tests of 107zzc and all three tests of
§1, start a search for further perpendicular pairs.
Only pairs involving a neighbour of x or y are undecided.
As in 107zzc, no further pair can involve x,y themselves,
form a triangle or create a square. Maintain the k and
extra-pair bounds whenever a new pair is considered.

Test the real determinant signs at each node. Among
independent selections meeting all twelve bases in the
present graph, choose one minimising the number of
still possible extra pairs internal to the selection.
If zero, it colours any actual realisation. Otherwise
branch on a pair that blocks it, excluding all earlier
options in subsequent branches. Every uncolourable
realisation requires one of these pairs. **No node
passing signs lacked a selection**, so no final interval
test was needed.

The sign column counts initial graphs passing signs,
the branching column how many of these needed further
pairs. The node count includes the initial graphs.

| h | n | Type | Trials | Graphs | Signs | Branching | Nodes |
|---:|:---|---:|---:|---:|---:|---:|---:|
| 20 | All | 0 | 40,020 | 744 | 302 | 146 | 942 |
| 20 | All | 1 | 43,210 | 2,296 | 868 | 470 | 3,209 |
| 20 | All | 2 | 133,980 | 2,698 | 600 | 328 | 3,362 |
| 20 | All | 3 | 27,840 | 510 | 180 | 86 | 622 |
| 20 | All | 4 | 33,060 | 666 | 116 | 82 | 1,046 |
| 21 | All | 0 | 312,630 | 1,341 | 268 | 74 | 1,429 |
| 21 | All | 1 | 919,500 | 17,817 | 694 | 339 | 18,262 |
| 21 | All | 2 | 1,655,100 | 7,582 | 319 | 124 | 7,776 |
| 21 | All | 3 | 183,900 | 710 | 21 | 4 | 714 |
| 21 | All | 4 | 147,120 | 848 | 18 | 6 | 856 |
| 22 | 17 | 1 | 22,968 | 120 | 0 | 0 | 120 |
| 22 | 17 | 2 | 22,680 | 1,800 | 0 | 0 | 1,800 |
| 22 | 18 | 1 | 58,369,092 | 77,654 | 550 | 132 | 77,788 |
| 22 | 18 | 2 | 9,474,480 | 400,740 | 6,996 | 3,292 | 404,724 |

## 4. Replay

Use Python with SymPy and assertions. Start with the outputs
and directory w of [107zzc §4](107zzc-two-choices-at-thirteen.md#4-replay).
Build the geng of [107zt §3](107zt-disjoint-bases-at-twenty-three.md#3-replay)
as `"$w/geng23"` with the original options in that note.
The [driver](twelve_choices.py) adapts the previous solver
and adds [these tests](limits_twelve.inc) for both lower
sizes and the [case of 22](unit22.cpp).

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
python3 -B twelve_choices.py "$w" --build > "$w/pat22"
c++ -O3 -march=native -std=c++20 -I.. -I"$w" "$w/attach12.cpp" -o "$w/attach12"
c++ -O3 -march=native -std=c++20 -I.. -I"$w" unit22.cpp -o "$w/solve22"
python3 -B twelve_choices.py "$w" | "$w/attach12" > "$w/left12"
"$w/geng23" -qfd3D5 17 > "$w/h17"
"$w/geng23" -qfd2D7 18 > "$w/h18"
cat "$w/pat22" "$w/h17" | "$w/solve22" > "$w/left17"
cat "$w/pat22" "$w/h18" | "$w/solve22" > "$w/left18"
for i in 12 17 18
do
    test ! -s "$w/left$i"
done
~~~
