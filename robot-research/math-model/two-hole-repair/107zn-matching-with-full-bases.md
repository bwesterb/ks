# Two ordinary choices when every basis has a neighbour

Take thirty distinct real rays in dimension three with
all perpendicularities and exactly thirteen geometric bases.
Assume the family is covered, flat and uncolourable. Thus the
rays are ordinary in two bases or private in one. There are
nine ordinary and 21 private rays.

For an ordinary x let k(x) count bases omitting x with
a member perpendicular to x. Take two compatible ordinary
rays x,y. They hit four bases. In the nine others mark every
slot perpendicular to x or y. Let M count these marks and
ζ count ordinary rays perpendicular to x or y.

**Theorem.** There is such a pair with **M ≤ 5 and ζ ≤ 3**
in each of these situations.

1. Some x has k(x) ≤ 1.
2. Some x has only private neighbours and k(x) = 2, and
   there are at most seven perpendicular ordinary pairs.
3. Every basis has at least one ordinary ray, and every
   perpendicular pair of ordinary rays occurs together in
   a basis.

The first two cases allow extra ordinary pairs and give a
pair containing the indicated x. Their proofs are counting
arguments after the local bounds below. The third case uses
a finite check and allows **full bases**, with three ordinary
rays. [107ze](107ze-thirty-without-a-full-basis.md) already
treated systems without full bases even when some bases
have no ordinary ray.

**Consequence.** Every such pair extends to meet twelve
bases. For M ≤ 4 use
[107zg](107zg-four-marks-repair.md). At M = 5 there are
7−ζ ordinary rays remaining available, each twice. All
other ordinary rays are chosen, marked or in hit bases.
There are 22−(7−ζ) ≤ 18 distinct available rays, so apply
[107zf](107zf-all-failures-through-eighteen.md).
This includes extra ordinary pairs in the first two cases.

## 1. Counting neighbours when one choice is very cheap

The family is ray-critical since each deletion leaves at
most twelve bases on 29 rays, by
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
At each ordinary y, at least six bases avoid its perpendicular
plane by [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md),
so k(y) ≤ 5. For each y its neighbours have multiplicities
summing to 4+k(y). There are four mates in its two bases.
Thus k(y) is the number of ordinary neighbours plus the
number of neighbours beyond the mates.

An ordinary ray with at most one ordinary mate has a
neighbour beyond its mates, by
[046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
Hence if k(x) ≤ 1 then k(x) = 1 and x has only private
neighbours. In either of the first two cases write

    U = the other eight ordinary rays,
    J = the 4+k(x) private neighbours of x,
    a(v) = the number of neighbours of v in U.

For y in U let δ(y) = 5−k(y), and let λ(y) count its
neighbours in J, at most one. For x,y we have

    ζ = a(y),             M = k(x) + 5 − δ(y) − λ(y).

Indeed each common neighbour, necessarily private, costs
one mark less than in the separate counts. Its basis either
contains one choice or a single slot is counted twice.

Suppose no y gives both desired bounds. If a(y) ≤ 3 this
forces δ(y)+λ(y) ≤ k(x)−1. Also a(y) ≤ 4 always. Five
ordinary neighbours would force at least one neighbour
beyond the four mates and hence k(y) ≥ 6. At a(y) = 4 we
have δ(y)+λ(y) ≤ 1, since k(y) = 4 would require all its
neighbours to be ordinary.

**At most three y have a(y) = 4.** Otherwise take four such
vertices. Their induced graph has at most four edges by
absence of squares. Hence at least eight edges go to the
remaining four. Counting common neighbours inside U gives

    28 ≥ Σ_{y in U} binom(a(y),2) ≥ 4·6 + (8−4) = 28.

Equality forces the other four degrees to be two and every
pair to have a common neighbour inside U. For any y in U
the sum of a(v)−1 over its neighbours v in U must then be
seven. This is impossible since it sums an even number of
odd integers.

Let σ count perpendicular pairs among ordinary rays. Then

    Σ_{y in U} a(y) = 2σ,
    Σ_{private v outside J} a(v) = 72−4σ−Σ_{y in U} (δ(y)+λ(y)).

The second identity sums neighbour multiplicities at U,
then removes contributions from U and J.

* At k(x) = 1 the last sum of deficits and overlaps is
  at most three. Bound binom(a,2) below by 2a−3 on U
  and a−1 on the sixteen private rays outside J. Counting
  common neighbours of pairs in U now gives at least
  72−3−24−16 = **29**, impossible.
* At k(x) = 2 the sum is at most eight. Use a−1 on U and
  2a−3 on the fifteen private rays outside J. The resulting
  count is at least 2σ−8+2(64−4σ)−45 = **75−6σ**, already
  above 28 when σ ≤ 7.

This proves both assertions including the bound on ζ.

## 2. Full bases with no isolated basis

In the graph of bases joined at ordinary rays all thirteen
vertices have positive degree. The nine edges give total
degree eighteen, so at most two vertices have degree three.
Exclude extra perpendicular pairs between ordinary rays for
this part. With no degree-three vertex use
[107y §1](107y-no-isolated-basis.md).

For the remaining patterns apply exactly the counters and
whole-pattern tests of [107ze](107ze-thirty-without-a-full-basis.md).
When imposing k(x) ≥ 2 at all ordinary x, the justification
in §1 now handles both ends of a full-to-full edge as well.
If a low-k ray exists then it has no ordinary neighbour
and the required pair already exists.

Use the prefix and build instructions of 107ze, then run

    python3 -B few_marks30.py "$w" --full-no-isolate

The flag of [few_marks30.py](few_marks30.py) selects all
patterns with a full basis and no isolated basis among the
218 sorted graphs. All completed without candidates.

| Full bases | Patterns | Conflicts |
|---:|---:|---:|
| 1 | 10 | 430,606 |
| 2 | 5 | 876,139 |

The largest run used 867,471 conflicts, on pattern 216.
This leaves the matching question open in general when
both full and isolated bases occur or an extra ordinary
pair is present.
