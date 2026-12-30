# Counting base stars when at most thirteen degrees fit

**Theorem, computer-assisted.** Every uncolourable set of distinct
real rays in dimension three has **at least 24 rays**. At 24 rays
some orthogonal frame has exactly **thirteen** interior rays. The
frame can be taken from a base or from an extra perpendicular pair
completed to a frame. Thus a proof of fourteen interiors at order 24
would give **at least 25 rays**.

This is an independent route from [048](048-averaging-base-frames.md)
through base incidence and degrees. The lower bound itself is weaker
than the known one. It does not use a prior order exclusion or the
whole-graph enumeration of 030c.

## 1. Degree constraints at the two orders

After taking a ray-critical uncolourable subset, 048 gives n ≥ 23.
Use all geometric bases and pairs. We rule out n = 23,24 under

    Σ_{x in B} d(x) ≤ 13     for each base,
    d(x)+d(y) ≤ 10           for each extra pair xy.              (1)

These inequalities follow on 23 rays from
[047b](../interior/047b-twelve-forces-conway-kochen-or-peres.md).
At 24 they follow if each frame in the theorem leaves at least
fourteen interior rays. The reason is that the coordinate planes of
a base contain exactly its degree sum minus three rays in total.
For an extra pair the common normal is absent, so the two planes
normal to its ends already contain their degree sum in distinct
rays. By 047b no frame at either order can have fewer than thirteen
interiors.

A ray belongs to one, two or three bases since all degrees are at
least three and at most seven. Write h for the number of rays in
three bases. Each of their 3h incident bases is distinct and contains
a private ray of degree three by (1). Thus the number of mixed bases
s and private degree-three rays p₁ are both at least 3h, and the
private count satisfies p = 2n−3T+h ≥ 3h. Consequently 3T+2h ≤ 2n.

The winner estimate of 048 §3 gives

    10⁷ ≤ 77762·13T − 231628s − 347442h − 77762p₁
        ≤ 77762·13T − 1275612h.                                 (2)

Indeed, in 048 equations (2) and (4) use S equal to the sum of
thirteen minus the degree sum over bases. The right sides become
7T and T+p₁ respectively. Thus (6) there uses 13T in its first term
at either order. The coefficient of h uses L = Z = h and J = 3h.

By [036](../frame-average/036-ten-bases-always-colour.md) we have
T ≥ 11. At T = 11 (2) gives h = 0 and s ≤ 4. On 23 rays this was
excluded in 048 §4. On 24 rays there are nine edges on the graph of
bases. The number v of nonisolated vertices is at least eight, since
seven would have at most eight edges by counting paths as in 048b §2.
The degree sum 18 ≥ 3v−2s gives v = 8. If s = 3, five cubic vertices
induce at least six edges, impossible. If s = 4, two leaves and two
degree-two vertices remain besides four cubic vertices. These four
induce at least three edges, hence exactly three forming a tree. All
six slots at the other vertices join this tree. Each degree-two
vertex needs two neighbours at distance at least three in the tree.
At most one pair is eligible, and its repetition would form a square.

Thus (2) and the private count leave these values. The maximum h is
inclusive and all smaller nonnegative values are allowed in the check.

| n | T = 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|
| 23 | 1 | 2 | 2 | 0 | – |
| 24 | 1 | 2 | 3 | 1 | 0 |

## 2. A small graph for the incidences

Take one vertex per base. Put an edge for every ray used twice, and
for each ray used three times add an auxiliary vertex joined to its
three bases. The result is a simple graph of maximum degree three on
T+h vertices with 3T−n+h edges. No auxiliary vertex has a cubic
neighbour by (1), since 6+4+4 > 13.

There is no triangle or square. On base vertices alone this is the
usual girth argument. A triangle using an auxiliary vertex would
make two bases share two rays. For a square using one such vertex,
three bases meet pairwise at different rays. The three rays are
mutually perpendicular, forcing these bases to coincide. Two
auxiliary vertices in a square would again make two bases share
two rays.

Generate all graphs satisfying these restrictions and try every
choice of h auxiliary vertices among the cubic vertices with no
cubic neighbour. Read off all repeated rays and complete each base
with new private rays. Reject squares on rays. A colouring before
extra pairs is an exact selection, taking a ray once to cover all
its bases. List these by choosing an uncovered base and trying each
of its rays with no already covered base.

Forbid blocking any selection by a new pair at distance at most three
as in [048c §1](048c-high-base-counts.md). Branch as in §3 there on
the first new pair blocking an uncovered selection. Use (1) at every
step. A new pair consumes one degree at each end. In the first sum
count every ray as having at least degree three. If every selection
has been blocked, check the perpendicularities found so far by the
[squared-cosine interval test](../squared_intervals.hpp) at depth one.
This test allows coincidences at nonedges and uses only necessary
conditions on the retained perpendicularities, as explained in 047b.
All terminal cases are refuted, so additional pairs cannot help.

## 3. Reproduction

Use [matchings.cpp](matchings.cpp) and nauty `geng` with ordinary
short graph6 output. The proof uses the coverage of the indicated
classes by `geng`.

```sh
set -eo pipefail
g++ -std=c++17 -O3 matchings.cpp -o /tmp/ks-matchings
for n in 23 24
do
    for t in 12 13 14 15 16
    do
        for h in 0 1 2 3
        do
            if (( 3*t+2*h <= 2*n && h <= t-11 ))
            then
                printf '%d %d %d ' "$n" "$t" "$h"
                geng -qtfd0D3 "$((t+h))" "$((3*t-n+h))" | /tmp/ks-matchings 13 "$h"
            fi
        done
    done
done
```

Columns are n, T, h, input graphs, surviving assignments of auxiliary
vertices, immediate solutions, the zero column for the optional price
test of 048c, branch nodes and interval tests. The last columns can
depend on labelling.

```
23 12 0 720 720 0 0 289916 0
23 12 1 2330 1037 0 0 15314 0
23 13 0 1264 1264 0 0 87638 1104
23 13 1 5978 1038 0 0 4497 0
23 13 2 26294 623 0 0 868 0
23 14 0 813 813 5 0 10440 98
23 14 1 6046 203 2 0 532 0
23 14 2 40397 39 4 0 38 0
23 15 0 82 82 0 0 719 26
24 12 0 703 703 0 0 3168015 0
24 12 1 1962 1183 0 0 115404 0
24 13 0 2082 2082 0 0 688008 0
24 13 1 7926 2512 0 0 38079 0
24 13 2 29151 1964 0 0 4056 0
24 14 0 2926 2926 0 0 161861 161
24 14 1 16182 1688 0 0 9025 1
24 14 2 83112 691 8 0 945 0
24 14 3 397815 242 7 0 241 0
24 15 0 1149 1149 0 0 35005 14
24 15 1 10984 144 11 0 333 0
24 16 0 49 49 10 0 190 0
```
