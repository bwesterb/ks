# Degree sums up to thirteen at order twenty-five

**Result, computer-assisted.** Every uncolourable real system has
at least **26 rays**. This gives another route to a lower bound,
still below the bound from full graph enumeration. It uses the
classification of small sets of interiors and a search on at most
seventeen vertices for the incidence graph of repeated rays.

More precisely, suppose X is ray-critical, with every geometric
basis and pair imposed, and has 25 rays. We exclude

    Σ_{x in B} d(x) ≤ 13     for each basis B,
    d(x)+d(y) ≤ 10           for each extra pair xy.              (1)

Here d is degree in the full perpendicularity graph. By
[047f](../interior/047f-fourteen-interiors.md), **both** bounds
in (1) would have to hold. The three planes of a basis contain its
degree sum minus three distinct rays. For an extra pair, the two
planes perpendicular to its ends have no common ray in X and
contain their degree sum in distinct rays. In either case the
union of the planes of the frame contains at most ten rays.

## The incidence search

Orders below 25 have already been excluded by
[048d](048d-small-ray-counts.md) together with
[047c](../interior/047c-thirteen-interiors.md). Apply the argument
of 048d §§1–2 at order 25. Each ray has degree at least three, and
at most seven by (1), so occurs in one, two or three bases. For T
bases and h rays occurring three times we have

    3T + 2h ≤ 50,
    10⁷ ≤ 77762·13T − 1275612h.

In fact the first inequality still holds because every base
through a threefold ray has a private ray by (1). For the second,
the estimate on mixed bases and private rays of degree three in
048d uses only (1). With [036](../frame-average/036-ten-bases-always-colour.md)
these leave the following ranges.

| T | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|
| Maximum h | 0 | 1 | 2 | 3 | 2 | 1 |

Use one vertex for each basis and one auxiliary vertex for each
threefold ray. Represent twofold rays by ordinary edges and join
each auxiliary vertex to its three bases. As in 048d this graph
has girth at least five, maximum degree three, and no cubic
neighbour at an auxiliary vertex. It has T+h vertices and
3T−25+h edges.

Generate the possible graphs and choices of auxiliary vertices.
Restore the private rays, form the graph of pairs in bases and
reject squares. Branch on extra pairs blocking each remaining
choice of one representative per basis consistent at repeated
rays. Bound both degree sums by (1), allowing for the minimum
degree three. At a node where all choices have been blocked use
the same depth-one interval test as 048d. All such nodes fail.

## Reproduction

Use nauty `geng` with ordinary short graph6 output. The eleven-base
row costs most of the time and can be dropped using
[056p](../base-types/056p-eleven-bases-through-twenty-eight.md).
The full calculation below is independent of 056p.

```sh
set -eo pipefail
g++ -std=c++17 -O3 matchings.cpp -o /tmp/ks-matchings
for t in 11 12 13 14 15 16
do
    for h in 0 1 2 3
    do
        if (( 3*t+2*h <= 50 && h <= t-11 ))
        then
            printf '25 %d %d ' "$t" "$h"
            geng -qtfd0D3 "$((t+h))" "$((3*t-25+h))" | /tmp/ks-matchings 13 "$h"
        fi
    done
done
```

As in 048d the columns give n, T, h, input graphs, surviving
assignments of auxiliary vertices, immediate solutions, the zero
column for the optional price test, branch nodes and interval tests.
The last columns can depend on labelling.

```
25 11 0 91 91 0 0 1421666351 0
25 12 0 536 536 0 0 58090367 10
25 12 1 1346 974 0 0 742315 0
25 13 0 2330 2330 0 0 7618815 0
25 13 1 7551 3601 0 0 265244 0
25 13 2 24166 3298 0 0 13445 0
25 14 0 5978 5978 0 0 1958683 4155
25 14 1 26294 5708 0 0 86530 0
25 14 2 110551 3616 0 0 6562 0
25 14 3 446467 1893 0 0 1992 0
25 15 0 6046 6046 0 0 501217 174
25 15 1 40397 2330 4 0 10303 0
25 15 2 241498 610 3 0 777 0
25 16 0 1322 1322 0 0 12590 0
25 16 1 16138 64 0 0 110 0
```
