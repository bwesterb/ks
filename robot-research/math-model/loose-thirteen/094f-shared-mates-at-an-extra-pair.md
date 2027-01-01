# Which shared rays can have an extra pair?

Use 29 distinct real rays in dimension three, imposing all
perpendicularities and all thirteen geometric bases. Suppose
every ray occurs once or twice. Call the latter ordinary.
For an ordinary x let z(x) count its ordinary mates, the other
ordinary rays in its two bases. In the graph on bases, x is
an edge uv and z(x) = deg(u)+deg(v)−2.

**Theorem, computer-assisted.** In an uncolourable family every
perpendicular pair x,y of ordinary rays outside a common basis
satisfies

    max(z(x),z(y)) ≤ 2,      z(x)+z(y) ≤ 3.

This extends [094d](094d-internal-rays.md) to bases of degree
three as well. In particular any matching arbitrarily chosen
among the ordinary rays with z ≥ 2 gives independent choices.
A ray at a full basis with z = 3 has only private extra neighbours.

## 1. Counts in the frame

As in 094d use the missing third axis of the pair x,y. All four
bases on x,y give an old pair of mates, two pairs in each of
the corresponding planes. The nine bases off the frame have
at least four interior triples, using all four words. Each
ordinary mate contributes one side in its own plane, and each
plane supplies at most three sides. Thus z ≤ 3 and the two
counts sum to at most five.

The nonadjacent full bases of
[094e](094e-two-pendant-neighbours.md) permit these forms of
the old pairs in each plane. A digit below counts how many
members of one old pair are ordinary.

| Code | Two old pairs | z |
|---:|:---:|---:|
| 0 | 00 | 0 |
| 1 | 01 | 1 |
| 2 | 11 | 2 |
| 3 | 02 | 2 |
| 4 | 12 | 3 |

Hence up to exchanging x,y **exactly seven code pairs** need
exclusion for the stated bounds. These codes describe the
two old pairs separately, which matters for z = 2.

## 2. Checks

Use [inside.py](inside.py) as in 094d. Code 3 or 4 uses
both members of one old pair. Their side normals have opposite
signs. In exchanging rows preserve whether a member comes
from a pair used once or from a pair used twice. Thus a row
permutation preserves the two members of a doubly used pair
as a set. Old pairs of which one member is used can be permuted
together with their unused members. At code 3 there is room
for at most one new normal. At code 4 all three possible sides
in the plane are already specified. A new normal generally
can occur once or twice at the same sign. The residual solver
is unchanged from 094d. An additional pair in the plane normal
to the missing axis is tested for each opposite-sign pair
of normals as in [066j](../flat-cycles/066j-no-ordinary-extra.md).

Keep at most two isolated bases. For every full basis require
two pendant neighbours and no full neighbour. No test reaches
the interval step and no leaf remains.

| Code pair | Words | Visits | Records | Nodes | Branch rows |
|---:|---:|---:|---:|---:|---:|
| 34 | 1 | 5,491 | 650 | 1,650,912 | 1,109,436 |
| 24 | 2 | 12,038 | 2,097 | 7,191,941 | 4,773,564 |
| 33 | 3 | 91,496 | 17,420 | 13,080,281 | 9,008,556 |
| 23 | 10 | 382,201 | 127,010 | 139,100,753 | 94,048,957 |
| 14 | 8 | 540,055 | 41,185 | 22,668,640 | 14,746,673 |
| 22 | 16 | 399,671 | 217,685 | 286,359,445 | 190,839,645 |
| 04 | 22 | 4,515,376 | 131,346 | 2,227,357 | 1,378,178 |

Replay with Bash and a C++20 compiler from this directory.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ordinary.XXXXXXXX")
python3 -B inside.py build "$w" all
for k in 34 24 33 23 14 22 04
do
    python3 -B inside.py "$k" | "$w/inside" 22029 stream | "$w/run13"
done
python3 -B ordinary.py
~~~

The 04 check may equivalently use the build option `full`
as in the original run since code 4 entails a full basis.
The default build still gives the no-full-basis check in 094d.

## 3. Effect on the 78 incidence patterns

[ordinary.py](ordinary.py) counts possible pairs of ordinary
rays before adding any extra contacts. Disallow distances
one through three in the ordinary mate graph. A new pair at
distance two would supply an unlisted basis and one at distance
three a square. The counts are labelled pairs summed across the
patterns, before identifying automorphic choices.

| z of the ends | 29 patterns without a full basis | 49 with one or more |
|:---|---:|---:|
| 00 | 7 | 3 |
| 01 | 36 | 25 |
| 02 | 130 | 126 |
| 11 | 102 | 80 |
| 12 | 362 | 412 |
| 03, 13, 22, 23, 33 together | 145 | 700 |

The last row is excluded. It affects 23 of the first 29 patterns,
as in 094d, and all 49 of the second group. These are counts of
individual pair choices. They give no proportional runtime estimate.
