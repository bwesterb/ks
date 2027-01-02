# Thirty rays without a full basis

Take a covered flat system on thirty distinct real rays with
thirteen geometric bases and all perpendicularities. Call rays
in two bases ordinary and those in one private. Assume there is
no basis of three ordinary rays, and any perpendicular pair of
ordinary rays occurs together in a basis.

**Theorem, computer-assisted.** If the system is uncolourable,
there is an independent pair of ordinary rays x,y with

* **M ≤ 5**, counting slots in the nine missed bases
  perpendicular to x or y, and
* **ζ ≤ 3**, counting ordinary neighbours of x or y.

Every pair satisfying both bounds extends to an independent
selection meeting twelve bases, by
[090g](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md)
or [107zd §4](107zd-projecting-a-choice.md). Thus even with
isolated bases one can arrange that at least four repeated
rays remain available. The example of
[090h](../matching-cuts/090h-three-repeats-fail-on-thirty.md)
shows why ζ matters to this approach.

## 1. Patterns and counters

Join two bases at each ordinary ray. There are nine edges
since 39−30 = 9. There is no triangle or square in this graph
by uniqueness of common normals. Maximum degree is two, so we
have four paths, possibly including isolated vertices, and
possibly a cycle. The 30 patterns below include the seven
covered by the hand argument of
[107y §1](107y-no-isolated-basis.md). They are generated as
the maximum-degree-two part of the 218 graphs with 13 vertices,
9 edges, maximum degree three and girth at least five. Use
[check.py](../flat-data/check.py) and give each edge a ray,
filling other slots with distinct private rays.

Use the whole-pattern solver and counters of
[107v §§2–3](107v-five-marks-at-twenty-nine.md) with the
order set to thirty, nine ordinary rays and limit three.
In particular at x let k(x) count bases omitting x that
contain a neighbour of x. For compatible x,y with ζ ≤ 3
require k(x)+k(y) ≥ 6+r where r is the multiplicity of
their common perpendicular, or zero when absent.
This expresses failure of the mark bound since M is the
left side minus r.

The upper bounds on k and the private-ray counters in 107v
still apply by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
To justify k ≥ 2 at every ordinary ray in this test, use
107y §2. If k(x) ≤ 1, x has no ordinary neighbour and a
compatible pair **containing x** has M ≤ 5 by the argument
there. Every other ordinary ray has at most two ordinary
neighbours. So such a pair has ζ ≤ 2, a contradiction.
This uses ray-criticality, which follows from coverage and
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md)
since a ray deletion leaves at most twelve bases.

## 2. Check

All runs completed with no candidates. Two patterns required
over 1.5 million conflicts. They are numbers 51 and 127 in
the order of [few_marks30.py](few_marks30.py) on the full
218 graphs, sorted by component tuples.

| Isolated bases | Patterns | Conflicts |
|---:|---:|---:|
| 0 | 7 | 93,337 |
| 1 | 9 | 574,086 |
| 2 | 8 | 4,103,389 |
| 3 | 5 | 2,912,269 |
| 4 | 1 | 63,008 |
| Total | 30 | 7,746,089 |

Use the nauty and CaDiCaL installation prefix of
[032g](../flat-cost/032g-which-pairs-to-try.md).
The checker rejects capped runs and nonempty output.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/five-marks-30.XXXXXXXX")
python3 -B few_marks30.py "$w" --build "$prefix"
~~~
