# All shared perpendicularities come from the thirteen bases

**Theorem, computer-assisted.** Use 29 distinct real rays in
dimension three with all perpendicularities and all thirteen
geometric bases. Assume every ray occurs once or twice. If the
system is uncolourable, **two twice-used rays are perpendicular
exactly when they belong to a common basis**.

Here a twice-used ray is ordinary, a once-used one is private,
and a full basis consists of three ordinary rays. This removes
the no-full-basis hypothesis of [094g](094g-no-extra-ordinary-pair.md).
In particular the graph induced by the ten ordinary rays is
exactly the line graph of the graph of bases.

## 1. The check with full bases

Assume a full basis is present. Use the same maximal extra
ordinary pair as in 094g. At each end count its ordinary mates
z in its two bases. First maximise the smaller of the two z's,
then the larger, then the sum of the k counts defined in 094g.
By [094f](094f-shared-mates-at-an-extra-pair.md) only five pairs
of z values need testing, namely 12, 11, 02, 01 and 00.

Use the codes of 094f to distinguish the two ways z = 2 can
arise. Code 2 means one ordinary mate at each old basis.
Code 3 means two at one and none at the other. In particular
the maximisation ties codes 2 and 3. **Both codes must be
tested at 12 and 02.**

The missing normal of the chosen pair gives the third axis.
Four old bases contain an axis, leaving nine disjoint from
the frame. As in 094g the first two planes both have sides.
If an end has z = 0 and no extra except the chosen pair,
remove that end and its four private mates. On the remaining
24 rays prescribe the opposite end at zero by
[093](../forced-one/093-two-wings-at-twenty-four.md), then put
back the removed end at one. This would give a colouring.

Generate as in 094f with the full-basis option, retaining only
patterns with at least one full basis and satisfying
[094e](094e-two-pendant-neighbours.md). Apply the two versions
of [ranked.py](ranked.py) from 094g. The large version covers
both versions of 12. The small version, including the two
additional tests from 094g §2, covers the other rows.

| Code | z values | Words | Visits | Records | Nodes | Branch rows |
|---:|:---:|---:|---:|---:|---:|---:|
| 13 | 12 | 32 | 7,478,973 | 1,398,349 | 197,329,675 | 134,560,763 |
| 12 | 12 | 88 | 15,135,032 | 1,299,190 | 274,785,291 | 184,595,195 |
| 11 | 11 | 152 | 79,627,292 | 5,729,131 | 203,417,577 | 140,331,402 |
| 03 | 02 | 34 | 18,016,727 | 1,563,463 | 13,243,028 | 8,690,369 |
| 02 | 02 | 94 | 35,538,880 | 2,554,656 | 38,543,789 | 24,989,126 |
| 01 | 01 | 280 | 258,359,416 | 12,067,485 | 59,891,267 | 38,339,508 |
| 00 | 00 | 148 | 143,851,670 | 2,668,748 | 3,387,459 | 1,286,911 |

The 27,281,022 records gave 790,598,086 nodes, with no
interval tests and no unresolved cases. As a
cross-check on coverage, split the fifteen unordered pairs
of codes into the seven rows above, the seven excluded in 094f
and code 44, which would require six sides instead of at most
five. The runs of the first two rows used the previous solver
with an unreachable branch for a plane missing all nine bases.
The last five rows used batches of words, checked with their
multiplicities against the unsplit inputs.

From this directory use Bash and a C++20 compiler.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
w=$(mktemp -d "$TMPDIR/ordinary-full.XXXXXXXX")
python3 -B ranked.py build "$w" full
for k in 13 12 11 03 02 01 00
do
    t=small
    if [ "$k" = 13 ] || [ "$k" = 12 ]; then t=large; fi
    python3 -B ranked.py "$k" | "$w/$t/gen" 22029 stream | "$w/$t/run13"
done
python3 -B matching.py
~~~

## 2. Maximum matchings with pendant neighbours

Let f count the full bases. In the graph on bases, at each
full vertex fix two pendant neighbours. Delete these three
vertices per full vertex. By 094e the deleted triples are
disjoint and the remaining graph is a union of paths and
possibly a cycle. Write o for the number of its odd components,
including isolated vertices. The maximum matching size ν in
the original graph satisfies

    13 − 2ν = f + o.

Indeed a maximum matching must cover every full vertex,
otherwise an incident pendant edge could be added. Exchange
its matched edge for the first fixed pendant edge. The exchanges
can all be made together since full vertices are nonadjacent.
The second fixed pendant vertex is then unmatched. After the
deletions the matching is maximum on what remains, losing
just one vertex on each odd component.

By the theorem, any matching gives independent ordinary rays.
Thus [097h](../six-choices/097h-five-at-twenty-nine.md)
forces f+o ≥ 3. This excludes patterns 364, 402, 406 and 420
in [flat13](../flat-data/flat13.txt) in addition to the 14
excluded by 094g. The small [matching.py](matching.py) check
also computes ν independently by trying the subsets of the
ten ordinary rays.

| Full bases | Excluded, ν = 6 | ν = 5 | ν = 4 |
|---:|---:|---:|---:|
| 0 | 14 | 15 | 0 |
| 1 | 4 | 20 | 3 |
| 2 | 0 | 10 | 8 |
| 3 | 0 | 0 | 4 |
| Total | 18 | 45 | 15 |

This leaves 60 of the initial 426 incidence patterns under
these tests. In all 60, a search can omit every extra-pair
variable with two ordinary ends. After imposing a maximum
matching of ordinary rays the remaining unhit bases are
pairwise disjoint, since otherwise the matching could grow.
There are three such bases in 45 cases and five in the other
15. Whether their private choices can be made compatible
with a particular matching still depends on the extra pairs.
