# Three paths and at most one cycle after removing pendant bases

Use the hypotheses of [094b](094b-disjoint-full-bases.md). There
are 29 real rays in dimension three and thirteen geometric bases.
Each ray belongs to one or two of them. Join bases sharing a ray.
Call a basis full if each of its rays is in two bases.

**Theorem, computer-assisted.** If the system is uncolourable,
every full basis has a neighbour of degree one. Consequently
delete one such neighbour from each full basis. What remains is

* three disjoint paths, allowing a path on one vertex, and
* possibly one cycle of length five through nine.

The attachment points of the deleted leaves are nonadjacent
degree-two vertices of the remainder. There are at most three
of them. At most two of the paths are singletons.

## 1. Excluding the last profile without a pendant neighbour

There are ten shared rays and each gives one edge in the
intersection graph. The vertex degrees are at most three.
By [094](094-two-loose-bases-at-thirteen.md) at most two vertices
are isolated. By 094b the degree-three vertices form an
independent set. If one has no neighbour of degree one, its
neighbours all have degree two. Thus its profile is 111 in
the notation of 094b, and this is a maximum profile.

Root there. Generate the records and test all possible added
perpendicularities by 094 §§3–4. In the generator the option
−3 retains the systems with fewer than three isolated bases.
The test can retain some systems ruled out by 094b as well.
None survive.

| Profile | Words | Generator visits | Records | Nodes | Unresolved |
|---|---:|---:|---:|---:|---:|
| 111 | 264 | 4,307,711 | 3,071,795 | 2,473,445,334 | 0 |

No interval test was needed. For a replay from this directory
use Bash with assertions enabled in Python and C++.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-094c.XXXXXXXX")
python3 -B flat.py build "$w"
python3 -B flat.py 111 | "$w/flat" 22229 -3 exec | "$w/run13"
python3 -B tally.py
~~~

The counts here combine a prefix and a restart at record
2,460,000. The node counts agree at all 112 common checkpoints
through record 2,461,110. The replay above uses one stream.

## 2. Recovering the shape

Write f for the number of full bases. Their incident edges
are all different, so 3f ≤ 10. Deleting the chosen f leaves
keeps all other degrees unchanged except at the full bases,
which now have degree two. The remaining graph has maximum
degree two, with 13−f vertices and 10−f edges. It therefore
has exactly three path components counting isolated vertices.

Its girth is at least five. A triangle of bases with three
different shared rays makes each of its bases the basis of
those three rays. A four-cycle gives four distinct rays in
a four-cycle of perpendicularities. Neither is possible.
Three path components and at most two isolated vertices
require at least one edge off the cycles. Thus at most nine
edges are on cycles, giving the result.

## 3. Effect on enumeration

In the output of [tally.py](tally.py), remove the group
**remaining 111**. This eliminates another 52 patterns, leaving
**156 of 426** in this case and 2,445 of 9,388 overall when
combined with [098a](../threefold/098a-counting-the-patterns.md).
Of the 156, the groups 000, 001 and 011 have 38, 40 and 78.

The option `--timing` on the same archives as in 094b attributes
two of the initial timeouts, 22 clipped trials reaching the cap,
and four weighted probes totalling 91.17 estimated hours to 111.
Three initial timeouts, 55 clipped trials reaching the cap and
ten weighted probes totalling 197.78 estimated hours remain.
The weighted estimate has fallen by **78%** in this small sample.
It does not estimate the cost of the other incidence patterns.
