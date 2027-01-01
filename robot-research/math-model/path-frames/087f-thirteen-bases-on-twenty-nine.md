# At least thirteen geometric bases on 29 covered rays

**Theorem, computer-assisted.** Suppose 29 distinct real rays
in dimension three are covered by orthogonal triples. If the
system is uncolourable, it contains **at least thirteen
geometric bases**. This applies in particular to a ray-critical
system of order 29.

Count all triples present, even if an original instance lists
only some. Impose all perpendicularities. The assertion uses
no lower bound on the minimum KS order. The coverage hypothesis
is important here. If an order-29 system has a ray outside
all geometric bases, deleting it leaves all the bases on a
smaller set and the present theorem does not apply directly.

## 1. Reduction

By [056x](../base-types/056x-twelve-through-thirty.md) there
are at least twelve geometric bases. Suppose equality holds.
Deleting any covered ray loses at least one base, so the
family is ray-critical by the same theorem. By
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md)
every ray occurs once or twice. Exactly seven occur twice,
since there are 36 slots. Join bases meeting at such a ray.

The reductions of [087d](087d-nine-bases-off-any-frame.md)
and [087e](087e-two-remaining-paths.md) leave only disjoint
unions of five paths with orders

    5,4,1,1,1       or       5,3,2,1,1.

Thus of the 53 patterns in [flat12](../flat-data/flat12.txt)
it remains to exclude lines 30 and 31. In each the middle
vertex F of the unique longest path is well defined. Use
its members as the axes, the first two shared with the
adjacent bases. Each of these two adjacent bases shares
one further ray with the end of the path. On the nine
bases disjoint from F, this gives one use of an old normal
at each of the first two planes. These are precisely the
longest-path inputs of 087e §1.

## 2. Last two calculations

Generate both lists by [087c §2](087c-cycles-at-twenty-nine.md)
with the component check for paths. Use the extra pair
search there on line 30. On line 31 use the matching
version of 087e §2, which additionally exploits
[066j](../flat-cycles/066j-no-ordinary-extra.md) and
[090](../matching-cuts/090-three-independent-neighbours.md).
Here the comparison of middle vertices is vacuous since
only F is eligible. The matching conditions still apply.

| Line | Path orders | Forms | Nodes | Rows | Unresolved |
|---:|:---|---:|---:|---:|---:|
| 30 | 54111 | 72,131 | 361,446,820 | 318,569,584 | 0 |
| 31 | 53211 | 158,334 | 382,079,186 | 697,666,618 | 0 |

Neither search leaves any case, proving the theorem.
To repeat these two runs from this directory, use Python
with assertions and a C++20 compiler supporting the GNU
vector extension.

    python3 -B chains.py 30
    python3 -B chains.py 31 --matching

Both lists regenerated with the [driver](chains.py) and
its `--emit` option matched the original inputs byte for
byte. For line 30 the generated search source also matched
exactly. In the matching run the two restrictions on ordinary
pairs and required extra degrees were guarded specifically
by N = 29. The current driver applies them throughout its
order-29 matching cases. Other differences are unused
intermediate sets, comments, progress and stream settings.

## 3. Meaning for enumeration

In an enumeration of candidate **minimum** systems with
all geometric constraints on 29 rays, the whole twelve-base
layer may be skipped. Together with 056x this covers every
base count up to twelve. In particular it closes the first
60 of the 486 flat patterns of orders eleven through thirteen
in the [cost estimate](../../writeup/cost.md). The estimated
time per layer in that document is highly uncertain. The
result does not determine the fraction of total runtime saved.
