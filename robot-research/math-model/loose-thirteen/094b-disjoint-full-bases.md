# Full bases are pairwise disjoint at thirteen

**Theorem, computer-assisted.** Suppose 29 distinct real rays in
dimension three have thirteen geometric bases and each ray occurs
in one or two of them. Impose every perpendicular pair. In an
uncolourable family, **two bases consisting entirely of twice-used
rays cannot meet**.

The hypothesis implies ray-criticality. Each ray deletion costs at
least one basis, so [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md)
colours the remaining family. In particular we may use
[094](094-two-loose-bases-at-thirteen.md).

## 1. Which bases to try

Join bases that share a ray. In this graph a full basis has
degree three. At such a vertex sort the degrees of its neighbours
and subtract one from each, giving its profile. Order profiles
by sum, then lexicographically. If two full bases meet, some
profile contains a 2. By 094 we can assume every profile has at
most one 2 and there are at most two isolated vertices.

* If the maximum contains a 2, root at a maximiser. Its profile
  is 002, 012 or 112.
* Otherwise the maximum is 011 or 111, since it is at least 002.
  Root instead at a full basis meeting another full basis. Its
  profile must be 002 or 012.

The second case matters since 011 outranks 002 and 111 outranks
012. Testing the maximum alone would miss three patterns in the
incidence list after the exclusions of 094.

Generate at the chosen root and test all possible extra pairs
as in 094 §§3–4. In the first case we can simply allow every
number of isolated vertices. In the second the version of
[flat.cpp](flat.cpp) built with ADJACENT computes the maximum
over the whole graph. Its score for a profile is 16 times the
sum plus four times the minimum plus the number of ones. On the
ten possible triples this has exactly the stated order. The
root scores 32 or 49 and the maximum must score 34 or 55.

## 2. Reproduction

Use Bash, Python 3 with assertions, and a C++20 compiler in this
directory.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-094b.XXXXXXXX")
python3 -B flat.py build "$w"
for k in 002 012 112
do
    python3 -B flat.py "$k" | "$w/flat" 22229 0 exec | "$w/run13"
done
for k in 002 012
do
    python3 -B flat.py "$k" | "$w/adjacent" 22229 -3 exec | "$w/run13"
done
python3 -B tally.py
~~~

| Root | Maximum | Words | Records | Nodes | Rows |
|---|---|---:|---:|---:|---:|
| 002 | 002 | 129 | 370,503 | 25,289,703 | 795,297,627 |
| 012 | 012 | 266 | 2,243,538 | 649,267,062 | 5,040,014,516 |
| 112 | 112 | 183 | 499,882 | 975,385,149 | 1,139,386,121 |
| 002 | 011 or 111 | 129 | 89,876 | 5,267,221 | 175,001,162 |
| 012 | 011 or 111 | 266 | 37,856 | 13,005,663 | 79,042,047 |

All five runs closed with zero interval tests and zero unresolved
cases. Rows are retained initial requirements, summed over the
records reaching that stage. The proof is independent of the
archived incidence list.

## 3. Size of the cut

[tally.py](tally.py) now reports **90 further exclusions** after
the 128 of 094. From the 426 flat patterns, 208 remain. The
maximum profiles 000, 001, 011, 111 account for 38, 40, 78, 52
respectively, grouping the cases with no full basis into 000.
Including [098a](../threefold/098a-counting-the-patterns.md)
leaves 2,497 of 9,388 thirteen-base incidence patterns on 29 rays
under these tests.

With the archives available use the --timing option. On the
same flat samples as 094 §6 the totals are as follows.

| Sample | Total | Removed by 094 | Additional here | Left |
|---|---:|---:|---:|---:|
| Initial timeouts | 10 | 3 | 2 | 5 |
| Clipped trials reaching the conflict cap | 143 | 40 | 26 | 77 |
| Weighted probes | 31 | 11 | 6 | 14 |
| Weighted probes, sum of estimates in hours | 884.69 | 314.91 | 280.84 | 288.94 |

The 67% reduction in the last row is specific to those probes.
They cover only twenty distinct incidence patterns.
