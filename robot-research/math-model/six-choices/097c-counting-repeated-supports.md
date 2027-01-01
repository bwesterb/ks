# Six choices missing one basis allow at most eighteen bases through order thirty

**Theorem, computer-assisted.** Let X be a ray-critical KS
family of N ≤ 30 distinct real rays in dimension three,
imposing all geometric bases and pairs. Suppose six independent
rays S meet all but one basis F. Then the number T of bases
satisfies **T ≤ 18**. There is no assumption on where the
members of S lie relative to F.

Thus at nineteen bases and above in such a family every
selection missing just one basis has at least seven members.
Without criticality, if six suffice then there is a critical
subset still containing all six rays and F, and that subset
has at most eighteen bases, as in
[097b §1](097b-six-blockers-through-thirty.md).

## 1. Counting common perpendiculars that serve in bases

Call the members of S centres. Each of the T−1 hit bases
has exactly one centre. For a ray y outside S define its
**support** B(y) to be the centres with which it shares a
basis. Let u count the empty supports, necessarily on F since
every ray belongs to a basis. For every unordered pair of
centres at most one support contains the pair by uniqueness
of the common perpendicular.

This gives a variant of the counting identity of 097b that
does not depend on any extra pairs. Write P for the sum of
|B|−1 over supports of size at least two, called repeated
supports. We have

    P = 2T+4−N+u ≤ 15,
    N+11−2T = u + w + Σ binom(|B|−1,2),                         (1)

where w counts the pairs of centres in no support, and the
last sum again uses only repeated supports. Indeed there are
N−6−u nonempty supports and 2T−2 support incidences. Also
Σ binom(|B|,2) = 15−w. This proves (1).

In particular T ≤ 20. At T = 20 only one unit on the right
of (1) is affordable. If T = 19 there are at most three.

A second consequence is a lower bound on **projected right
angles**. In the bases through each centre c, pair up the
two noncentral slots. There are at least

    Σ |B| − (T−1) ≥ 5T−2−3N+3u                                  (2)

pairs of repeated supports, summing over repeated supports
only. For the inequality write Σ |B| as 2P − Σ(|B|−2) and
use (1). For each such pair y,z at c take any
a in B(y) other than c, and any b in B(z) other than c.
These are different, and with unit representatives

    a·b = (a·c)(c·b).                                             (3)

Indeed the projections to the plane of y,z lie along z and y.
Thus |a·b| is strictly smaller than both overlaps on the right.
The same unordered triple cannot arise from two different
matched pairs, by this strictness and uniqueness of the common
perpendiculars. At T = 20 we already need eight such angles.

## 2. Listing the supports and their matchings

Use [support.py](support.py). For each P up to 15 and each
u in 0 through 3 keep the corresponding N in 26 through 30
by [048f](../frame-budget/048f-twenty-five-rays.md).
Choose an arbitrary collection of supports of size at least
three, removing their pairs from the fifteen available pairs.
Choose the necessary number of two-element supports from
the remaining pairs. Retain one list per orbit under all
permutations of the six centres. Counting also N and u gives
four records for T = 20 and thirty-nine for T = 19.

[support_frames.cpp](support_frames.cpp) starts with one
vertex per repeated support and joins it to all its members.
At a centre c at most five such vertices occur because the
other centres used there are all different. Choose any
partial matching among these vertices, joining each matched
pair. Test the strict comparisons from (3) for cycles.
Any insertion creating a four-cycle is impossible. A graph
edge may have only its designated triangle, since two rays
have only one common perpendicular.

For symmetry reduction keep the least matching description
under permutations preserving the repeated supports. Each
centre contributes the number of matches, then the sorted
pairs of support masks, with pairs themselves sorted. We
compare an initial segment only as far as the transformed
entries are already fixed. Test the path signs of §4 on the
graph after matching.

Give each unmatched incidence a fresh singleton support
as partner. Complete the T−1 hit bases by distributing
any necessary further pairs of singleton supports among
the centres. This is exhaustive up to renaming the new
vertices. Every centre occurs, since otherwise
[064zzh](../island-skeleton/064zzh-six-for-one-miss.md)
would suffice. The graph so far lists just basis incidences.
We check path signs again.

This leaves u empty supports. Choose F among all noncentres,
including those u vertices. Its axes have mutual distance
at least four before adding F, allowing infinite distance.
Otherwise we would reuse an edge in two triangles or create
a further triangle or a square. Impose F and its path signs.

## 3. Other edges

Use [support_edges.hpp](support_edges.hpp). The degree d
and multiplicity r satisfy the following bounds.

* d ≤ N−19 by
  [030c](../active-extension/030c-eighteen-nonorthogonal.md).
  The earlier bound suffices here. Use r ≤ T−10 by
  [056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
* Require d ≥ 2r+1 at a private ray or one with at most
  one shared mate by
  [046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
* Each basis has degree sum at most N−12 and each extra
  perpendicular pair has degree sum at most N−15 by
  [047f](../interior/047f-fourteen-interiors.md).
  Use the larger of current degree and required degree in
  computing lower estimates of these sums.

Allow additional edges only at distance at least four and
never between two centres. Use three sources of necessary
disjunctions of edges.

1. An unmet degree requirement needs another available neighbour.
2. Each axis of F needs a blocker in S. If there is exactly
   one at present, say c, then it needs another unless some
   basis through c can have **both** other slots blocked by
   centres different from c. Indeed if c alone blocks the
   axis, we can drop c and select the axis. To fill each
   remaining unhit basis at c, choose an unblocked mate if
   one exists. A mate perpendicular to the new axis would
   already lie in a basis with it and c. Mates in different
   pairs in the same plane are mutually compatible.
3. Search for an independent selection meeting all current
   bases. It must contain some additional edge of any
   uncolourable completion. Prefer a selection with few
   available edges. None available discards the branch.

Branch on a shortest disjunction found, excluding earlier
alternatives. A terminal graph occurs when these degree
and blocker requirements are met and there is no independent
selection hitting all bases. It is enough to exclude placements
of the graph as it stands, allowing further perpendicularities.
For this use [squared_intervals.hpp](../squared_intervals.hpp)
at depth eight. No graph remains.

## 4. Checking path signs after each insertion

Use the equations of
[057zzaj §1](../path-signs/057zzaj-signs-and-rank.md),
which apply to partial graphs too. A wedge i,x,j gives a
nonzero determinant W(i,j) = det(i,x,j). Its middle vertex
is unique. On every three-edge walk i,x,y,j without immediate
reversal,

    i·j = W(i,y) W(x,j).

The right sides for the same unordered endpoints must have
the same sign. At equal endpoints the sign is positive.
Recording a negative sign by one and reversing wedge labels
to increasing order gives affine equations over the two-element
field. Inconsistency excludes real placement.

The first check in §2 uses the routine of
[three_separation.cpp](../small-cuts/three_separation.cpp).
For repeated insertions use
[support_wedges.hpp](support_wedges.hpp). It maintains the
same equations by Gaussian elimination. Before adding edge
xy, give new labels to the wedges at x ending in y and those
at y ending in x. Check each new walk, with xy in the middle
or at an end. The first path product for each pair of distinct
endpoints is saved and further products compared with it.
When backtracking, discard the new pivots, first products
and labels. Older pivot rows are never changed.

## 5. Reproduction

Run in this directory with assertions, Bash, Python 3 and a
C++20 compiler.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/six.XXXXXXXX")
python3 -B support_build.py "$w"
for t in 20 19
do
    python3 -B support.py "$t" | "$w/supports" "$t"
done
~~~

The [builder](support_build.py) also accepts `--cross` to
compare each insertion test with fresh elimination. This
was used as a supplementary check at T = 20.

Counts are cumulative within each run. Frames count trials
of F before path signs, nodes count calls in the search
for extra pairs, terminals count calls to the interval test.

| T | Records | Matching lists | Frames | Nodes | Terminals | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 4 | 29,666 | 312,161 | 57,114 | 662 | 0 |
| 19 | 39 | 495,376 | 97,118,614 | 96,087,854 | 234,020 | 0 |

The T = 19 run was split after the first five support
records. Summing the two subtotals gives the line above.
The first five contributed 138,144 matching lists and
63,128,757 search nodes.
