# What can survive merging at three contacts?

**Theorem, partly computer-assisted.** Partition a ray-critical
uncolourable real system through order 31 into at least two
nonempty groups. Suppose

* every ray has at most one neighbour outside its group, and
* any two groups have at most two edges between them.

Then the group sizes are **3,3,24 or 3,3,25**. The two small
bases have one edge between them. The big group forces four
distinct rays to one. Each is perpendicular to one of the four
remaining rays of the small bases.

Existence of either exception is open here. The proof does not
assume a motion or an order of the groups. Only the matching cut
table of [072b §3](072b-six-derivative-directions.md) is needed
from that note.

Start from **any** partition whose crossing edges form a matching.
Merge any two groups with three or more edges between them until
this is impossible. Either the groups all merge, or exactly the
exceptional sizes remain. If each starting group has finitely many
internal shapes up to rotation, [072](072-three-contacts.md)
preserves this property at every merger. Thus **through 29** such
pieces give only finitely many shapes of the full system. Through
31 a motion from such pieces could only move two three-ray bases
relative to a fixed remainder.

## 1. Sizes and cut degrees

Each group is covered by bases, since any crossing basis would
violate the matching hypothesis. There is no group of size four.
Use the lower bound L(s) for a cut splitting off s vertices,
from the first three columns after the graph count in 072b §3.
Use the smaller side and the threshold there. In particular
L(s) ≥ 3, so at least three groups are needed.

Let the k sizes aᵢ be nondecreasing. As in 072b §4 use

    L(aᵢ) ≤ dᵢ ≤ min(aᵢ,n−aᵢ,2(k−1)),       ∑ dᵢ even,

where dᵢ counts edges leaving a group. Between groups i and j
there can be at most

    uᵢⱼ = min(2, floor((dᵢ+dⱼ−L(aᵢ+aⱼ))/2))

edges. When both groups are bases reduce the cap to one, since
two edges would form a four-cycle. All uᵢⱼ are nonnegative and
each row must sum to at least dᵢ.

This is a short check over integers. Of 1,039 size partitions
through 31, 225 have nonempty ranges. There are 1,321 even
degree lists on these partitions, of which 139 pass the row
test. The lists with a group of size twelve or more are

| Sizes | Degree lists |
|---|---:|
| 3,3,24 or 3,3,25 | 1 each |
| Six 3s and a 12 or 13 | 2 each |
| Four 3s, a 6 and a 12 or 13 | 2 each |
| Four 3s, a 7 and a 12 | 3 |

## 2. Four or more isolated bases

Among any four size-three groups there is at most one edge
between groups. Their degree sum is twelve, while the cut
of their union requires nine edges by 072b §3 in the rows
under consideration. Hence among at least four such groups
there is at most one such edge in total, since two edges
would use at most four groups.

In the second row, each of the six bases needs three edges and
can send at most two to the big group. This is impossible.

In the last two rows call the group of size six or seven M.
Choose two of the four bases that have no edge to another of
the four. They must each contact M. The union of these two and
M has size twelve or thirteen. It needs nine outgoing edges, so

    9 ≤ d_M + 6 − 2·2 ≤ 9.

Thus d_M = 7 and those two bases contribute exactly two edges
to M. Taking M with the other two bases gives at most two
more edges from them to M, by the same cut bound. There are
at most two more from the big group. This totals at most six.

In the first row the two bases have to touch to attain their
three edges apiece. The four remaining edges go to different
rays of the big group by the matching property. If a colouring
of that group sets any such endpoint to zero, select its mate
across the cut, and on the other base select the endpoint of
the edge joining the bases. This gives a colouring, a contradiction.

## 3. Small groups have too little angular cost

Suppose now that every group has at most eleven rays. Let rₓ
be the number of bases through a ray, mₓ its number of extra
neighbours (outside those bases), and zₓ the number of shared
mates if x is shared, zero otherwise. A ray is shared when rₓ ≥ 2.

For a uniform pole p rank rays by absolute projection on p.
Choose all shared winners of at least one base, then the private
winners of bases still unhit. These choices hit every base.
In a conflict the weaker endpoint x wins a base and loses to
one of its mₓ + zₓ possible blockers. For shared mates this
includes the possibility that two winners were selected in the
same base. For **one fixed base and one fixed blocker** the
probability is at most 0.0155524 by
[011](../twelve-bases/011-bowtie-bound.md), the first arc
increment there. A blocker that is a mate in the specified
base makes the event impossible. The union bound gives

    1 ≤ 0.0155524 ∑ₓ rₓ(mₓ + zₓ).

So the integer sum is at least **65**.

Now compute an upper bound group by group. For each size s and
cut degree d take any square-free, basis-covered graph of size
s. It specifies r,z and the internal part of m. Every vertex
of internal degree two must have a crossing edge. Among the
remaining vertices assign the remaining crossing edges to
those with largest r, since each crossing adds just r to the
price of its endpoint. This maximizes the contribution before
checking how the groups fit together. Take the largest such
value over the graphs at that size.

On the surviving lists of §1 with sizes through eleven, the
largest sum of these upper bounds is **60**, a contradiction.

## Check

Run the commands of 072b §4 to compile both programs, then

    /tmp/covered --list 15 | /tmp/boundary-sizes > /tmp/ks-cut-table
    /tmp/covered --list 11 | python3 -B matching_partition.py /tmp/ks-cut-table

The second command checks [§§1 and 3](matching_partition.py).
No test of realizability or joining of the small graphs is used.
The constant is certified by
[the check for 011](../twelve-bases/check.py).
