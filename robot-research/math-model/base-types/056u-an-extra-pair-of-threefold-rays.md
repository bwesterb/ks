# An extra pair of two threefold rays at any order

**Theorem, computer-assisted.** Suppose a family of distinct real
rays in dimension three has exactly twelve geometric bases. Count
all perpendicular pairs and all geometric bases. If two rays of
multiplicity three are perpendicular and share no basis, the family
is colourable. There is **no order bound**.

This extends the extra-pair restriction of
[056e](056e-seven-through-thirty.md) at twelve bases. Through
order thirty, [056n](056n-two-threefold-rays.md) also excludes
a common basis under its hypotheses. The all-order statement
here concerns only an extra pair.

## 1. Six bases and one missing axis

Suppose the family is uncolourable. Let x,y be the two rays and
take z perpendicular to both. The ray z is absent. We may assume
ray-criticality. Indeed an uncolourable critical subfamily still
has at least eleven bases by
[036](../frame-average/036-ten-bases-always-colour.md). At most
one basis can disappear, leaving at least one of x,y still of
multiplicity three, so the subfamily has all twelve bases by
[027c](../zero-arcs/027c-nine-required.md).

Use x,y,z as coordinate axes. The three bases at x give three
perpendicular pairs of normals in its coordinate plane H₁, and
similarly at y in H₂. Every non-axis ray in a coordinate plane
has exactly two nonzero coordinates. Call all rays with three
nonzero coordinates interior. Each of the six remaining bases
is either an interior triple or a **side** with a single plane
normal and two interiors, as in
[056](056-six-after-deleting-a-basis.md).

There must be a side in H₁. Otherwise delete all three bases at
x, meet the other nine with y zero by
[057c](../type-costs/057c-one-and-two-terminal-table.md), erase
the six private mates of x and select x. The same applies in H₂.
By the [frame lemma](../../notebook/23-sharper-rules.md) at least
four bases are interior triples. Thus there is exactly one side
in H₁ and one in H₂, and none in H₃.

Write n for the number of distinct interiors. At x there are
five untouched bases, the four interior triples and the H₂ side.
By [051l](../connectivity/051l-quadrant-switches.md) these
contain at least thirteen distinct rays, with none occurring
more than twice. Thus n ≥ 12. There are sixteen interior
occurrences, so n ≤ 16. The normal of each side either belongs
to a perpendicular pair through its axis or is an additional
unpaired normal. There are no other rays by criticality. Hence
the total order is

    N = 14 + n + number of unpaired normals,       26 ≤ N ≤ 32.

## 2. Words and contacts

Use the octant notation of 056n. Each interior triple misses
one octant and all four must be missed by the proof of the frame
lemma. Thus the four words are 012, 013, 023, 123. We can make
the two side words 01 and 02 by independent sign choices on
the first and second axes. Each uses the positive sign in
its projection. If a normal is in a pair, call its pair the
first in the plane and name its members by sign as in 056n.

Identify occurrences of the same octant in different bases, in
blocks of size at most three by 027c. A block of three must
include both sides, since the five untouched bases at either
axis have no triple occurrence. Test squares and geometric
triangles, allowing only the twelve bases.

In the search for additional contacts use 056n §§3–4. Here
both poles have five untouched bases. Weight the interiors in
each projection by occurrences in those five, exactly as there.
The group tests concern only normals in H₁ or H₂. A non-axis
normal in one plane cannot be perpendicular to the normal of
the side in the other, since they share just the nonzero third
coordinate. Thus the groups contain no other rays from the
untouched bases.

Every private ray needs an extra neighbour by criticality.
Each unpaired normal also needs an extra neighbour **besides**
its axis. For example omit its side in H₁, prescribe y at one
and meet the eight bases outside the omission and the three at y
by 027c. If the side was missed and x were the only extra
neighbour, its normal could now be selected since x is zero.

Write k as in 056n, the sum of r−1 at mates plus r at extra
neighbours. In this calculation use only k ≤ 8−r, from four
untouched bases by [Rule 1](../../notebook/22-colouring-rules.md).
Use k(u)+k(v) ≤ 8 on extra pairs by Rule 2. Thus no test uses
the stronger five-untouched bound for families of small order.

Every remaining possible pair is between interiors or from
an interior to a plane normal. Apply the signed logarithmic
order tests, independent-transversal rows and shortest-row
branching of 056n.

## 3. Check

Run `python3 -B poles.py` in this directory with a C++20
compiler. [poles.py](poles.py) enumerates the words and
incidences above. Its `source` function adapts
[high_frame.cpp](high_frame.cpp) to the two-axis input in a
temporary directory. The first six bases are the two stars,
then come the two sides and four interior triples. The axial
extra pair is inserted explicitly. The code uses 32-bit ray
masks with indices from zero through at most 31.

| N | Forms | Nodes | Unresolved leaves |
|---:|---:|---:|---:|
| 26 | 2131 | 4171 | 0 |
| 27 | 5301 | 6918 | 0 |
| 28 | 4445 | 11676 | 0 |
| 29 | 1536 | 27822 | 0 |
| 30 | 287 | 84431 | 0 |
| 31 | 27 | 153223 | 0 |
| 32 | 1 | 191990 | 0 |

All 13,728 forms close in 480,231 nodes.
