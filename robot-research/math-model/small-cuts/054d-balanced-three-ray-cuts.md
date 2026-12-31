# Three shared rays cannot separate two sides of at most eighteen

**Theorem, computer-assisted.** Let G be the perpendicularity graph
of a ray-critical uncolourable family of at most 31 distinct real
rays in dimension three. Require every geometric basis and pair.
Suppose G is a union of two induced subgraphs A and B on proper
subsets of the vertices. If each side has **at most 18 rays,
including the common ones**, the sides have **at least four rays
in common**.

Equivalently, if deleting three rays splits G into two nonempty
pieces with no edge across, at least one piece has **sixteen or
more** vertices before restoring the deleted rays. The pieces
may be unions of components. The theorem leaves unbalanced cuts
open. For the implication for tensor rank see
[082d](../tensor-geometry/082d-four-bits-across-a-cut.md).

## 1. Three marks

Let R be the common rays. There is no edge between the two
exclusive parts, so each basis lies on a side. Their types on R
are disjoint. Both sides are colourable by criticality.
Through 19 rays any two rays can receive zero simultaneously
by [051c](../connectivity/051c-sharp-two-zeros.md), so |R| ≥ 3.

Suppose R consists of three rays. By
[053](../plane-types/053-coplanar-clauses.md) these cannot be
coplanar, since then both sides allow 000. At least one side,
say B, forbids 000. It therefore admits all three singletons
by the two-zero result. Hence **A forbids all singletons**.
Here a singleton means exactly one of the three bits is one.

In fact the three marks are pairwise nonorthogonal. Suppose
p,q are perpendicular and let r be the other mark. Adjoin the
common perpendicular t of p,q to A if needed. If r = t the
marks form a basis, impossible in A. Otherwise give t,r zero
on these at most 19 rays. The basis p,q,t gives a singleton
in A, another contradiction.

All unmarked rays have degree at least three within their own
side and are covered by bases there. Indeed these properties
hold in G by restoring a deleted ray, and all their neighbours
lie on the same side. All three marks are covered on B as
well. An uncovered mark could be set to zero with the other
two at zero.

## 2. A possible uncovered mark on A

Each ray on A can be selected in some colouring since forcing
zero requires at least twenty rays by
[051e](../connectivity/051e-integer-forced-zero.md). Thus at
most one mark on A is uncovered. If x is such a mark, deleting
it leaves a covered graph in which the other marks p,q always
have equal values. Indeed x could always be restored at zero.
This smaller graph has at most 17 rays. Degrees may now drop
below three, so the equality test uses **no degree restriction**.

To restore x try every necessary neighbourhood as follows.

* Start with all unmarked vertices of degree below three in
  the smaller graph. A neighbour set never includes p or q,
  or a common neighbour of p and q, the latter by noncoplanarity.
  The neighbours of x have pairwise graph distance at least
  three, by absence of a basis through x and of a square.
* For every colouring with p and q both zero, some selected
  ray must be a neighbour of x. Otherwise selecting x would
  give a singleton. While some such colouring is unhit, branch
  on a selected ray from it.
* At coverage, stop without requiring other contacts of x.
  The resulting type on x,p,q is 000, 011, 111. Equality and
  coverage exclude all other possibilities. All three shown
  occur in any actual example by the one-ray prescription and
  the option of dropping x. Any further edges omitted in this
  search can only make real placement harder.

The search leaves four partial sides, all on 18 rays.
[054e](054e-equality-on-seventeen.md) gives a separate exact
analysis of the equality graphs. It is not needed for this proof.

## 3. Covered sides

Enumerate the square-free graphs covered by triangles through
order 18 using [051g](../connectivity/051g-low-degree-mates.md)
as in [073c](../three-colours/073c-eighteen-covered-rays.md).
For every graph list all independent selections meeting its
triangles. Consider the following marked cases.

* E is a pair with equal values in every colouring, through
  order 17, for §2.
* A is an independent triple with no singleton.
* B is an independent triple forbidding 000 and 111.

In the last two cases every vertex of degree two must be a mark
and the three marks must have no common neighbour. Call a string
of weight two a double. Through order 16 retain all cases. At
17 and 18 retain A if 111 is absent or at most one double
occurs. Retain B if at most one double occurs.

Here is why these tests suffice. Every retained A survives
testing only if it allows 111. This is automatic for skipped A
as well, and for §2. Thus the opposite side really forbids both
constant strings. For disjointness at least one side admits at
most one double, since there are only three. If both sides have
size at most 17, the table below excludes such a side. If one
has size 18, the other has size at most 16 since their sizes sum
to at most 34. In this case only the 18-ray side can have at
most one double.

For every graph with any retained marking, apply the path sign
equations of [057zzaj §1](../path-signs/057zzaj-signs-and-rank.md),
then the squared-cosine interval test of 073c at depth five.
Use just the path consistency step. This works at degree two
and allows additional perpendicularities. The table counts
graphs before and after the two tests together.

| Order | Covered graphs | Tested | Remaining |
|---:|---:|---:|---:|
| 3–11 | 116 | 0 | 0 |
| 12 | 263 | 1 | 0 |
| 13 | 1279 | 2 | 0 |
| 14 | 7176 | 7 | 1 |
| 15 | 54227 | 130 | 3 |
| 16 | 488458 | 1685 | 20 |
| 17 | 5231704 | 2882 | 22 |
| 18 | 67174715 | 27082 | 11 |

Counting retained markings on the remaining graphs gives

| Order | E | A by number of doubles | B by number of doubles |
|---:|---:|:---|:---|
| 14 | 0 | | 1 with three |
| 15 | 0 | | 3 with three |
| 16 | 1 | 1 with two | 1 with two, 18 with three |
| 17 | 40 | | |
| 18 | | 2 with one | 2 with none, 13 with one |

## 4. Joining the sides

Take each surviving pair of sides of the indicated total size,
including §2. Try all permutations matching their marked triples.
If the types are disjoint, identify the corresponding marks.
Reject any square. There are **26** unions with side sizes
16 and 18 in that order, **12** with sizes 18 and 16, and
none at any other sizes. The path sign test rejects **17**
unions and the interval test at depth eleven rejects the
remaining **21**. This proves the theorem.

For reproduction run these commands here with assertions enabled.
The graph generator produces the same stream as 073c. The last
file has 82 marked rows and can also be used in 054e.

    c++ -DKS_ENUM18 -std=c++20 -O3 -march=native ../connectivity/low_degree_mates.cpp -o /tmp/cogen18
    c++ -std=c++20 -O3 -march=native three_separation.cpp -o /tmp/cut3
    /tmp/cogen18 --list 18 | /tmp/cut3 > /tmp/marked3
    python3 -B three_separation.py /tmp/cut3 /tmp/marked3

In [the C++ checker](three_separation.cpp) the three marks
have binary weights 4, 2 and 1, so a type has bit 2^j set for
each assignment number j. The [Python driver](three_separation.py)
implements §§2 and 4. The last two graph tests require only the
listed perpendicularities.
