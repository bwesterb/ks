# Full projections on all but one terminal

Take r ≥ 5 marked rays in a finite three-dimensional real
system with a list of orthogonal triples and all perpendicular
pairs imposed. Suppose the all-zero string on the marks is
impossible but **every assignment to any r−1 marks extends**.
Such marks are automatically pairwise nonorthogonal. This
condition occurs when a side of a cut sees no restriction
after any one boundary variable is forgotten.

**Theorem, hand proof.** Write s = n−2r. The two bounds of
[056bv](056bv-many-zeros.md) remain true under this weaker
hypothesis.

* If any listed basis misses all marks, then s ≥ 1 and
  r < s(s−1)/2.
* If every listed basis contains a mark and there are r+q
  listed bases, then n ≥ 3r+q−2.

In particular the sharp counts are

| Marks | Least rays | Least bases | Least extras at these counts |
|---:|---:|---:|---:|
| 5 | **13** | 5 | 5 |
| 6 | 16 | 6 | 5 |
| 7 | 19 | 7 | 6 |
| r ≥ 6, all bases marked | 3r−2 | r | r−1 |

The difference from forbidding only the all-zero string is
at five marks. At thirteen rays there is a **unique marked
graph**, with omitted strings

    00000   10010   01100.

Forbidding only 00000 costs fourteen rays. Without the
projection condition it costs ten rays to forbid 00000
if other strings may be absent. The latter two costs are
from 056bv. For four marks see [056bu](056bu-four-zeros.md).

## 1. Which positive assignments matter

Every assignment with exactly one positive mark occurs,
since all other marks can be fixed at zero. Also any
assignment to at most four specified marks occurs.

Use the notation of 056bv §2. The edge decomposition there
uses a pattern on just three marks to rule out an edge with
both ends repeated. In detail, set the label of the edge to
zero and one other label at each end to one. The two other
labels may agree. This forces both ends zero. Likewise
the independence of the leaves needs at most four specified
marks, the labels X,Y of two perpendicular leaves set to
zero and a further label at each centre set to one. Every
unmarked basis must contain a free vertex since otherwise
at most three marks could be set to one to block all its
slots. All these arguments therefore apply unchanged.

Every mark occurs by the single-positive assignments, which
are also all that is needed in the counting argument of
056bv §4 after its decomposition. In particular to force two
leaves of a star of size at least three, set a third label
positive and all other marks zero. This proves the first
bound. The argument for extra pairs in 056bv §5 needs only
single-positive assignments as well.

## 2. Two facts about the majority argument

In 056bv §3 let a chosen star mean one with at least two
uniquely occurring labels. If there are no chosen stars,
the counting conclusion of that section is immediate.
If there are at most two and both have exactly two unique
labels, that conclusion also holds directly. Thus we need
only rule out

* at least three chosen stars, or
* one or two chosen stars with some star having at least
  three unique labels.

With a single chosen star of the latter kind, every pair of
its leaves is compatible by a single-positive assignment
at a third unique label. Compatibility of the whole set
follows by majority, which is impossible.

In the remaining cases the chosen stars together have at
least five unique labels. The only step that needs more
than single-positive assignments in 056bv §3 is requiring
two leaves from two different chosen stars simultaneously.
Set another unique label at each star to one to force those
leaves, fixing their own labels at zero. Of the at least
five unique labels, pick one avoiding all four of these
labels. Leave it unspecified and set every other remaining
mark to zero. The resulting colouring witnesses compatibility,
since only unique labels on the chosen stars can be positive.

Now the same majority argument applies. The only leaf pairs
which could be incompatible are the two uniquely labelled
leaves in a star having exactly two unique labels. For
each such incompatibility one must use the centre whenever
only unique marks of other chosen stars are positive. Take
those centres, and all leaves at the other chosen stars.
Pairs involving one of the assumed centres are compatible
by setting a unique mark at another chosen star positive,
avoiding the requested leaf, or by using a third chosen star
to allow both centres. A third star exists whenever two
incompatible pairs have to be avoided in the remaining
cases. This yields a solution with the marks zero,
contradicting the hypothesis. The count 3r+q−2 follows
as in 056bv.

## 3. Five marks on thirteen rays

The first bound rules out any unmarked basis, and the second
forces q = 0. Exactly two stars of two edges each and one
isolated edge are needed. Indeed in the notation of 056bv,
there are five edges but just three components, counting
also free vertices, so at least two units of saving by stars
are necessary. There are at most two such units by §2.
There are no free vertices.

Call the centres C,D, and the ends of the isolated edge a,b.
With all marks zero we need one of a,b and, at each star,
either the centre or both leaves. A chosen end of the edge
cannot block both options at one star, by uniqueness of a
contact between disjoint bases.

Between the stars there is at most one contact. Indeed the
leaves are independent. If a centre meets a leaf of the other
star, that leaf is the common normal of the centres. A
second such leaf is impossible, as is a centre-centre
contact since it would make one centre a mark.

Consequently both choices a,b must force the two options
meeting this one contact. An option consisting of both
leaves cannot be forced twice, since its centre cannot
be perpendicular to both a,b. Hence **C ⊥ D**, and a,b
must each meet one leaf at each star. These have to be
different leaves at each star.

This determines all contacts. No further perpendicularity
to a mark is possible. In fact there is a path of length
three to every nonincident unmarked vertex, which rules
out adjacency by uniqueness of the common perpendicular.
For the mark in the basis (C,u,X) with u ⊥ a, use the paths

    X–u–C–D,     X–C–D–w     for each leaf w at D,
    X–u–C–v      for the other leaf v at C,
    X–C–u–a,     X–u–a–b.

For the mark T of a,b use T–a–u–C and T–b–a–u and the
corresponding paths to the other vertices.

## 4. Integer example and type

Use the following coordinates.

| Name | Ray | Name | Ray |
|:---|:---|:---|:---|
| C | (1,0,0) | D | (0,1,0) |
| u | (0,−1,1) | w | (1,0,−1) |
| v | (0,3,2) | z | (−3,0,−1) |
| a | (1,1,1) | b | (1,2,−3) |
| U | (0,−1,−1) | W | (−1,0,−1) |
| V | (0,−2,3) | Z | (−1,0,3) |
| T | (−5,4,1) | | |

In mark order U,V,W,Z,T the bases are

    (C,u,U), (C,v,V), (D,w,W), (D,z,Z), (a,b,T).

The extra pairs are C–D, a–u, a–w, b–v and b–z.
All these assertions follow by dot products.

With T = 1 set both centres zero and use the necessary leaves.
With T = 0 and neither star carrying a positive mark we have
the original failure. With positive marks at only one star,
use the other centre and choose a or b avoiding the at most
one required leaf. With positive marks at both stars both
centres are zero. Failure requires two leaves blocking opposite
options, which gives just the two further omissions claimed.
The three omissions are pairwise at Hamming distance at least
two. This is equivalent to all projections on four marks
being full.
