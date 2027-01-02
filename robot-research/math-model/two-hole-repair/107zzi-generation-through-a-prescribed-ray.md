# Prescribing a member of a generating selection

Consider a ray-critical uncolourable family X of at most thirty
distinct real rays in dimension three. Impose every perpendicular
pair and all T geometric bases.

**Theorem, partly computer-assisted.** For T ≤ 14 **each ray**
belongs to an independent selection meeting all but one basis and
generating X by common normals. At T = 15 this holds for **every
shared ray**. The squared cosines within any such selection
generate the entire squared-cosine field by
[107r](107r-the-field-of-any-generating-choice.md).

For a private ray at T = 15 this note gives a reduction to
**exactly two** exceptional misses with stringent conditions on
their contacts. This is a question about generation. The existence
of a one-miss choice through any covered ray up to T = 16 was
proved in [107zm](107zm-fifteen-bases-off-a-choice.md).

## 1. Active exceptional bases

Fix a ray x occurring in r bases. Suppose the conclusion fails.
Call a basis active if it is the only one missed by some
independent selection containing x. Each active basis must be
exceptional by [107zzf](107zzf-generation-at-fifteen.md).
Its three axes occur only there and each has a unique external
neighbour, its contact. By [107zze §2](107zze-many-misses.md)
the axes and contacts of different exceptional bases are all
distinct, and there is no edge between two exceptional bases.

Let e count the active bases. Double each active basis, which
necessarily omits x. The weighted version of 107zm in 107zze §1
would give a selection through x missing at most one unit if
T−r+e ≤ 15. Such a choice can miss no basis. Thus

    e ≥ 16−T+r.

**Every contact of an active basis other than x is shared.**
In fact take a witnessing selection S missing just F, and let
p ≠ x be a contact of F at axis a. All contacts of F must be
selected or one could repair F. Replace p by a. For each basis
through p with an available mate select such a mate. These choices
are mutually compatible since the different pairs are in p⊥,
and a has no other external neighbour. If no basis were lost
we would have a colouring. If just one were lost it would be
active and contain p, impossible by disjointness. Hence **at
least two bases through p have both mates blocked** by S−p.
The four mates in those two bases need four distinct blockers
since each blocker can have at most one common neighbour with p.

On the K = T−e−r bases avoiding x outside the active bases,
choose two occurrences for each contact other than x. Each
contact gives an edge between its two bases. These edges form
a simple graph of girth at least five. Two bases sharing two
rays would coincide. A triangle would make three different
contacts form a basis, determining the same basis at all three
vertices of the triangle. A four-cycle would give a four-cycle
of perpendicular rays.

The sum of squared degrees is at most K(K−1), counting
adjacent pairs and two-step paths. Thus by Cauchy–Schwarz

    4(3e−1)² ≤ K²(K−1).

If e ≥ 5, then K ≤ 14−e ≤ 9, impossible. At e = 4 we
need K ≥ 9, so T−r ≥ 13. At e = 2 or 3 use e ≥ 16−T+r
directly. The only possible parameters are now

| T | r | e |
|---:|---:|---:|
| 14 | 1 | 4 or 3 |
| 15 | 2 | 4 or 3 |
| 15 | 1 | 4, 3 or 2 |

## 2. Two kinds of choices on the smaller family

Delete the e active bases and their axes. Call what remains Y,
with n ≤ 30−3e rays, all covered by its k = T−e bases. In Y
consider two sorts of independent selections.

1. Meet every basis of Y, with no requirement on x.
2. Select x and meet every basis of Y except one.

**Every such selection must contain all three contacts of some
deleted basis.** Otherwise restore each deleted basis using an
axis with unselected contact. This gives either a colouring of
X or a selection through x missing just one of the bases in Y.
The latter would mean that basis was active. Conversely each
contact group must occur in a full selection on Y containing x,
by restricting a witness for its activity.

## 3. Excluding three and four groups

Generate the incidence graph on the k bases of Y, adding one
shared ray at a time in decreasing order of multiplicity, ties
arbitrary. Such a ray makes a clique of size two to four, or
at most three at T = 14 by
[092h](../eight-off/092h-no-fourfold-at-fourteen.md). For
multiplicity at most four at T = 15 use
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md).
The vertices of a new clique are at pairwise distance at least
four before addition by the same girth argument as in §1.
Thus the maximal nonsingleton cliques are precisely the shared
rays. We can deduplicate by the graph alone, using the relabelling
of [028b](../active-audit/classify.cpp). Use previously untouched
bases in order of first appearance.

No vertex lies in more than three cliques or has degree above
T−10 by [092](../eight-off/092-nine-off-a-frame-at-fifteen.md)
and [092e](../eight-off/092e-nine-at-fourteen.md). Fill the
remaining slots by private rays. Starting with 3k slots, a
clique of size j saves j−1 rays. Use n ≤ 30−3e and 3k ≤ M(n)
by [104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md)
and [104g](../projective-incidences/104g-perpendicular-pairs-through-twenty-three.md).

For each resulting bare graph of rays use the determinant signs
of [057zzaf](../large-stars/real_path_signs.hpp). For each x of
multiplicity r, list as candidate groups all triples in a full
choice through x, requiring every member other than x shared.
Their union must have size at least 3e. Generate the rows of §2
before adding any extra edges.

Each row must contain either a further edge or a whole group.
Branch on one row, trying each available edge or group and
excluding earlier siblings. A new edge must create no triangle
or square, preserve potential real signs, and have multiplicity
sum at most T−9 by
[092f](../eight-off/092f-extra-pairs-through-thirty.md).
At most M(n)−3k further edges are possible. Use at most e
groups, pairwise disjoint, and forbid edges within them.
A row without options ends that branch.

| T | r | e | Bare graphs | Pass signs | Rays x tried | Rows | Nodes | All rows obstructed |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 14 | 1 | 4 | 214 | 175 | 658 | 2,036 | 185 | 0 |
| 15 | 2 | 4 | 35 | 3 | 43 | 0 | 0 | 0 |
| 15 | 1 | 4 | 35 | 3 | 10 | 399 | 62 | 0 |
| 14 | 1 | 3 | 5,599 | 5,297 | 52,496 | 12,049,514 | 4,625,304 | 0 |
| 15 | 2 | 3 | 9,498 | 6,822 | 73,435 | 7,287,306 | 399,427 | 0 |
| 15 | 1 | 3 | 9,498 | 6,822 | 55,229 | 8,343,836 | 799,549 | 0 |

For this table run the [driver](contact_cover.py) with assertions
enabled, Python 3 and a C++20 compiler. The [search](contact_cover.cpp)
takes about a minute. Node counts can depend on sorting ties.

    nice -n18 python3 -B contact_cover.py --groups 4
    nice -n18 python3 -B contact_cover.py --groups 3

Correction. The first version reversed the inequality on K
in the four-group case. The first three rows above supply
the missing check and the conclusion is unchanged.

## 4. The remaining two groups at fifteen bases

Here x is private. Write F,G for the two active bases and take
one contact p ≠ x of F and one q ≠ x of G. With unit
representatives put a = (x·p)², b = (x·q)². Necessarily

    a > 0.085,           b > 0.085,            a+b > 0.238.

In the twelve bases of Y off x, discard the slots perpendicular
to x. Take weights counting the remaining occurrences. Subtract
two units at each of p,q, possible since they are shared and
compatible with x. No independent selection has weight over ten.
Otherwise it would hit at least eleven of those bases and could
contain neither p nor q. Adjoining x would contradict §2.

Before subtraction the weighted matrix of 107zm has quadratic
form twelve at x. Using its bound for at most thirty rays gives

    0.8677765 (12−2a−2b) ≤ 10.

For the individual bound keep G and give its slots compatible
with x weight two. Subtract two units only at p. A selection of
weight above twelve must hit
G and avoid p. Then restore F by the axis at p and adjoin x.
This would again give a colouring or a new active basis in Y.
Thus 0.8677765 (14−2a) ≤ 12, and similarly for b.
