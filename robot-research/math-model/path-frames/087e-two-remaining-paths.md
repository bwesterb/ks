# Two remaining incidence patterns on 29 covered rays at twelve bases

Consider 29 distinct real rays in dimension three covered by
exactly twelve geometric bases. Impose every perpendicular pair
and geometric basis. Join two bases by an edge if they meet.

**Theorem, computer-assisted.** If the system is uncolourable,
this graph is a union of five paths whose vertex counts are

    5,4,1,1,1       or       5,3,2,1,1.

These are lines [30](../flat-data/flat12.txt#L30) and
[31](../flat-data/flat12.txt#L31) of the 53 incidence patterns.
Every such system would have a **unique longest path**, and its
middle basis has two ordinary rays which each have two ordinary
mates. Here ordinary means occurring twice, and mates are rays
belonging to a common basis.

## 1. Choosing a middle basis

By [087d](087d-nine-bases-off-any-frame.md) we have five paths,
including isolated vertices. The seven edges correspond to the
ordinary rays. The other 22 rays are private, occurring once.
Every matching gives independent selections by
[066j](../flat-cycles/066j-no-ordinary-extra.md).

The thirteen partitions of twelve into five positive parts
are the possible path orders. The cases 52221 and 43311 are
settled in [087](087-five-basis-path.md) and
[087b](087b-last-flat-timeout.md) respectively.
Here a string gives the five part sizes in decreasing order.

Choose a middle vertex F of any longest path. Use the rays
of F as axes x,y,z, sharing x and y with the two neighbours
U,V. The longest path has at least three vertices since
there are twelve vertices and just five paths. In the nine
bases disjoint from F, call a basis
a side of label i when it contains a ray in the plane
normal to axis i. That ray is called its normal. Each of the
planes of x,y already has a perpendicular pair from U,V,
respectively. Call its members old normals. Let sᵢ count
the sides of label i.

As in 087 §§1–2 and 087b §1 we have 1 ≤ sᵢ ≤ 3. In
particular, when the adjacent vertex is terminal, the
shared axis has just one ordinary mate and needs an extra
neighbour by [046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
An extra pair is a perpendicularity outside all bases.
Use these three cases.

| Longest path | Uses of old normals on sides | Source of words |
|:---|:---|:---|
| At least five | One at each of x,y | 087 |
| Four | One at x, none at y | 087b |
| Three | None | Both neighbours terminal |

A side normal other than an old one is free. At a shared
axis, 066j requires every free normal to be private. For
length four we allow the larger list of 087b when generating
the forms. For length three use the same list construction
with no old normal used on either side, all free normals
at x,y private, and allow these two axes to be exchanged.
In all cases a free normal of z may occur twice.

## 2. Completing the lists and searching for extra pairs

Use the generator of [087c §2](087c-cycles-at-twenty-nine.md).
In particular identify enough interior occurrences for **seven**
ordinary rays overall, including x,y and all ordinary plane
normals. The component test requires F to be central on a
longest path. Identical words can be permuted respecting all
uses and repetitions of normals. The resulting graph of bases
must have precisely the prescribed path orders.

Use the extra pair tests of 087c. On lines 40,44,45,49,53
discard frames with fewer than fifteen interiors by
[047f](../interior/047f-fourteen-interiors.md), and forbid
extra pairs of two ordinary rays by 066j. The run of line
24 uses just the original tests of 087c.

On lines 25,26,32 use 066j and add the following two tests.

1. For a ray x let k(x) count bases missing it but containing
   a perpendicular neighbour. Choose F maximising the sum
   of k on its three axes among middle vertices of all longest
   paths. The signs and normal identifications already fix
   that sum. Use the upper bounds this gives on the other
   eligible bases, as in
   [090b](../matching-cuts/090b-six-cycle.md).
2. For every matching with at least two edges take the
   corresponding selection. At most eight bases remain
   unhit. By [090 §1](../matching-cuts/090-three-independent-neighbours.md)
   these bases must contain at least three distinct neighbours
   of the selection, with at least two selected rays contributing.
   The [additional rows](matching.hpp) impose necessary parts
   of these conditions. A row is a set of possible extra pairs
   of which at least one must occur.

For the second test, mark the known neighbours on the unhit
bases and count how many more are required. Each new mark
requires an extra from the matching to an unmarked private
ray on those bases. Reject a shortage of candidate edges.
If one new mark is needed, require an edge from the candidate
set. If two are needed and there are at most sixteen candidates,
require an edge even after removing any one candidate.
If the known contacts have just one origin, require another
from a different selected ray to the unhit bases. With no
known contact do this for each possible first origin.

## 3. Reproduction

Run [chains.py](chains.py) with assertions and a C++20
compiler supporting the GNU vector extension.

    for i in 24 40 44 45 49 53
    do
        python3 -B chains.py "$i"
    done
    for i in 25 26 32
    do
        python3 -B chains.py "$i" --matching
    done

| Line | Paths | Forms searched | Nodes | Rows | Unresolved |
|---:|:---|---:|---:|---:|---:|
| 24 | 81111 | 74,088 | 668,191,505 | 318,295,855 | 0 |
| 25 | 72111 | 99,751 | 507,348,680 | 438,046,092 | 0 |
| 26 | 63111 | 165,067 | 423,249,244 | 549,832,388 | 0 |
| 32 | 62211 | 190,770 | 144,708,387 | 639,758,783 | 0 |
| 40 | 44211 | 1,205,820 | 361,004,601 | 4,493,665,740 | 0 |
| 44 | 43221 | 926,676 | 155,038,448 | 3,368,326,262 | 0 |
| 45 | 42222 | 65,759 | 63,618 | 63,618 | 0 |
| 49 | 33321 | 1,743,094 | 249,223,097 | 5,697,684,028 | 0 |
| 53 | 33222 | 491,220 | 20,839,512 | 1,323,486,102 | 0 |

The `--emit` option supplies just the forms used. The counts
before and after the fifteen-interior restriction are checked
by the script.
