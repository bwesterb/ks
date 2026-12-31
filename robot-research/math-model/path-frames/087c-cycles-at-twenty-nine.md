# All cycles at maximum basis degree two on 29 rays

Take 29 distinct real rays in dimension three covered by precisely
twelve geometric bases. Form a graph with one vertex per basis,
joining two bases if they meet. Require one selection per basis
and at most one per perpendicular pair.

**Theorem, computer-assisted.** If the graph has maximum degree
at most two and contains a cycle, the system is colourable.

This deals with four lines of [flat12](../flat-data/flat12.txt),
without a restriction on the number of extra perpendicular pairs.
In particular it covers the seven-cycle and the cases of
[066](../flat-cycles/066-two-short-cycles.md) above their previous
thresholds for extra pairs.

## 1. Choosing a basis on a cycle

Assume uncolourability. The system is ray-critical and every ray
occurs once or twice by
[066f §1](../flat-cycles/066f-three-interior-edges.md).
The 36 slots give seven ordinary rays, meaning rays occurring
twice. The graph has seven edges, with no triangle or square.
Hence the cycle has length five, six or seven. The unused edges
outside it form either a path on three bases, one or two
independent edges, or the empty graph.

As in [087](087-five-basis-path.md), use a basis F = (x,y,z)
in the middle of five consecutive bases A,U,F,V,B as coordinate
axes, with x and y shared with U and V. When the cycle has five
vertices A and B are adjacent. In all four cases x and y each
have exactly two ordinary mates. In each coordinate plane there
are between one and three sides among the nine bases disjoint
from F. In the first two planes there is exactly one use of
the old pair outside U,V, in A,B respectively. Free normals
in these planes are private by
[066i](../flat-cycles/066i-ordinary-extra-matching.md).
A normal in the third plane may occur twice.

## 2. Generating the four lists

Use the octant words and the repair condition of 087 §§1–2.
For each plane count, retain the two marked sides that use
the old pairs. Identify repeated free normals, allowed only on
sides of the same word. Permute the axes x and y, change signs
and permute identical words preserving all these marks and
identifications. Keep one representative under these operations.

Five ordinary rays remain after x,y. Two are the mates in A,B.
If f normals on the third plane are used twice, identify
3−f pairs of interior occurrences of equal octant on distinct
bases. No occurrence may be used twice. Two sides in the same
plane cannot share an interior. Test for short cycles and use the
[085e §2](../three-poles/085e-two-different-failures.md)
unpaired group bound with 5−sᵢ in place of 7−sᵢ. Indeed if an
interior of a side of label i occurs a second time, that
occurrence is in one of the 9−sᵢ bases untouched at axis i.
Apply [051l](../connectivity/051l-quadrant-switches.md).
As in 085e one can discard a prefix of identifications as soon
as it admits a smaller image, since subsequent identifications
are larger.

Build the graph of all twelve bases. Reject a vertex of degree
above two. Walk from F along the two arms. For a cycle both
return to F, determining its length. Require that F belong to
the cycle and that the multiset of component sizes and kinds
be exactly the one specified. This uses the
[component check](components.hpp) inserted into
[rooted.cpp](../flat-cycles/rooted.cpp). The same check permits
a path in other applications, in which case it chooses a middle
vertex of a longest path.

Run the additional pair search of 087 §3 unchanged, including
the tests of 066i. The stronger exclusion
[066j](../flat-cycles/066j-no-ordinary-extra.md) is unnecessary
for these four lists.

## 3. Reproduction

In the table C and P indicate cycles and paths, with the subscript
counting vertices. Suppress isolated vertices.

| Line | Components | Forms | Nodes | Rows | Unresolved |
|---:|:---|---:|---:|---:|---:|
| 5 | C₅, P₃ | 22,427 | 334,626,297 | 94,299,752 | 0 |
| 6 | C₅, P₂, P₂ | 33,059 | 196,675,877 | 145,652,802 | 0 |
| 8 | C₆, P₂ | 19,275 | 112,661,729 | 84,741,810 | 0 |
| 17 | C₇ | 6,327 | 114,639,919 | 26,781,013 | 0 |

Use [chains.py](chains.py) with assertions enabled and a C++20
compiler supporting 128-bit unsigned integers and GNU vectors.
Run in this directory.

    for i in 5 6 8 17
    do
        python3 -B chains.py "$i" || exit 1
    done

Add `--emit` to output the forms alone. The driver also reads
all 53 lines of flat12 and checks that its component codes
identify all the lines of maximum degree two uniquely. The
complete regeneration compared equal byte for byte with the
81,088 inputs to the runs in the table.
