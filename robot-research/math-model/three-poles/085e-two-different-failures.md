# Can all three good poles miss one basis at 29 or 30 rays?

Take 29 or 30 distinct real rays in dimension three covered by exactly
twelve geometric bases. Impose all right angles and bases.
Suppose the family is KS-uncolourable. By
[085](085-three-perpendicular-poles.md) there is an orthogonal
frame of three poles whose open 45° caps each miss exactly one
basis. A pole selects a ray when the absolute dot product of unit
representatives exceeds 1/√2.

**Theorem, computer-assisted.** For **every** such frame of
poles the three missed bases include at least two distinct bases.

The assertion uses both the ray count and the basis count.
A real critical example at 44 rays in
[085d](085d-coincident-failures.md) shows that the unrestricted
statement would be false. The remaining possibilities here are
three different failures, or two equal and one different.

## 1. Choose the missed basis as coordinate axes

By [056x](../base-types/056x-twelve-through-thirty.md) the family
is ray-critical because deleting any ray removes at least one
basis. By [056ay](../base-types/056ay-ten-bases-away-from-every-ray.md)
it is flat. With N rays there are 36−N ordinary rays, each in
two bases. Every other ray is private, in one basis.

Suppose all three failures are the same basis F. By 085d §2,
its three rays are private. Let them be the coordinate axes.
Each of the eleven other bases is a side, with a plane normal
in Hᵢ perpendicular to axis i and two interior rays, or an
interior triple. An interior has no zero coordinate. There are
at least three distinct normals in each Hᵢ.

Label the four projective octants by 0 for all signs equal
and i for sign i different from both others. The poles occupy
three of those octants by 085d. Change the signs of the axes
so the pole octants are 1,2,3. At each Hᵢ at least two
different normals have the product of their two nonzero
coordinates negative, and at least one has it positive.
Indeed the other two poles require the former sign and pole
i requires the latter. The two interiors of a side project
along a common line in Hᵢ perpendicular to its normal. Thus a
negative product gives the octant pair {0,i}, a positive
one the complementary pair.

## 2. Sharing the normals and interiors

Let sᵢ count sides in Hᵢ. Up to permutation the counts are
(3,3,3), (3,3,4), (3,3,5) or (3,4,4). Using the signs in
§1, allow each normal on one or two sides. There are no
perpendicular pairs among the normals. A perpendicular pair
in a single plane would form a basis with the private axis.
Normals in different planes have one common nonzero coordinate.

Take all four possible octant triples for each of the
11−Σsᵢ interior bases. No two interiors of one basis can be
in the same octant. If f normals were each used twice, exactly
36−N−f pairs of interior occurrences must be identified, in equal
octants and different bases. Use [056av](../base-types/056av-ordinary-interiors.md),
including the triangle and square tests in the graph on bases.
Two sides of the same plane cannot share an interior. Distinct
normals would already have the axis as common perpendicular.
Identical normals would repeat the basis.

For a normal in Hᵢ its one or two sides together can contain at
most 7−sᵢ ordinary interior occurrences. Indeed each such interior
occurs again in one of the 11−sᵢ bases untouched at axis i.
Apply the unpaired group bound of
[051l](../connectivity/051l-quadrant-switches.md). Here the
normal has no perpendicular mate among the horizontals at i.

## 3. Checking the forms

Use [rooted.py](../flat-cycles/rooted.py) and
[rooted.cpp](../flat-cycles/rooted.cpp). Run in the flat-cycles
directory with assertions enabled and a C++20 compiler supporting
128-bit unsigned integers and the GNU vector extension.

    python3 -B rooted.py 0
    python3 -B rooted.py 0 --order 30

The Python stage takes one representative of each list of basis
words marked with the normal identifications. It uses permutations
and sign changes of the axes and permutations of bases with equal
marked words. Here even a sign change taking the normalised pole
octants to other octants is safe. Once the words are chosen, no
further condition on the poles is imposed.

The C++ stage orders the candidate pairs of equal interior slots.
Each map to the chosen representative followed by the inverse of
the first map gives a symmetry. Keep a partial set of
identifications if no symmetry image contains the first differing
pair. This preserves a least complete set in each orbit, using
the lexicographic order of increasing lists of pairs. For if a
prefix loses at pair j, then j is below its largest pair.
Extending by larger pairs cannot remove j from the image or add
j to the original. Any new earlier first difference still favours
the image.

Use all basis pairs and all perpendicularities to the axes.
Check uniqueness of common perpendiculars and that the listed
twelve are the only triangles in this initial graph. Further
perpendicularities can only join two interiors in different
octants, or an interior to a normal with the necessary projection
sign. Use the search of 056av §§2–3 to hit all independent
transversals of the initial graph by such pairs. At N = 29 also apply
[066i](../flat-cycles/066i-ordinary-extra-matching.md) on any
extra pair of ordinary rays, requiring k ≤ 3 at each end. Use
the minimum of two extra neighbours at every ordinary ray with
no ordinary mates as in that proof. Both strengthenings are
disabled at N = 30. These tests are on the
given system with all twelve geometric bases.

There are 35 word lists. The numbers after the initial triangle
and square tests are as follows.

| Side counts | Forms at 29 | Forms at 30 |
|---:|---:|---:|
| (3,3,3) | 586,652 | 350,131 |
| (3,3,4) | 432,570 | 269,497 |
| (3,3,5) | 21,252 | 16,580 |
| (3,4,4) | 52,224 | 33,337 |
| Total | 1,092,698 | 669,545 |

| N | Rows | Search nodes | Unresolved leaves |
|---:|---:|---:|---:|
| 29 | 1,293,158,285 | 24,446,163 | 0 |
| 30 | 1,803,514,523 | 352,025,743 | 0 |

Use the extra option **--emit** to output just the initial forms.
