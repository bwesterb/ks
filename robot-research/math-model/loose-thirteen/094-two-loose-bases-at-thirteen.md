# At most two loose bases in a flat system at thirteen

**Theorem, computer-assisted.** Let a ray-critical uncolourable
family of 29 distinct real rays in dimension three have thirteen
geometric bases. Impose every perpendicular pair and suppose the
system is flat, i.e. every ray occurs once or twice. Call a basis
loose if all its rays occur just once, and full if all occur twice.

1. At most **two bases are loose**.
2. **No full basis meets two other full bases.** The graph induced
   by the full bases is a matching with possible isolated vertices.

Together these restrictions eliminate 128 of the 426 flat patterns
in [flat13](../flat-data/flat13.txt). The proof does not need the
incidence list. It searches from one chosen basis and its neighbours.

## 1. Choosing the axes

Join two bases if they share a ray. This simple subcubic graph has
ten edges, since 39−29 = 10. The shared rays on those edges are
called ordinary, and all other rays private. There is no triangle
or square, as in [092d §3](../eight-off/092d-nine-off-through-twenty-eight.md).

If possible choose a full basis F. Its three neighbours U,V,W
have degrees one plus the digits of a sorted triple q. First
maximise the sum of those digits over full bases, breaking ties
by the lexicographically largest triple. Use the rays of F as
axes, with U,V,W assigned in the order of the digits. Each digit
counts how many of the two mates of that axis outside F must
occur again. We call q the profile.

With at least three loose bases, at most ten vertices meet the
ten edges. In particular there is a cycle. If any cycle contains
a full vertex, its two cycle neighbours have degree at least two,
so the best profile is at least 011. Otherwise all cycles are
entire components. A nontrivial tree would give more nonisolated
vertices than edges and is impossible. The only cases are then
a ten-cycle or two five-cycles with three isolated vertices.

Thus part 1 needs only seven profiles rooted at a full basis,
and the two cycle cases. For part 2 we may now assume at most
two loose bases, as in the computation. A full basis with two full
neighbours has a triple of at least 022. The maximiser has
profile 022, 122, 222 or 112. In this last case there is also a
basis with triple 022. Here we re-root at that basis and require
the maximum to be 112.

## 2. A choice of basis on the cycles

In the two cycle cases, take F on a cycle with axes of multiplicity
2,2,1. The neighbours U,V each have one further ordinary ray. As
usual an interior ray has no zero coordinate in F. A side is a
basis avoiding F with one non-interior ray, its normal. Let s(F)
count the sides.

**There is a choice with s(F) ≥ 5.** Indeed the two old pairs
of mates contribute two sides together. Every further side comes
from an extra neighbour of an axis, counted with its multiplicity.
Here extra means perpendicular without a basis together.

Suppose s(F) ≤ 4 at each cycle basis. Let M, L, J be the sums of
extra degrees at the ten ordinary rays, ten private cycle rays,
and nine rays in loose bases respectively. Then

    2M+L ≤ 20,      L ≥ 10,     M ≤ 5,     J ≤ M+L+6 ≤ 26−M.

The second inequality uses criticality. For the fourth, two
disjoint bases have at most one perpendicular pair between them.
Two zeros in the same row or column of their transition matrix
would give a common ray. Two in different rows and columns force
another zero by orthogonality of those rows and again a common
ray. Thus there are at most three extra pairs internal to the
three loose bases.

Each ordinary ray has at most one extra neighbour since a private
cycle ray in a common basis needs at least one of the two spare
sides. Use [046f (1)](../winner-backup/046f-both-mates-and-high-rays.md)
with A = 155524 and discard the nonnegative savings. All ordinary
rays have code 11, so their total cost is at most
20A + (535000−2A)M. The private cycle rays cost at most AL. For
the loose rays at most 18 incidences cost A, with later incidences
costing at most 26240 each. This gives

    10⁷ ≤ 20A + 223952 M + A(20−2M) + 18A + 26240(8−M)
         ≤ 58A + 209920 = 9230312,

a contradiction. Choose F maximising s(F) on the cycles. If k(x)
counts bases missing x but containing a neighbour of x, every
cycle basis B has

    Σ_{x in B} k(x) = 4 + s(B) ≤ 4 + s(F).

Indeed the two other bases meeting B contribute twice each, and
the sides once each. The program uses the same upper bound with
lower estimates of k.

## 3. Generating the remaining bases

Follow [092 §§2–4](../eight-off/092-nine-off-a-frame-at-fifteen.md).
Write R for the number of bases disjoint from F. With a full
basis R = 9 and the axes and their old pairs account for nine
rays. In §2 we have R = 10 and seven such rays. Label sides by
the axis perpendicular to their normal. If sᵢ count the sides
of each label, then sᵢ ≤ R−6 by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
At a private axis at least one side is needed.

An old normal can be used once more, with the numbers of such
uses given by q, or by (1,1,0) in §2. All other normals are
free and occur once or twice among the R bases. With h distinct
free normals the interior count m and repeated interior count p
satisfy

    m = 20−h or 22−h respectively,       p = 3R−Σsᵢ−m.

Require m ≥ 15 by [047f](../interior/047f-fourteen-interiors.md).
Apply the sign test of [056n §2](../base-types/056n-two-threefold-rays.md).
An interior basis has three distinct projective octants. A side
has octant word 0i or its complementary pair, determining the
sign of its normal. Each octant common to the interior bases
must be missed by a side of each label.

[flat.py](flat.py) identifies side lists up to axis permutations
preserving the chosen triple, sign changes and relabelling free
normals. For each label, sign and multiplicity, the number of
uses of free normals determines the number of such normals.
We also record old uses separately. Among the remaining images
minimise the sorted list of interior words. For the stabiliser
use all row permutations respecting these data **and equality of
free names**. In particular distinguish two different twice-used
normals of the same sign when a label has four sides.

[flat.cpp](flat.cpp) identifies p disjoint pairs of slots of
equal octant. Two sides with the same label cannot share an
interior. At the shared interior there is a unique normal of
that label, and sharing two rays forces equality of the bases.
Start the graph on the R rows with shared normals. Permit each
new join only at prior distance at least four. Keep increasing
lists of identifications, rejecting a prefix when a symmetry
makes it lexicographically smaller as in 092 §3. Unused slots
are private interiors. Finally construct the entire basis graph
and test the root choice of §1 or §2.

## 4. Testing extra pairs

At this point the adjacencies of the axes are known. Any further
perpendicular pair must involve an interior. Test the initial
triangles and squares, the degree sum bound N−12 in a basis and
the k bounds of 092 §4. Use the signed log orders of
[047d](../interior/047d-orders-of-signed-log-ratios.md) and
the projection groups of
[051l](../connectivity/051l-quadrant-switches.md). Each interior
occurs at most twice.

Use the version of [seven_contacts.py](../large-stars/seven_contacts.py)
given by the source function in [run.py](../eight-off/run.py).
It forms the whole list of independent selections meeting every
basis in the initial graph. Each gives a row of candidate extra
pairs, those between two selected rays. One of these pairs must
be imposed to destroy the colouring. Include also a row for
each ray still needing an extra neighbour, which here means a
private ray or an ordinary ray with at most one ordinary mate.
The justification is in 046f §1.

Discard supersets of earlier rows as convenient. Branch on a
short row, forbidding previously tried choices in its siblings.
Update incompatible pairs after each choice. A candidate in
conflict with every available entry of one row may be removed.
A row with no available entries closes the branch. All cases
close before reaching the interval test.

## 5. Reproduction

Use Bash, Python 3 with assertions and a C++20 compiler. The
positive second argument to the flat generator imposes a minimum
number of loose bases. A negative argument imposes the strict
upper bound given by its absolute value.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-094.XXXXXXXX")
python3 -B flat.py build "$w"
for k in 011 012 111 112 022 122 222
do
    case "$k" in
        022|122|222) h=0 ;;
        *) h=3 ;;
    esac
    python3 -B flat.py "$k" | "$w/flat" 22229 "$h" exec | "$w/run13"
done
python3 -B flat.py 022 | "$w/second" 22229 -3 exec | "$w/run13"
python3 -B flat.py cycles | "$w/cycles" 22129 3 exec | "$w/run13"
python3 -B tally.py
~~~

The three leading digits of 22229 and 22129 are the axis
multiplicities. Rows count retained initial requirements, summed
over the records reaching that stage. Every line had zero interval
tests and zero unresolved cases.

| Profile at F | Loose | Words | Records | Nodes | Rows |
|---|---:|---:|---:|---:|---:|
| 011 | ≥3 | 560 | 485,086 | 129,840,668 | 922,589,916 |
| 012 | ≥3 | 266 | 56,373 | 21,021,417 | 114,374,127 |
| 111 | ≥3 | 264 | 447,004 | 573,534,753 | 933,376,625 |
| 112 | ≥3 | 183 | 111,085 | 315,266,636 | 238,372,506 |
| 022 | any | 56 | 63,712 | 42,144,921 | 143,219,805 |
| 122 | any | 73 | 21,167 | 128,169,624 | 49,245,659 |
| 222 | any | 13 | 215 | 4,845,513 | 507,719 |
| 022, maximum 112 | <3 | 56 | 22,529 | 18,277,149 | 50,675,600 |
| cycles | 3 | 2,291 | 958,092 | 125,879,436 | 1,395,686,612 |

## 6. Effect on enumeration

[tally.py](tally.py) gives **93** exclusions by part 1 and **35**
additional exclusions by part 2. Four of the additional exclusions
have maximum 112. This leaves 298 flat patterns. Together with
[098a](../threefold/098a-counting-the-patterns.md), 2,587 of
9,388 thirteen-base incidence patterns on 29 rays remain. These
are necessary tests only.

With the local archives, use the --timing option. Compare the
[initial and clipped trials](../flat-cost/032b-which-slow-cases-survive.md)
and the weighted probes in 098a, all restricted to 29 rays,
thirteen bases and the flat stratum.

| Sample | Total | Part 1 removes | Part 2 removes additionally |
|---|---:|---:|---:|
| Initial trials reaching the time limit | 10 | 1 | 2 |
| Clipped trials reaching the conflict cap | 143 | 35 | 5 |
| Weighted probes, count | 31 | 6 | 5 |
| Weighted probes, sum of estimates in hours | 884.69 | 179.55 | 135.36 |

In particular the tests cut work in expensive cases. The weighted
probes cover only twenty distinct incidence patterns. The sums
describe those probes, with no extrapolation to a full run.
