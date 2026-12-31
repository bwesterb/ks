# At most 36 contacts among ten disjoint bases

Use pairwise disjoint orthonormal bases of real rays in dimension
three, with no orthogonal triple assembled across three bases.
A **contact** between two bases is a perpendicular pair across them,
necessarily unique. Join bases by an edge in H if they lack a
contact. Write U for the number of edges of H.

**Theorem, computer-assisted.** The following bounds hold.

| Bases | Minimum required U | Maximum allowed contacts |
|---:|---:|---:|
| 9 | 6 | 30 |
| 10 | 9 | 36 |
| 11 | 11 | 44 |
| 12 | 14 | 52 |

At ten with U = 9, H consists of cycles and one path, possibly a
single vertex. At eleven with U = 11 it consists of cycles.

The nine-base bound is from [057i](057i-nine-disjoint-bases.md).
Here we obtain a list of **nine** possible slot patterns for
equality, each with a unique possible sign pattern up to ray
orientations. See [nine_classes.txt](nine_classes.txt), numbered
0 through 8 in line order. Class 4 is realised in
[057q](057q-thirty-contacts.md). The search below checks necessary
conditions only.

The main calculation proves that **no** nine bases with U = 6
accept a tenth disjoint base with at least six contacts under
the hypotheses above.

## 1. Reduction to four searches

On ten bases 057i gives U ≥ 8. For U = 8 or 9 the maximum degree
of H is at most U−6 by deleting any vertex. For U = 8 it must be
two by degree sum. We eliminate U = 8, and U = 9 with maximum
degree three, by deleting a vertex of degree U−6 and trying to
put it back.

The nine-base remainder with U = 6 has maximum degree at most
three by the eight-base bound in [057f](057f-almost-all-contacts.md).
Consider these four parts, named for their initial number of bases.

* **8.** If the maximum is three, delete a vertex of degree three.
  The eight remaining bases have the one possible signed pattern
  of 057i. Put the ninth back, missing three contacts.
* **4.** For maximum degree at most two, H consists of cycles and
  three paths, counting single vertices. If H is a triangle and
  three isolated edges, delete a triangle vertex. The remaining
  H is a perfect matching. Start with one vertex of each pair,
  add the four partners, and put back the ninth vertex missing
  both members of one pair.
* **5.** If two nonadjacent degree-two vertices can be deleted to
  leave two isolated edges and three isolated vertices, start with
  the three isolates and one endpoint of each edge. Add the two
  partners, then the two deleted vertices. Each misses two of
  the original seven. Try their neighbour sets in nondecreasing
  order of bit mask, allowing equality.
* **6.** The two remaining cases are three paths of order three,
  and a four-cycle with paths of orders 1,1,3. Delete three path
  middles in the former case, or the path middle and two opposite
  vertices of the cycle in the latter. The six remaining bases
  have every contact. Put the three vertices back, each missing
  two contacts to the original six. The three missing pairs
  are disjoint and can be taken in increasing mask order, or the
  first two coincide and the last is disjoint from them.

The elementary split at maximum degree two is checked by
`check_graphs` in [ten_classes.py](ten_classes.py). It lists the
15 partitions of nine into cycle and path orders and tries the
deletion for part 5. Precisely the three cases in parts 4 and 6
fail this test.

## 2. Listing the signed arrangements

[ten.cpp](ten.cpp) uses the complete patterns from
[seven.cpp](seven.cpp) and the sign and orientation rules of
[matching.cpp](matching.cpp), proved in 057i §§1–2. The complete
seeds of orders 4,5,6 have respectively 10,110,186 possible slot
patterns. Part 8 instead uses `EIGHT` from [nine.py](nine.py).

In parts 4 and 5, order the new matching partners by their
original endpoint. Require the initial complete seed to have
the least canonical pattern among all choices of endpoints.
On each addition check all complete seeds obtained by switching
this endpoint and any subset of the previous ones. This is the
same test as in 057i on four or five initial bases.

For each addition, assign all its contacts before assigning the
signs for missing contacts. Try all slots using labels in order of
first appearance and apply the triangle and quadrangle rules of
[057e](057e-seven-dense-frames.md) §2 on cycles of contacts.
Orient by the first contacting older base. Test the entry signs of
each frame product in all three orders of the middle base, and the
determinant signs. As in 057i, one can fix the base order first,
then label all slots in order of first use, then orient. Consequently
later appearances of fresh slots do not require changing any
earlier signs in the enumeration.

At nine bases append a tenth with two or three missing contacts,
requiring the new degree to be maximum in H. By §1 this suffices.

## 3. Exact filters

[contact_projection.hpp](contact_projection.hpp) implements the
homogeneous log conditions of 057f §2. We give details of the
pruning and arithmetic since the largest part has over four
million signed eight-base arrangements reaching this test.

For each change of frame use four positive costs at a contact and
nine at a missing contact. A cost is the negative log of an
absolute scalar product. Nonzero entries at a contact are given
by these four costs or sums of two of them, using the orthogonal
cofactor identity. The two pairs of costs have complementary
squared magnitudes. Thus equal costs imply equal complementary
costs, and strict order reverses on taking complements.

Process every entry of a matrix product equation, moving all
terms to one side. Two nonzero terms imply equal costs. A single
term against two or three terms implies a strictly smaller cost
for the single term than for each of the others.

First eliminate the equalities in both column orders, expressing
the costs in free positive variables with one positive denominator.
Reject a nontrivial equality of one weak sign. Add implied
complementary equalities and repeat. Project strict inequalities
onto the same variables. Reject nonpositive forms and opposite
pairs, normalising by gcd and checking all coefficients on hash
matches. For up to 128 contact costs add the reversed comparisons
for complementary costs, then check for cycles.

The elimination stores coefficients up to 16383 for at most
eight bases and up to 10⁹ thereafter. Cross products followed
by subtraction are at most twice the squared cap, fitting signed
32-bit and 64-bit arithmetic respectively. As in 057i, on exceeding
the cap even after normalisation, omit the incoming equation or
skip this test if back substitution is in progress. Stop the
test also if the common denominator or any scaled coefficient
exceeds 12000. The products checked here are at most 12000 times
the cap. Up to six rounds of adding complementary equalities
are tried. Early exits can only retain additional patterns.

Part 5 uses one more test on seven bases. Start with all strictly
positive forms, including the original costs, in free positive
coordinates y. Replace coordinate j by the positive form a·y/d
with d > 0 and aⱼ > 0. For every other form b·y/e the new
coefficients and denominator are

    b′ⱼ = bⱼ d,    b′ₕ = bₕ aⱼ − bⱼ aₕ  (h ≠ j),    e′ = e aⱼ.

Replace the chosen row by the old coordinate j transformed by the
same rule. Reject only when a required positive form has all
coefficients nonpositive. This is valid for any choice of pivots.
The code uses a guide row to select them, caps stored integers at
10⁸, and skips on overflow of this cap or dimension above 40.
Even the guide comparisons are bounded by 40·10¹⁶, within signed
64-bit range.

## 4. Counts and conclusions

Entries below are signed arrangements entering / passing the
filters in §3. Earlier levels use only §2.

| Part | 6 bases | 7 bases | 8 bases | 9 bases | 10 bases |
|---:|---:|---:|---:|---:|---:|
| 4 | 140292 | 1879881 | 4017685 / 33124 | 402807 / 2 | 490 / 0 |
| 5 | 19260 | 242015 / 10952 | 2929350 / 25393 | 644446 / 71 | 37571 / 0 |
| 6 | 194 / 88 | 51447 / 5146 | 325421 / 3313 | 6336 / 0 | 0 / 0 |
| 8 | — | — | 1 | 1545 / 3 | 451 / 0 |

This proves the ten-base claim. For eleven bases count missing
contacts over all deletions of one vertex. Each is counted nine
times, so 9U ≥ 11·9. At equality every deletion leaves nine
missing contacts and hence every vertex has degree two. Similarly
at twelve bases 10U ≥ 12·11.

For completeness, [ten_classes.py](ten_classes.py) repeats the
linear and complementary equality tests for the 76 nine-base
outputs using [orders.py](orders.py) with unbounded integers in
a different variable order. This removes both outputs of part 4
and one of part 5.

Group the 73 remaining arrangements by the following invariant.
Colour each base by its sorted triple of slot counts. Three times
refine its colour using the unordered triple of multisets of
neighbour colours at its slots, and the multiset of colours at
missing contacts. In every case the nine resulting colours are
distinct. Order by colour and number slots by first use. Every
base uses at least two slots so this determines the order. Orient
rays along a deterministic spanning tree of the nonzero scalar
products. Equality of the resulting strings of slots and signs is
therefore equivalent to isomorphism up to ray orientations.

The class counts are 1,1,1,1,3,1,3,60,2. Different classes have
different slot strings. Each line in `nine_classes.txt` gives the
canonical slot string, then a representative slot string and
its sign indices in the 057f convention. Dots denote missing
contacts and hyphens the diagonal, with entries in row order.

## Verification

Run from this directory with assertions enabled. The four C++
parts are independent and together used about 24 CPU minutes here.

    set -eo pipefail
    g++ -std=c++17 -O3 -march=native ten.cpp -o /tmp/ks-ten
    for part in 4 5 6 8
    do
        /tmp/ks-ten "$part"
    done | python3 -B ten_classes.py | diff - nine_classes.txt

The argument uses the earlier eight-base classification and
nine-base bound verified in 057i.
