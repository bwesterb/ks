# The last eleven-base pattern on 29 covered rays

**Theorem, computer-assisted.** Suppose 29 distinct real rays in
dimension three are covered by precisely eleven orthogonal triples.
Require all perpendicular pairs and all geometric triples. Then the
system **is colourable**.

Here is the list of exclusions, using the numbering of
[flat11.txt](../flat-data/flat11.txt). By
[027c](../zero-arcs/027c-nine-required.md) an uncolourable system
would have four centres occurring twice and 25 private rays occurring
once. Join centres contained in a common triple.

| Lines | Graph on centres | Exclusion |
|---|---|---|
| 1, 2 | Has a triangle | [056g](056g-twenty-nine-rays-eleven-bases.md) |
| 3 | Path on four vertices | [056h](056h-four-centre-path.md) |
| 4 | Path on three vertices and an isolated vertex | This note |
| 5 | Two disjoint edges | [056i](056i-two-pairs-of-centres.md) |
| 6 | One edge | [031g](../flat-continuation/031g-line-six-at-most-35.md) and [042c](../three-bowties/042c-marked-comparisons.md) |
| 7 | No edges | [026g](../flat-winners/026g-no-four-bowties.md) |

This list is exhaustive. Without a triangle every centre has at
most one centre mate in each of its two bases. There is no
four-cycle by uniqueness of the common perpendicular.

The new step on line 4 counts contacts after deleting **two**
bases. It forces the isolated centre to be perpendicular to
a ray in one of them. Deleting just that basis then leaves at
most one triple of interiors.

## 1. Counting after two deletions

Assume line 4 is uncolourable. Name the centres a,b,d along
the path and y at the isolated vertex. The two bases containing
b are

    B = {a,b,c},       D = {b,d,e}.

The other bases are a wing through a, a wing through d, the
two bases through y, and five loose bases. Use m, q, z and
k = m+q+z as in [056i §1](056i-two-pairs-of-centres.md).
Let E be the number of extra pairs and put

    C = m(c)+q(c),       H = m(e)+q(e).

Both C and H are at most three by the private k bound. There
is no extra pair among a,b,d. The ray y has at most one neighbour
in their union of bases B and D. Indeed any two members of
B ∪ D lie together in a triple or have common perpendicular b.
Thus at most one extra pair joins centres.

After omitting B and D the remaining nine bases have just one
sharing pair, the two through y. Of their 35 disjoint pairs at
most **31 are in contact**. To see this, remove either of the
two bases through y. The resulting eight are pairwise disjoint.
They cannot supply three rays from three different bases forming
a triple, since such a triple would consist of centres. Thus
[057k](../frame-cliques/057k-eight-frames-and-four-more.md) gives
at least four missing contacts among those eight. The appendix
gives an alternative argument from 057i alone.

The omitted rays b,c,e have no extra pairs among themselves. All
surviving contacts come from extra pairs. Each extra pair gives
one contact, plus one more if incident to y. Hence

    E − m(b) − m(c) − m(e) + m(y) − q(b) − q(c) − q(e) ≤ 31,

since q(b), q(c), q(e) count the lost extra pairs at y. This is

    E ≤ 29 + k(b) + C + H − m(y).                               (1)

## 2. A loss table

We use [040d §3](../turn-count/040d-multiple-centre-mates.md),
including E ≥ 34. Here are all the angular figures needed.
Credit each centre of k ≤ 2 with 8580 as in that proof and
use the following baselines.

| Centre | a | b | d | y |
|---|---:|---:|---:|---:|
| Baseline | 432935 | 469805 | 413690 | 385065 |

Choose the names so d has no extra pair to y. If a has one,
it is the only one among centres. The baselines total 1701495.
Writing a loss for the baseline minus the actual upper bound
on a centre's cost, the following inequality is necessary.

    Sum of losses + 88940 Σ_private (2−m)₊
        ≤ 60930 + 73990(E−34).                                   (2)

Indeed F in 040d equals 8285445 at E = 33. The following
lower bounds on losses are additive at different centres.

| Condition | Loss at least |
|---|---:|
| Neither endpoint has an extra pair to y | 19245 in total |
| Additionally at such an endpoint with k ≤ 2 | 91480 |
| Instead at such an endpoint with k = 1 | 207961 |
| At y with m(y) ≤ 1 | 198180 |
| At y with m(y) = 2 and q(y) = 0 | 60225 |
| At y with m(y) = 2 and q(y) = 1 | 65130 |

For the first line each endpoint then costs at most 413690.
The two further bounds use upper costs 322210 and 205729
instead of 413690. At y the three costs are at most 186885,
324840 and 319935 respectively. These numbers follow by
subtracting 60770 m + 7925 q from the centre bounds in
[040c §3](../turn-count/040c-tangent-turns.md), with the low-k
credit and the changes in 040d.

## 3. Finding the coordinate frame

If y has no neighbour in B ∪ D, then C,H ≤ 2 by 056i §1.
Also k(b) ≤ 3. Indeed if k(b) = 4,
[Rule V at equality](../flat-continuation/031c-bases-and-ends.md)
forces b to have an extra neighbour h among the mates of y.
Then k(h) ≤ 3 and z(h), q(h), m(h) are all positive, so
m(h) = 1. This private h points to b in the terminology of
[058 §4](../neighbourhood-types/058-deleting-a-closed-neighbourhood.md),
which is impossible since b has centre mates.

Thus (1) gives E ≤ 36−m(y). If m(y) = 2 then E = 34, but the
loss is at least 19245+60225 = 79470, contradicting (2). If
m(y) ≤ 1 then 19245+198180 > 208910, the allowance even at
E = 36. Larger m(y) is impossible by E ≥ 34.

We have proved y has exactly one neighbour in B ∪ D. Orient
the path so it belongs to B. If it is b choose either orientation
for now. In all cases **m(y) ≥ 2**. Otherwise choose a shared ray
of B different from that neighbour and prescribe it at one. This
hits two bases and forces the neighbour to zero. Omit both bases
of y and meet the other seven with that prescription by 027c.
Erase all four private mates of y and select y. This would give
a colouring.

Use B as frame with axes a,b,c. Of the eight bases avoiding B,
let g count those consisting of interiors, rays with all three
coordinates nonzero. The other bases have one plane normal,
a neighbour of an axis, and two interiors. Let s₁,s₂,s₃ count
these side bases according to their axis. Then

    (s₁,s₂,s₃) = (k(a)−1,k(b)−1,C),      g = 10−k(a)−k(b)−C.

Indeed the extra neighbours contribute with multiplicity one
or two. There is one further side through d. This gives
s₂ = m(b)+q(b)+1. The analogous count at D gives
g′ = 10−k(d)−k(b)−H. Combining with (1) gives

    g ≤ 39−E−k(a)−m(y)+H.                                        (3)

We now choose B with **g ≤ 1**.

* If y is perpendicular to a, then H ≤ 2 by 056i §1,
  since y is perpendicular to none of b,d,e. Also k(a) ≥ 3.
  For g ≥ 2, (3) would require E = 34 and m(y) = 2 with
  q(y) = 1. The loss of 65130 contradicts (2).
* If y is perpendicular to c, again H ≤ 2. Since k(c) = 2+C
  and C ≥ 2, the extra pair yc gives m(y) ≤ 3 by the k sum
  bound. If m(y) = 3 it gives C = 2, so m(c) = 1 and (1)
  gives E ≤ 34. The private loss 88940 is impossible. Thus
  m(y) = 2 and the loss is at least 79470. We need E ≥ 35,
  and (1) gives E ≤ 36. For g ≥ 2, (3) requires k(a) ≤ 37−E.
  At E = 35 the further loss is at least 91480, exceeding
  the remaining allowance 134920−79470. At E = 36 the further
  loss is 207961 or more, again impossible.
* If y is perpendicular to b, then k(b) = 4. The extra pair
  joining b and y gives k(y) ≤ 3, hence m(y) = 2. Losses of at least
  19245+65130 = 84375 force E ≥ 35, and (1) gives
  E ≤ 31+C+H ≤ 37. Suppose g and g′ are both at least two.
  Then k(a)+C ≤ 4 and k(d)+H ≤ 4, so
  k(a)+k(d) ≤ 39−E. At E = 35 one endpoint has k ≤ 2,
  giving a further loss 91480, more than 134920−84375.
  At E ≥ 36 one endpoint has k = 1, losing a further
  207961, more than 282900−84375 even at E = 37.
  Hence orient the path to have g ≤ 1.

## 4. Checking the possible plane contacts

With at most one interior triple, the sign test of
[056 §3](056-six-after-deleting-a-basis.md) requires both octant
words at every side label. Thus 2 ≤ sᵢ ≤ 3. Let j be the label of
the plane containing y. Its two sides have identical words
because their projections are parallel in this plane. Hence
sⱼ = 3. Mark the side through d at label 2.

These are the counts up to sign changes of the coordinates.
In octant notation the action is simultaneous xor by a constant.

| j | (s₁,s₂,s₃) | g | Forms |
|---:|:---|---:|---:|
| 1 | 3,2,2 | 1 | 4 |
| 1 | 3,2,3 | 0 | 2 |
| 1 | 3,3,2 | 0 | 2 |
| 2 | 2,3,2 | 1 | 2 |
| 2 | 2,3,3 | 0 | 1 |
| 2 | 3,3,2 | 0 | 1 |
| 3 | 2,2,3 | 1 | 4 |
| 3 | 2,3,3 | 0 | 2 |
| 3 | 3,2,3 | 0 | 2 |

The interiors are all distinct, numbering 16+g. Use the
blocking rows and relations Rᵢ of
[056e](056e-seven-through-thirty.md), and the tests of
[056f §3](056f-thirty-rays-eleven-bases.md) with the following
details.

1. In plane 1 there is one pair of plane rays, the two private
   mates of a outside B. In plane 2 the unique pair is d,e.
   The marked side has normal d. Plane 3 has no pair.
   Every unmarked normal is unpaired. The two sides of y
   have a single normal, so merge their two Rⱼ groups at
   the start. All other unpaired normals are distinct.
2. Every unpaired normal has an interior neighbour outside
   its own side or sides. For y this follows from m(y) ≥ 2 and
   the fact that its only other possible extra neighbour is its
   axis. For any other unpaired normal, prescribe a shared axis
   different from its axis at one, meeting two bases. Omit
   its side and meet the other eight bases by 027c. If this
   side is unhit we could select the normal, a contradiction
   unless there is the required further neighbour.
3. For each of the two plane pairs both members have interior
   neighbours. Each private member has an extra neighbour since
   otherwise one could colour the other ten bases by
   [036](../frame-average/036-ten-bases-always-colour.md) and
   restore it if needed. The member d already has its two
   side endpoints. Require a mixed-sign Rᵢ in each such plane.
4. Use [051l](../connectivity/051l-quadrant-switches.md) with
   uᵢ = 8−sᵢ untouched bases at axis i. In plane i each
   interior has weight one except the endpoints of sides
   of this label, which have weight zero. At an unpaired
   normal allow at most uᵢ−4 additional interiors. In plane 3
   this applies to every group. A mixed-sign group or a
   group of weight exceeding uᵢ−4 must belong to the unique
   paired group when one exists. Use also the quadrant bounds
   of 056f §3 there.
5. Apply the one-contact test of 056f among the eight bases.
   The two through y cannot have another contact between
   their private rays, and any extra interior neighbour of y
   uses a contact with both. A new interior neighbour of d
   uses a contact with the marked side. The checker omits
   contact charges involving the two wings through a and b.

No symmetry reduction on further neighbours is needed.

## 5. Reproduction

Run in this directory with Python 3 and a C++20 compiler using
libstdc++.

    python3 -B last.py

[last.py](last.py) tries both possible words for the marked side
and the repeated normal, every multiset of words on the other
sides, and every possible interior word if g = 1. It uses
the build in [star.py](star.py) with
[last.hpp](last.hpp) and [last_search.hpp](last_search.hpp).
These implement §4. The signed log and triangle tests are
unchanged from 056f.

| Interiors | Forms | Search nodes | Surviving leaves |
|---:|---:|---:|---:|
| 16 | 10 | 272,572 | 0 |
| 17 | 10 | 2,167,189 | 0 |

All twenty forms close in 2,439,761 nodes.

## Appendix. Nine bases with a single sharing pair

Here is a second proof of the contact count in §1. It uses only
[057i](../frame-cliques/057i-nine-disjoint-bases.md) and applies
without any assumption of uncolourability. Suppose exactly one
pair of the nine bases shares a ray, and there is no orthogonal
triple assembled across three pairwise disjoint bases.

If at most three contacts were missing among disjoint pairs, then
deleting either member of the sharing pair would leave **exactly**
three missing on eight disjoint bases by 057i. All three omissions
would be on the seven common bases. The deleted basis therefore
has a contact with each of those seven in either extension.

In the unique necessary pattern of 057i, only two rows have all
seven contacts. Delete either such row and its column. Order the
seven remaining bases in any way. Renumber slots independently
within each remaining row by order of first appearance. The
10,080 patterns so obtained are all different, as checked by
`unique_extension` in last.py. Thus the contact pattern on the
seven common bases determines the missing row and the ordering.
Since every original row uses all three slots, at least two
slots remain visible in each row. This determines all slot
labels on the seven bases even where the deleted contact used
the third slot.

The deleted row has at least two slots each used at least twice.
Two contacts at one slot fix that ray as the unique perpendicular
to two specified distinct rays. Two fixed slots determine the
whole basis. The extensions would therefore be the same basis,
a contradiction.
