# A selection and one extra ray suffice through 31

Let X be a ray-critical uncolourable family of at most 31 distinct
real rays in dimension three. Impose every perpendicular pair and
every geometric basis. Closure adds a ray of X as soon as two
different perpendicular neighbours of that ray are known.

**Theorem, partly computer-assisted.** If S is independent and
meets every basis except B, then for **each** b in B

    closure(S ∪ {b}) = X.

There is no sign condition, cap condition or bound on the number
of bases. This includes the case of deleting a private ray and
taking any colouring of what remains. A private ray belongs to
just one basis. If the other two rays of that basis were not both
zero, one could restore the deleted ray at zero.

**Field consequence.** Suppose S can be oriented so that every
two members have positive dot product. This includes any island.
Write L for the field generated over ℚ by squared cosines within
S, and F for the analogous field for X. Then **[F:L] ≤ 2**.
When S alone generates, F = L. In particular this holds if
some axis of B has two neighbours in S. Otherwise let u,v,w be
the unique neighbours of the three axes of B in S, respectively.
For p,q,r the three squared cosines between them,

    F = L(√D),            D = (1−p−q−r)² − 4pqr.

The proof of [064b](064b-the-field-from-an-island.md) now
applies through 31. In particular for an island with rational
internal squared cosines, rationality of the **entire** table
can be checked just by testing the displayed rational number
for being a square, or directly by closure in the first case.

## 1. The two sides

By [064](064-one-failure-generators.md) we need only consider
order 31. Let R be the closure of S and b together. By 064 §§1–3,
R contains all of B, at least four members of S and at least
four further rays interior to B. In particular R meets every
basis. Assume it is proper. By
[051s](../connectivity/051s-at-most-one-zero.md), the outside
rays form p matched pairs, p ≥ 7. Each is in a unique basis
consisting of the pair and a ray in R, called its normal.
All normals belong to S since S meets that basis. These are
the only edges into R. Thus the sizes r of R and p are

    (11,10), (13,9), (15,8), (17,7).

The lower bound of 11 on r was used here.

Write H for the members of R in at least one basis of R.
The three axes of B are in H. By 064 §1, for each axis some
blocker in S is in a basis in R with two interior rays. These
three bases are different. Their three blockers are different,
and their pairs together use at least four interiors. Thus

    |H| ≥ 10,      |S ∩ H| ≥ 3,      k ≥ 4,      k+p ≥ 11,

where k is the number of bases of R. The last inequality uses
[036](../frame-average/036-ten-bases-always-colour.md). Every
member of R outside H must be a normal, since each belongs to
a basis of X. Thus all of R outside H belongs to S.

## 2. What every colouring of R must lose

Mark the members of S with weights wᵢ counting their outside
pairs. They sum to p. A member of R outside H, or of degree
two in H and belonging to S, must have positive weight. In the
latter case it cannot gain a neighbour in R outside H since S
is independent. Every other degree-two vertex in H must gain
at least one neighbour in R outside H. We use here that minimum
degree in X is at least three by criticality.

For a colouring of R call a normal lost if it receives zero.
To extend, select one endpoint per pair at a lost normal and
none in the other pairs. The only restrictions are the contacts
between the selected endpoints. It follows that

* at least **three different normals** are lost, since two
  stars can always be filled by
  [056br §1](../base-types/056br-two-stars.md),
* their weights sum to **at least five** by the four-choice
  lemma of [041d §1](../matching/041d-five-loose-bases.md).

Also wᵢ ≤ p−5 since each individual member of R can be selected
in a colouring by [051e](../connectivity/051e-integer-forced-zero.md).

Every colouring of H extends to R, selecting every compatible
member outside H at once. There are no bases at the new vertices
and they are independent. This gives all the tests we need.
In particular, for a colouring c of H missing d < 3 members of
S ∩ H, at least 3−d different new vertices must have a neighbour
in c. Otherwise fewer than three members of S are lost.

## 3. Generating R

Use the triangle-covered graph generator of
[051g](../connectivity/051g-low-degree-mates.md) through 17
vertices, taking all 5,783,223 graphs without four-cycles.
For each eligible H and basis B, choose S ∩ H by forbidding
B, then branching on allowed choices in an unhit basis until
only B is missed. Require a blocker at each axis of B. Test
all possible sizes r using §1. List all ordinary colourings
of H as well, requiring each vertex selectable.

For each of the r−|H| new vertices, its neighbourhood in H
avoids S and has pairwise distances at least three in H.
Otherwise we would have a triangle at the new vertex or a
four-cycle. Generate all such neighbourhoods including the
empty one. Take multisets in increasing index order, allowing
equal neighbourhoods, but never two sharing two vertices.
Check the new-neighbour requirements from §2, then form the
maximal extensions of all H colourings. Check each member of S
occurs and at most p−5 compulsory normals occur together.
Try all weight vectors satisfying §2. An upper bound on the
remaining loss for each colouring is obtained by counting all
unallocated weight as lost. Finally apply the linear sign
test of [064e §3](064e-only-two-exceptions.md) to R, leaving
**every sign between members of S free**.

| r | Initial marks | Neighbourhood choices | After extensions | Weights | After signs |
|---:|---:|---:|---:|---:|---:|
| 11 | 42 | 0 | 0 | 0 | 0 |
| 13 | 3,140 | 34 | 34 | 86 | 22 |
| 15 | 344,377 | 27,086 | 22,064 | 4,622 | 120 |
| 17 | 74,979,574 | 14,089,827 | 5,243,492 | 88,231 | 66 |

The first column of counts includes the choice of B, the size
conditions, exclusion of a necessary new neighbour when r = |H|,
and the bound p on the number of compulsory normals. The
neighbourhood search also rejects any colouring of H itself
selecting more than p−5 compulsory normals.

## 4. Only 208 searches on outside contacts

At each weight vector attach the p pairs. Their order and the
order of endpoints can be fixed arbitrarily here. Take the loss
sets from §2, keeping only inclusion-minimal ones. For each such
set, list every selection of a single endpoint in each active
pair. Every row must contain a contact.

As in 064e branch on a new contact in an as yet unblocked row
with fewest possibilities. Each contact is tried separately.
In later branches of the same call exclude the earlier contacts.
Reject any new edge creating a triangle or four-cycle. A triangle
is impossible since the only bases outside R are the p specified
ones. After five, eight and eleven new edges use the linear sign
test again with no prescribed signs. This test remains valid on
partial graphs. For a path x,i,j,y the endpoint dot product is
nonzero by the four-cycle exclusion, or x=y, and its sign is
determined by the two oriented determinants on this path as in
064e. Every equation already imposed persists with further edges.

| r | Starts | Search nodes | Leaves with every row blocked |
|---:|---:|---:|---:|
| 13 | 22 | 65,262 | 0 |
| 15 | 120 | 484,132 | 0 |
| 17 | 66 | 182,490 | 0 |

This contradicts uncolourability and proves the theorem.

## Reproduction

Run here with assertions enabled. [thirty_one.cpp](thirty_one.cpp)
uses [supports.hpp](supports.hpp) for the neighbourhood choices
and [repairs.hpp](repairs.hpp) for the outside search shared with
064e. The latter runs here with no outside axes and the symmetry
shortcut disabled. No external graph files or solver are needed.

    set -o pipefail
    g++ -std=c++20 -O3 ../connectivity/low_degree_mates.cpp -o /tmp/ks-covered
    g++ -std=c++20 -O3 -march=native thirty_one.cpp -o /tmp/ks-recover31
    /tmp/ks-covered --list 17 | /tmp/ks-recover31

The covered-graph generator can warn about a renamed unused
entry point. A second check with interchangeable ends and pairs
grouped as in 064e gave the same 208 starts, then 1,255, 12,777
and 4,677 nodes by increasing r, again with no leaves.
