# Seven completes the single-prime theorem

**Theorem, computer-assisted.** Fix any prime p. Suppose that in
one orthonormal frame each ray has a representative in ℤ[1/p]³
with squared length in {1,2,3,5,6}. Equivalently, every primitive
integer representative has squared length

    d · p^(2a),       d ∈ {1,2,3,5,6},      a ≥ 0.

Then an uncolourable family has **at least 31 rays**, and equality
forces [Conway–Kochen](../../experiments/local-minimality/ck31.txt)
up to a common orthogonal transformation.

The same p is used on every ray. The exponent and d may vary
freely. This still leaves open the case of powers of three and
five used together. The theorem brings together [110 at five](110-five-adic-cells.md),
[110b at three](110b-powers-of-three.md),
[110c at two and all primes ≥ 11](110c-large-primes.md), and
the following argument at **seven**. Impose all geometric pairs
and bases.

## 1. The eight cuts

Use G and its tree of cells from 110c §1. The isotropic lines
modulo seven are the eight lines with nonzero coordinate squares
1,2,4 in some order, counted projectively. The overlap of each
cell with any neighbour has seven rays. In suitable coordinates a
step across an edge is the following involution.

    R = (1/7) ( 3   6  −2 )
              ( 6  −2   3 )
              (−2   3   6 )

Indeed the integral matrix is symmetric, squares to 49I, and
has rank one modulo seven. Its image modulo seven is an isotropic
line ℓ, its kernel the plane perpendicular to ℓ. Thus R takes
the integral lattice onto the neighbour for ℓ by the lift
calculation in 110c. Signed permutations give the other seven
directions of travel. Use local coordinates on each side so that
the incoming edge is in this standard orientation.

[seven.py](seven.py) constructs all eight overlaps and the change
of labels across a step. Each overlap is independent. Two distinct
overlaps at a cell meet in exactly one ray, and each ray belongs
to at most two of the eight overlaps. Consequently a ray continues
along a path in the tree. Every pair and basis occurs in a cell,
and every finite family has a finite supporting tree.

## 2. A replacement must fail on every branch

Suppose the conclusion fails. Choose an uncolourable family on
the fewest rays in this class. Among families of that size on
at most 31 rays and finite supporting trees for them, consider
a counterexample to the stronger claim that the family lies
in a **single cell of the tree** as a CK copy. Choose one with
as few cells as possible. Such a counterexample exists if the
minimum is below 31 or an additional example exists at 31.
The single-cell case was checked in 110 §5. No leaf can be
trimmed without losing rays, so both sides of any cut contain
exclusive rays.

On one side of a cut let P be the present rays in the overlap,
j the number of rays exclusive to the side, and L the relation
of assignments on P that extend to that side. Use coordinates
of the cell directly across the cut, the parent. Call an
interior set **eligible** when each of its members has degree
at least three and occurs in a basis in the set together with
its specified boundary. Any ray with all its neighbours in such
a local piece must meet these conditions by ray minimality.

We can discard a branch in either of the following cases.

* A branch costing strictly fewer than j rays has a relation
  contained in L on the same P. Substitution would leave a
  smaller uncolourable family, as in 110b §2.
* An eligible set Y in the parent, outside this overlap, has
  size at most j and relation contained in L with P. Allow
  empty Y when L is unrestricted.

For the second rule, substitute Y for the branch. A colouring
would extend across the old branch, so the new family is
uncolourable. By minimality the size has stayed fixed, Y has
size j and is disjoint from the remainder. By the choice of
tree the result is CK in some remaining cell.

That cell has to be the parent. Otherwise Y and P would all lie
in another overlap at the parent, which is independent. Now the
CK copy has rays outside the original overlap both in Y and in
the remainder. No basis can use one from each, since omitting
one CK basis while keeping every pair gives a colouring and
the two separate restrictions would still hold. Yet after
deleting the overlap, joining any two remaining CK rays from a
common basis gives a connected graph. [larger.py](larger.py)
checks all eight cuts, four leaving 25 and four leaving 26 rays.
This proves the second rule.

## 3. Every arm of the centre is a path

Give each side weight w = 2j + |P|. Use a central cell with every
incoming side of weight at most the order n, as in 110b §2.
For an edge farther from the centre, the outward weight cannot
increase. Indeed moving one cell inward, the new weight contains
the sum of the outward child weights plus a nonnegative amount.
Every port is counted at most twice. A port of the incoming
overlap can occur in at most one child.

The leaf calculation in §6 gives the following bounds for any
leaf on an outward arm. Its exclusive set X is eligible with P.
For every such leaf with w ≤ 31 surviving the second rule,

    |X| ≥ 5,     |P| ≥ 3,     |X| + |P| ≥ 9,     w ≥ 15.

If an arm contains two leaves, their sets X ∪ P meet in at most
one ray. Each set also meets the overlap of the arm at the centre
in at most one ray, since its own cut is a different edge.
The two sets charge the arm at least

    2(9 + 9 − 1) − 2 = 32,

impossible. Thus each nonempty arm of the centre is a **path**.
A nonempty arm means that the supporting tree uses that edge.

## 4. Building the path table

Use the seven-bit masks and 128-bit relations of [seven.cpp](seven.cpp).
Build a table of possible arm relations for w ≤ 31. The leaf
records start the table. At a new cell of a longer path there is
one parent overlap H and one different child overlap H′. Try
every H′ with H fixed. In local coordinates write P and Q for
their present sets, agreeing on the intersection. Let Y be the
other present rays of this cell. They must be eligible with P ∪ Q.

For a child record on Q of cost k, the new cost before turning
coordinates is

    j = k + |Q ∖ H| + |Y|.

Generate the local compatibility matrix between assignments on P
and Q by asking if they agree at the common ray and extend to Y.
Keep exactly those assignments on P whose row meets the child
relation. Turn the resulting relation into parent coordinates and
apply both rules of §2. Coalesce identical records at equal cost.

The table is built in increasing j. The checker verifies for each
new retained entry that its boundary size is at least three, its
cost plus boundary size is at least nine and its weight is at
least fifteen. Hence in forming the next entry |Q ∖ H| ≥ 2
and j > k. Since j ≤ 15 and k ≥ 5, it suffices to try |Y| ≤ 8.
These are inductive bounds, starting from the leaf check.

## 5. Joining the paths

At the centre let r count nonempty arms. Each weighs at least
15. Their weights sum to at most 2n, so 1 ≤ r ≤ 4. By symmetry
take the first of the eight arms and any r−1 others. The union
of the arm boundaries and the rays outside the central cell
costs at least 9r − r(r−1)/2. This leaves at most **22, 14,
7, 1** other rays of the cell for r = 1,2,3,4. These other rays
must be eligible using the actual union of the boundaries.
At r = 1 they must be nonempty.

Try the compatible masks and the remaining central rays under
that bound. For each mask take the arm relations that fit the
budget with the minimum costs on the other arms. As in 110b,
a group of relations can be tested at once by intersecting them.
Split a group if the simultaneous test fails, discarding tuples
whose minimum total cost is too high.

To test a group, choose a ray of an unhit central basis and
exclude its neighbours. When all central bases are hit, check
the arm relations. If an arm disallows its current ones, try
each allowed superset on that arm compatible with the choices
so far. This adds at least one ray at each step. Recheck all
arms at each such step, since a port may be shared. Success
certifies every tuple below the current group, including when
some assignments would also work on only a subcollection.

Every group closes. This contradicts the counterexample from §2.

## 6. Reproduction

From this directory use Python 3 and a C++20 compiler supporting
unsigned 128-bit integers, with assertions enabled.

    export TMPDIR="$HOME/tmp"
    python3 -B larger.py
    python3 -B seven.py > "$TMPDIR/seven.in"
    g++ -O3 -std=c++20 seven.cpp -o "$TMPDIR/seven"
    "$TMPDIR/seven" < "$TMPDIR/seven.in"

The leaf enumeration tries all eligible nonempty subsets of the
30 rays off the standard overlap through cost 15. Prune when even
the remaining available rays cannot supply degree three or a
basis. This gives **38,027** interiors with the full overlap
available. Then require eligibility again with each actual mask
under the weight cutoff. At cost three there are 208 distinct
mask and relation pairs, all replaceable in the parent. There
are none at costs one, two or four.

| Cost j | Leaf records surviving the parent test | Path records including leaves after both rules |
|---:|---:|---:|
| 5 | 60 | 60 |
| 6 | 342 | 342 |
| 7 | 438 | 144 |
| 8 | 1,029 | 834 |
| 9 | 1,877 | 1,259 |
| 10 | 3,363 | 2,094 |
| 11 | 5,857 | 3,642 |
| 12 | 9,839 | 5,999 |
| 13 | 3,438 | 1,809 |
| 14 | 36 | 6 |
| 15 | 0 | 0 |

There are **16,189** path records. The final join counts follow.
The initial tuple count includes combinations individually in
range that can exceed the budget jointly.

| Arms | Initial groups | Tuples represented | Group tests after splitting | Failures |
|---:|---:|---:|---:|---:|
| 1 | 844,921 | 184,084,159 | 1,075,335 | 0 |
| 2 | 32,365,687 | 58,094,157,245 | 32,788,381 | 0 |
| 3 | 10,503,735 | 2,374,757,691 | 10,503,735 | 0 |
| 4 | 24 | 36 | 24 | 0 |

A rerun with the undefined-behaviour sanitizer gave identical
output. A preliminary version also closed when deferring the last
eligibility check on the central rays, thereby retaining extra
groups.
