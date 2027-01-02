# The sharp bound with arbitrary powers of three

**Theorem, computer-assisted.** Suppose that in some orthonormal
coordinate frame each ray has a representative in ℤ[1/3]³ of squared
length 1, 2, 3, 5 or 6. Equivalently, the primitive integer vectors
have squared lengths

    d · 3^(2a),       d ∈ {1,2,3,5,6},       a ≥ 0.

Then an uncolourable family has **at least 31 rays**. At 31 it is
[Conway–Kochen](../../experiments/local-minimality/ck31.txt)
up to a common orthogonal transformation.

The analogous theorem at five is [110](110-five-adic-cells.md).
Here an overlap has thirteen rays, nine of which can transmit
information. An irreplaceable piece can now be very cheap.
The key is to charge **half a ray to each side** at the interface.
This gives a finite calculation even though the depth of the tree
is unbounded. Both theorems use all geometric pairs and bases.
The two primes are treated separately.

## 1. One cell and its four incident edges

Use the tree of [110 §1](110-five-adic-cells.md) at p = 3.
We give its complete local description so the finite computation
can work without coordinates. Subdivide each edge once. There
are now **cell nodes** and **edge nodes**. A side can begin at
either kind of node.

At a cell let the four arms correspond to (1,1,1) and the three
sign changes with a unique positive entry at position i. Use
coordinates indexed by i = 0,1,2 cyclically. The cell has three
axes Aᵢ. In the plane of the other axes u = eᵢ₊₁, v = eᵢ₊₂ make
the following two groups.

    positive group i      u−v,  u+2v,  2u+v
    negative group i      u+v,  u−2v,  2u−v

The eighteen positions are called ports. Denote the masks of
ports present by P and T, respectively, in group order, three
bits per group, low bit first. Call the slots of a group C, B, B′.
The nine ports of the first arm are P. The arm with positive
entry i uses group i of P and the other two groups of T.

The local constraints at a cell are as follows.

* The three axes form a basis.
* In plane i match the positive group to the negative group by
  fixing C and interchanging B and B′. Each matched pair forms
  a basis with Aᵢ.

All perpendicular pairs still count when the third ray is absent.

At an edge the nine ports in that arm are joined by a possible
ray W and three possible rays Dᵢ. For the first arm these are
W = (1,1,1) and Dᵢ obtained by changing entry i to −2.
On other arms apply the corresponding coordinate sign changes.

* W, Dᵢ, Cᵢ form a basis for each i.
* Dᵢ is perpendicular to Bᵢ₊₂ and B′ᵢ₊₁.
* On changing to coordinates across the edge by the half-turn,
  swap these last two ports for each i and leave all C fixed.
  W and the D rays stay fixed as lines.

This accounts for all **37 rays, 90 pairs and 22 bases** in a
cell with its incident edges. [three.py](three.py) checks the
labelling. Each axis belongs to one cell. Each W or D belongs to
the two cells of one edge. Each port continues through exactly
two arms of a cell, so its support is a path. Thus each cell to
edge interface has just the nine possible ports in common. Use
a finite supporting tree large enough to include the local nodes
of every constraint, possible by 110 §1.

## 2. A finite state calculation for an infinite family

Take a smallest uncolourable family within this arithmetic class.
It has n ≤ 31 since the example lies in G. Each ray has degree
at least three and occurs in a basis by the usual restoration
argument. At every interface mark all the ports present, even if a
side uses no constraint there.

Describe a side by its mask U of present ports, its number j of
other rays, and the set L of assignments to U extending across it.
Assignments are subsets of U. A missing continuation has j = 0
and allows every assignment, since the ports are independent.
A finite supporting tree can be stopped this way at each unused
arm. Measure the side by

    w = 2j + |U|.

The two weights across a cut sum to 2n. At a cell the sum of the
four incoming side weights plus twice the number of present axes
is 2n, since each present port at the cell contributes once at
each of two arms. At an edge use the two incoming sides and twice
the number of W,D present instead. These addition laws also hold
for a side computed from its children. Each port on the parent
interface continues into exactly one child and contributes one.
Each other local port continues into two children and contributes
two.

There is a centre at which each incoming side has weight at most
n. Walk into a heavier side whenever one exists. We cannot walk
back and the supporting tree is finite. Thus every side we need,
including the descendants of the incoming sides, has weight at
most 31. This proves the cutoff even for a very long chain of
repeated ports.

### Keeping just the necessary relations

For the same kind of side and mask U we can discard an entry
(j,L) if another entry (i,M) has

    i < j,       M ⊆ L.                                      (1)

Indeed use that side instead at the very same interface. Every
entry produced below comes from gluing finite pieces in the
specified coordinates of this tree. The arithmetic class is
preserved by all its half-turns. The only possible common rays
of opposite sides are ports by connectedness. The replacement
uses fewer rays, and a colouring would give compatible colours
on the old sides. Even extra geometric constraints on the new
family cannot spoil this implication. This contradicts minimality
of n within the class.

At equal cost coalesce only identical relations. In particular
this argument does not assume that a side realising a relation is
unique. The last step below checks that separately at equality.

### Local elimination

The driver [three.cpp](three.cpp) maintains a table C for sides
beginning with a cell and E for those beginning with an edge.
It uses one bit per possible set of ones among the nine ports.

* At an edge choose the D set. Any D needs W, its C and at least
  one of its two B neighbours by the basis and degree conditions.
  W needs at least one D and at least three neighbours among
  the C and D rays. Thus either there is no local ray or W and
  a nonempty D set. If no C gets one we can select W. Otherwise
  W must get zero. Each present D whose C gets zero must then
  get one, forbidding its two B neighbours. Intersect this rule
  with the child C relation after the three swaps.
* At a cell take the first arm as parent, using sign changes.
  Choose T and the present axes. Join three child E relations.
  For each trial set of ones on P and T, reject a matched pair
  of ones. An axis can receive one precisely when all its local
  ports receive zero, before imposing the axis-to-axis constraints.
  It is forced to one if present with any full pair of zeros.
  We need at most one forced axis, every forced axis possible,
  and some possible axis if all three are present. Project away T.
* Check degree and basis membership for the axes locally. For
  each present T port, at least one of its two incident child
  sides must have positive j, since its only neighbours here are
  its axis and its matched mate. The same check applies to all
  ports at a cell centre.

Build in increasing weight. At each weight first form C using
smaller children and then E, which can copy a C at this weight
by using no W,D. To see the only missing possibility, a child
of the same **positive** weight at a cell needs no axes and the
two other children of weight zero. Hence T is empty and P lies
in one group. In this case the cell just copies E on that group.
Repeat these copies and the no-cost edge swaps to closure.
Weight zero starts with the empty interface and its unrestricted
relation. Thus any finite side from the smallest family is
represented, including when a port goes through many empty cells.

## 3. Joining at the centre

At an edge centre try two C relations and any eligible local D
set with total order at most 31. Intersect the two relations in
the same coordinates with the local rule. **All intersections are
nonempty.**

At a cell centre join four E relations with the local axis rule.
Their weights can be taken in decreasing order, since signed
permutations induce all 24 permutations of the four body diagonals.
If the weights sum to s and a axes are present, the order is
s/2 + a. Require this to be at most 31 and at least the largest
incoming weight.

For fixed P,T, axes and four costs, group the candidate relations
at each arm in a binary tree. A node stores the intersection of
its descendants. If a local assignment works with four such
intersections, every tuple below them works. Otherwise split a
non-singleton group. Only a failure with all four groups singleton
is reported. This speeds up the test without changing the answer.

There are exactly **six failures**, all of order 31, with all
three axes, sixteen ports, and three further rays on each arm.

### Recovering the actual family

A relation on an arm could in principle be realised by several
different subtrees of cost three. For every failed join,
`identify` checks all possible last edge transitions to that
relation, including an empty edge and a cost-three C child. The
only possibility is **W with a unique pair of D rays**, using up
the entire cost of the arm. In particular there are no rays left
to place farther down that arm. Converting the six results back to
coordinates gives precisely the six signed permutations of the
example in the central cell.

Thus the smallest order is 31 and the argument applies to every
uncolourable family of that order. The proof uses no general
lower bound on real KS sets.

## 4. Reproduction

From this directory, with assertions enabled, run

    export TMPDIR="$HOME/tmp"
    g++ -O3 -std=c++20 three.cpp -o "$TMPDIR/three"
    "$TMPDIR/three" > "$TMPDIR/three.log"
    python3 -B three.py "$TMPDIR/three.log"

[three.cpp](three.cpp) uses exact integer and bit operations.
[three.py](three.py) checks the geometry and identifies the six
answers using [cells.py](cells.py). The table includes weight zero.

| Quantity | Count |
|---|---:|
| C entries | 171,820 |
| E entries | 232,272 |
| Edge joins including D choice | 1,208,587,581 |
| Cell groups before splitting | 53,142,249 |
| Cell tuples represented | 55,743,977,033 |
| Cell groups tested with splitting | 56,010,361 |
| Failed cell joins | 6 |

As a cross-check, compile with Clang and change the rejection
condition in `append` to just `t.v == v`. This still rejects an
identical relation at lower cost, but retains strict supersets
in (1). I get 378,731 C entries and 602,569 E entries. The larger
run tests 4,409,622,039 edge joins and represents 139,555,384,730
cell tuples. It gives the same six failures and coordinates.
