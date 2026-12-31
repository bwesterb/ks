# Fifteen unknown rays and a test using all outside colourings

Take X of **minimum cardinality** among uncolourable real systems in
dimension three. Keep all geometric pairs and bases. Fix a positive
definite metric over a real subfield K. A K-ray has projective
coordinates over K.

**Theorem, computer-assisted.** If at most fifteen rays are outside K,
one can keep the K-rays fixed and realise the exact graph arbitrarily
close over a field of degree at most **128** over K. The given placement
already has this bound unless two touching loose bases can move with the
remaining rays fixed, as in [072g](072g-twelve-unknown-rays.md). Even in
that case the transcendence degree is at most one.

In particular the squared cosines on **any sixteen rays** of a smallest
system determine its whole squared-cosine field up to an extension of
degree at most 128, with the same exception. See §1 for the extra
argument needed when the sixteen lie in three coordinate planes.
For the other rows of the degree table use
[072j](072j-fourteen-unknown-rays.md).

In a motion each connected component of moving rays has at least
**sixteen** members or is the exceptional six. Thus even with no
stationary ray assumed, two large moving components are impossible.
As in 072g §7 one uses the prescribed graph, even if a motion has
additional right angles at some times. The exception here permits
**repeated contacts**. The matching partition excluded through order 30
by [057zzw](../large-stars/057zzw-four-forced.md) requires distinct
contacts.

The useful extra method in this step is the comparison with the
**whole set of colourings on the covered part of the outside**. In the
last cases the allowable masks already determine which contacts must
have the same label in every proper three-colouring there, before the
outside graph has been chosen.

## 1. Reduction to a single component

Use the proof of 072g §§1–3. Every ray lies in a basis and has degree
at least three. Split off a connected component U of the non-K rays,
and let R be the rest. A mark of U has one neighbour in R, its contact.
This contact belongs to K. Two such neighbours would determine the
marked ray over K. Every basis meeting both sides has two marked members
in U with the same contact. These pairs form a matching, and we call them
crossing pairs. Several pairs may have the same contact.

For smaller components multiply the bounds through fourteen in 072j.
For positive sizes summing to fifteen, each at most fourteen, the product
is at most 64. Postpone the exceptional six as in 072g. Hence assume
|U| = 15, with |R| ≤ 16. The earlier preliminary reductions suffice
if they apply. An initial degree at most two removing at least three
rays costs at most 2·32 in total. Degree at most four removing at least
five costs at most 4·16. These cover the marked triangles, one unmarked
vertex, two wings at one vertex and the three contacting groups of
[072h](072h-three-pairs-of-marks.md).

Remaining cases have at least three marks, two unmarked vertices and
internal minimum degree two. Each unmarked vertex belongs to an internal
triangle. If there are no crossing pairs, both sides are covered by
bases and **at least nine marks** are necessary by
[073](../three-colours/073-seventeen-to-need-four.md).

For the assertion about sixteen measured rays, call their field of
squared cosines L. By [070c](../gram-modules/070c-eleven-rays.md)
we can take K = L except possibly when all sixteen lie in three
coordinate planes. In that case [K:L] ≤ 2. If at most fourteen
unknowns remain, or the fifteen split into smaller components,
we can afford this extra factor by the bounds above. Otherwise
R is exactly the sixteen. A nonaxis ray in R has at most two
neighbours in R, the normal to its plane and its mate in that
plane. Thus each nonaxis needs at least one edge to U. With at most
two axes this already requires fourteen marks. With three axes the
thirteen nonaxes cannot all be paired, so at least one of them
needs two edges to U. Again we need fourteen marks since each mark
has just one outside contact. The reductions with at most one
unmarked vertex cost at most 64 altogether, as required.

## 2. A small degree check without listing all generating graphs

Start at one mark s with degree one for its homogeneous parameter.
An additional mark copies the degree of one known neighbour, using its
fixed contact. An unmarked vertex can add the degrees of two known
neighbours. Repeatedly take the cheapest available construction,
including all subsequent decreases. If this reaches U, all remaining
requirements are polynomial in the parameter and at least one equation
is nonidentical by 072g §3. Only internal edges **other than the chosen
construction edges** need testing. Each mark already respects its
contact. The degree of any remaining edge equation is bounded by the
sum of the two assigned degrees.

Here is a short check that this sum is at most 128. Order the vertices
by final degree, placing the chosen predecessors first at equal cost.
This is possible since the first construction of a final cost uses
predecessors already at their final costs. For a mark, a cheaper
neighbour would reduce its own cost. For an unmarked vertex the two
predecessors have the two cheapest neighbour costs, counting ties.
So any earlier neighbour besides the chosen predecessors costs at
least as much as the more expensive predecessor.

List such constructions in order. A copy can only copy the latest
cost. A sum uses two earlier vertices without a common neighbour so
far, as otherwise a square results. Bound future costs by iterating
addition of the two largest. For each leaf keep as possible extra
edges only those obeying the predecessor bound and creating no square
with the construction. Use the resulting enlarged graph to check
minimum degrees and potential internal triangles. For each possible
extra edge of cost above 128 insert that one edge. If there are fewer
than nine marks, at least one possible edge between marks must still
have no common neighbour in the required graph, to be a crossing pair.

[construction_bound.cpp](construction_bound.cpp) visits 6,150,947 nodes,
reaches 187,949 leaves and tests 2,448 costly edges after these filters.
None survives. The bound is deliberately coarse. This computation
allows us to skip every one-mark generating case in the graph search.

## 3. Marks and masks

A mask lists the marks whose contacts are selected. It is bad if U
has no compatible independent selection meeting the internal bases
and the crossing pairs whose contacts are zero. Every colouring of R
must give a bad mask.

Use [components.cpp](components.cpp) as in 072j. At fifteen the new
filters omit one-mark generating cases and apply the nine-mark test
of §1. Both the generating test and the marked local reductions can
be run on forced marks before trying the optional ones, since adding
marks preserves an available construction. We also require **three
pairwise disjoint bad masks**, allowing the empty mask repeatedly.
Indeed remove rays of R in no basis of R. The remaining graph is
properly three-colourable by 073. Take each of the three colour
classes in turn, giving zero to all removed vertices.

| Stage | Count |
|---|---:|
| Connected square-free graphs on 15 vertices with minimum degree two | 25,757,799 |
| Matching choices reaching the optional marks | 28,252,395 |
| Markings reaching the mask tests | 393,046,107 |
| Passing the individual deletion test | 8,162,318 |
| Passing all mask tests | 1,167 |

Here and below counts are for the program's order of testing.
[fifteen.py](fifteen.py) checks the remainder.

| Next argument | Count |
|---|---:|
| [072i](072i-linked-wings.md), one basis | 629 |
| 072i, two bases with direct contact | 257 |
| 072i, two bases using both mates | 77 |
| [072k](072k-the-conic-of-the-mates.md), cubic and quartic | 117 + 5 |
| Partial parameter sweep, §4 | 50 |
| Single-sign positive-variable test of 072j §2 | 24 |
| Two specified paths, §5 | 2 |
| Comparison with R, §6 | 6 |

The local degree tests remove at least six rays at cost at most four.
The remaining nine then cost at most sixteen.

## 4. Sweeping a proper subset

Take a connected part S of the graph induced by marks. Each mark in S
depends by a projective isomorphism on the first one's parameter, by
[049h](../fields/049h-linear-relations.md). Form A from S by adjoining
vertices with two known neighbours, counting a fixed contact as known.
Use the same degrees as in §2. In each application |A| = 12. Every
vertex of A is covered by an internal triangle in A or a crossing
pair inside A. No crossing pair is split.

We claim that the first parameter satisfies a nonzero equation of
degree at most the maximum sum on the internal edges of A. The maxima
found are 4, 5 and 6 on 26, 23 and 1 cases respectively. Once the
twelve are known the last three cost at most two.

Suppose all equations on A were identities. As in 072g, remove common
factors in each homogeneous vector to obtain a placement of A together
with R at **every real projective parameter**, allowing coincidences.
The prescribed edges on this subset persist. This time the three
omitted vertices need not extend. By minimum cardinality the image
of the subset must have a colouring. Pulling it back respects every
prescribed edge and triangle, and gives equal bits on coincident rays.
R is still fixed, so its mask is bad in the original problem.

The checker takes a mark i in S and any outside contact j. At some
parameter **i is perpendicular to j**, since i runs over its entire
contact plane. This also holds if the planes defining the constraint
coincide. Try all compatible choices of bits on A and the contacts,
requiring the original internal triangles and crossing pairs in A.
For this test allow separate outside names for different crossing
pairs and for individual marks. This relaxes any further coincidences.
Add the edge ij. A conflict at an edge or a missed triangle excludes
the bits. If the resulting graph contains a square, one of its two
diagonals must have coincident ends, since two distinct rays have a
unique common perpendicular. **Try both diagonals**, merging only
equal bits and repeating the test. A loop is impossible. The checker
finds i,j with no surviving assignment. This proves the claim without
assuming that the partial placement remains injective.

## 5. Two particular path calculations

Use the graph6 strings and zero-based vertices given in the code.
The notation is that of [069d](../valuations/069d-polygons-and-motion.md)
and 072j. The diagonal metric is (x,y,1), with x,y positive. On a
five-vertex start the extra neighbour of the first vertex is (0,z,1).

* On the start (0,13,5,14,1) we get −y(2yz²+1) = 0, impossible.
* On (0,5,8,11) we get xy−x = 0 and −x²y²−xy+y² = 0. Thus y = 1
  and x²+x = 1. This gives the entire shape over a field of degree
  at most two with that metric. To orient the shape, the two outside
  contacts of the crossing pairs {1,9} and {3,8} are known and distinct.
  Indeed 1 and 3 have a common internal neighbour. Use each normal to
  the two pairs in the computed shape, and their prescribed images.
  Orthogonalise these two lines in order on each side and adjoin
  the common normal. An actual isometry between the two orthogonal
  frames sends each vector to its partner times a signed square root
  of the ratio of their squared norms. Three square roots suffice.
  The total degree is at most 16.

## 6. Comparing the complete outside type

Partition the marks according to equality of their outside contacts.
Start with crossing pairs and singletons. Merge groups arbitrarily
except that any two marks from groups to be merged must be nonadjacent
and have no common internal neighbour. Adjacency would already require
a crossing pair, and a common neighbour gives a square. Thus even
different crossing pairs can use the same contact.

A contact is **uncovered** if it lies in no basis of R. Every uncovered
ray of R must be a contact at a crossing pair by coverage in X. Try
each choice of these groups. Bad masks must be constant within each
group. Two additional requirements are as follows.

* For any two contacts some mask omits both by
  [051c](../connectivity/051c-sharp-two-zeros.md).
* Any subset of the selected uncovered contacts may be switched off,
  so all resulting masks must be bad too. With that restriction each
  contact must still occur at least once, since none can be forced
  to zero on at most sixteen rays by
  [051e](../connectivity/051e-integer-forced-zero.md).

Set all uncovered contacts to zero. The remaining masks must permit
a partition of the covered contacts into three classes by §3. Allow
empty classes. Across the six inputs the numbers of choices of groups
and uncovered contacts passing these tests are 0,1,4,7,7,20 in sorted
order. **Each of the 39 has a unique partition up to permutation**.
Between three and nine distinct contacts are covered and at most one
is uncovered.

Now enumerate every possible covered graph H in R through order
sixteen as in 073. Of 551,519 graphs, 2,439 have no proper
three-colouring and are excluded by 073. On each other graph try all
injections of the covered contacts, respecting the total size limit.
Use every proper labelling to test the partition just found. Also
**every KS colouring of H** must project to a remaining mask. Indeed
it extends to R by putting all uncovered rays at zero. These conditions
can be checked on partial injections, including the implications between
bits which hold throughout the mask list.

Discard an assignment when adjacent covered contacts and an edge of U
would give a square. For the 1,074 complete assignments remaining,
insert the known contacts and leave out any unknown edges of the
uncovered vertex. Check for squares and, with no uncovered vertex,
minimum degree three. This leaves 1,026 graphs. Each fails the
[squared-cosine interval test](../squared_intervals.hpp) at depth one.
All tests remain necessary with extra right angles allowed in the last
step.

## 7. Reproduction

Run in this directory with C++20, Python with SymPy, and nauty's
32- or 64-bit graph generator supporting order fifteen. Keep assertions
enabled. Only the fifteen-vertex generation is long. It can be split
using residue classes of geng and concatenating their outputs.

    g++ -O3 -std=c++20 construction_bound.cpp -o /tmp/cost15
    /tmp/cost15
    g++ -O3 -std=c++20 -DKS_COMPONENTS=15 components.cpp -o /tmp/components15
    geng -c -f -d2 15 | /tmp/components15 > /tmp/left15
    python3 -B fifteen.py < /tmp/left15 > /tmp/patterns15
    g++ -O3 -std=c++20 ../connectivity/low_degree_mates.cpp -o /tmp/covered16
    g++ -O3 -std=c++20 covered_contacts.cpp -o /tmp/join15
    /tmp/covered16 --list 16 | /tmp/join15 /tmp/patterns15

The final line is

    551519 2439 1074 1026 1026 0

[covered_contacts.cpp](covered_contacts.cpp) uses the graph list
generated locally. The two special paths use the labellings from
geng 2.9.3. As a check on the graph6 parsing, a vertical bar also
occurs **inside** one graph code. The separator between the graph
data and the masks includes spaces.
