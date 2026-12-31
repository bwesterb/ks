# Five more rays still cannot force a one

**Theorem, computer-assisted.** Let S be either of the following
20-ray systems in real dimension three.

* Any 20-ray system forcing a zero. This is the unique pointed
  system of [051e](051e-integer-forced-zero.md).
* Any 20-ray system forbidding 00 at two terminals. By
  [051f](051f-two-zero-equality.md) this is the unique example
  of [051c](051c-sharp-two-zeros.md), in the integer representation
  of 051e with the last ray omitted.

Add at most five arbitrary real rays. In the resulting system
**every specified ray can be assigned zero**, even when all
geometric bases and perpendicular pairs are imposed.

In particular, a system forcing a one on at most 25 rays cannot
already force a zero on a subset of 20. The theorem is independent
of the pending general order-18 enumeration. The two-terminal
uniqueness result uses the restricted search of
[056bi](../base-types/056bi-two-zero-cost.md).

The point of the reduction is that new rays initially have no
coordinate restrictions. Either a colouring extends directly,
or the new rays can be constructed by taking common perpendiculars
of earlier ones.

## 1. Minimal extensions

Take a counterexample with the least number m of added rays,
where inability to give any single specified ray u zero counts
as a counterexample. Both original systems allow each zero. The
new rays therefore satisfy the following properties.

* Each occurs in a base. Otherwise give it zero after deletion,
  using a colouring in which u is zero if u remains.
* Each new ray other than u has degree at least three. At degree
  two it belongs to a single base and can be restored by inspecting
  its two mates.

Call rays already constructed old and the ones still to be
constructed new. If some new ray is perpendicular to two old
rays, we have a finite list for it, namely their cross products.
We prove that this can be done until just two new rays remain.
The case of one addition is immediate since it completes an
old edge.

We need a few facts about colourings of the old rays. Call j a
partner of i here if the two distinct rays cannot both receive
zero. These facts are checked directly in
[five_additions.py](five_additions.py).

1. In S each ray can receive zero and has at most one partner.
   In the first example there are no partners. In the second
   the only pair is 17 and 18.
2. In the second example, for i in {17,18}, there are eight
   colourings with i zero. Take any two pairs of distinct
   vertices outside {17,18}, allowing the pairs to overlap.
   At most seven of the eight colourings select both ends
   of either pair.
3. After adjoining one or two rays successively as cross products
   of two earlier rays, each ray can receive zero and has at
   most two partners. This is checked on the actual finite lists.

It suffices in these facts to exhibit a suitable family of
colourings by selecting independent sets meeting all bases,
leaving unused rays zero.

## 2. Finding a ray from two old ones

Suppose no remaining ray has two old neighbours. Every remaining
ray except possibly u has at least two neighbours among the
remaining rays. A remaining ray belonging to no triangle there
needs an edge completed by an old neighbour. Such edges form a
matching, since the old neighbour is unique and the partner in
its perpendicular plane is unique.

### Three remaining

They form a triangle, since at least two have internal degree
at least two. If u is in that triangle, select a different
member and give its old neighbour zero if present. If u is
old, at most two other old rays cannot be zero together with
u, by fact 3 or fact 1. The three triangle vertices have distinct
old neighbours whenever present, since two triangle vertices
already have their unique common perpendicular. Thus we can
select one of them compatibly with u zero.

### Four remaining

Their graph has a triangle. Otherwise it is a forest, since
a square is impossible, and cannot have three vertices of
degree at least two. The fourth vertex meets at most one triangle
vertex. It must therefore be u and lie in a base with its
triangle neighbour x and an old ray h. Choose an old colouring
with h zero and select x. This satisfies both new bases with
u zero.

### Five remaining

Here the old set is S itself. There is a triangle since a
matching cannot cover five vertices. If there is exactly one
triangle, the other two vertices d,e must be matched to each
other by an edge completed by an old ray h. Indeed each has
at most one neighbour in the triangle. Without the edge de
both have internal degree at most one. If both are matched
to distinct vertices of the triangle and also joined, there
is a square. Matching both to the same vertex is impossible.

Only one of d,e can meet the triangle. Meeting it at the same
vertex would create a second triangle, and meeting different
vertices would create a square. Thus one of d,e, say e, is the
degree-one vertex and equals u. Select a triangle vertex away
from d, choosing an old colouring avoiding its old neighbour
if necessary. Set d opposite to h and e zero.

Otherwise there are two triangles sharing their centre. There
are no further internal edges by absence of squares. If u is
a leaf, select the centre using an old colouring avoiding its
old neighbour. If u is the centre, choose one leaf of each
triangle. Each pair of leaves on one triangle has distinct old
neighbours. By fact 1, some choice across the two triangles
allows both old neighbours zero, so both leaves can be selected.

Finally suppose u is old. Unless the centre is always blocked
when u is zero we may select the centre. If always blocked,
the centre's old neighbour must be the unique partner of u,
so the second example applies. In each triangle the two leaf
neighbours are distinct from the centre's old neighbour. A
leaf adjacent to u itself cannot be blocked when u is zero.
Thus a whole leaf pair could be blocked only by selecting both
members of a pair outside {17,18}. By fact 2 some colouring
with u zero avoids both such events. Select one unblocked leaf
of each triangle.

All cases admit the desired extension. This proves that in a
counterexample there must be a constructible next ray.

## 3. Finite verification

Construct the first m−1 rays by successive cross products for
m ≤ 4, using the reduction above until two remain. With two
remaining, at least one is different from u and hence has at
least two earlier neighbours by its degree. The last must
complete an edge. Try all such completions. If an earlier
addition still lies in no base, it suffices to complete one
of its incident edges.

For m = 5 construct the first three rays in this way, then
handle the last two q,r together. Let Q be the set of missing
completions of earlier edges.

* If q and r belong to Q, try both. They can cover at most
  one earlier vertex beyond those covered by their individual
  completions, via a shared base containing both.
* If just q belongs to Q, r must complete an edge from q to
  an earlier t. Any earlier vertex still needing a base after
  adding q must be t.
* If neither belongs to Q, both must share a base with the same
  earlier ray t. At least one of q,r, say q, has a third
  neighbour a. Try q as the common perpendicular of t and a,
  then r as that of t and q.

When constructing the first rays, use the least available
member of a proposed group at each step. This loses no group
since adding more rays preserves all available constructions.
No such order restriction is put on the last completion or
the last two rays. For the colour test retain only lists in
which all additions belong to bases and at most one has degree
two. Intersect the independent selections hitting every base
until the intersection is empty.

Run `python3 -B five_additions.py` from this folder. Arithmetic
is in the basis 1,t,t²,t³ of 028 with t⁴+2t²=1. For a projective
key the code multiplies by a scalar making the first nonzero
entry rational, then uses a primitive integer coefficient
array with that entry positive.

| Additions | First example, constructed groups | Colour tests | Second example, constructed groups | Colour tests |
|---:|---:|---:|---:|---:|
| 1 | 1 | 5 | 1 | 5 |
| 2 | 79 | 157 | 65 | 124 |
| 3 | 4,023 | 1,223 | 2,874 | 752 |
| 4 | 173,579 | 9,314 | 111,527 | 5,174 |
| 5 | 173,579 | 123,516 | 111,527 | 74,781 |

The groups are the rays constructed before trying the last
completion or the last two rays. Different groups can give
the same final graph. Every tested graph allows every zero.
