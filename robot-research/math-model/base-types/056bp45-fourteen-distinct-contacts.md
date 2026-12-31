# When 31 contacting basis pairs use only fourteen right angles

Take nine distinct orthonormal bases in real dimension three.
Write J for the number of disjoint basis pairs in contact,
and E for the number of different perpendicular ray pairs
witnessing those contacts. Take J = 31 and J ≤ 25 on each
eight. Unlisted geometric bases are allowed.

**Theorem, hand proof.** Either E ≥ 16 or **E = 14**. At
fourteen the list has a unique form up to orthogonal maps,
relabelling and three free pairs in one plane. In suitable
coordinates the fixed rays are precisely the thirteen
Yu–Oh rays, the nonzero triples on {−1,0,1} up to sign,
together with the four

    (2,1,1), (2,1,−1), (2,−1,1), (2,−1,−1).

The three pairs in the plane normal to the first axis are
arbitrary subject to distinctness.

The classification in [056bp41](056bp41-repeated-nine.md)
also rules out 16 and 17 by computation. Here the point is
to derive the extreme arrangement directly. The proof uses
a product obstruction for two centres in §3 which works
outside this counting problem.

## 1. Counting repeated witnesses

Two distinct rays have a unique common normal. Thus the
ray graph has no square and a contact between disjoint
bases consists of a single perpendicular ray pair.

The five missing basis pairs include every intersection.
Each basis lies in at most two missing pairs, by deleting
it and using the eight-base bound. Call a ray occurring
in more than one listed basis a centre. Its multiplicity
is two or three. Call other rays private, and a basis
without centres loose.

Form a graph G on the centres by perpendicularity.
Distinguish its subgraph H of edges in a listed basis.
No listed basis can contain three centres, as the three
further bases at its members would be distinct. In
particular no edge of H can lie on a triangle in G.
A threefold centre is isolated in H since each of its
bases already has two missing pairs. Twofold centres have
degree at most two in H. Write a for its edge count.

Consider S = J−E. For a perpendicular pair xy with listed
multiplicities r and s, put b = 1 if it lies on a listed
basis and b = 0 otherwise. Its witness count is
(r−b)(s−b). A further basis on x is disjoint from a
further one on y by uniqueness of the common normal.
Thus only the following contribute to S.

1. An edge of G outside H contributes rs−1.
2. An unlisted right angle between centre x and private
   ray p contributes r−1. If the basis of p contains a
   centre y, charge this contribution to the unordered
   centre pair x,y. Choose either y if there are two.
   Otherwise charge it to the loose basis.

An unordered centre pair can receive this second charge
only if it is **nonadjacent and has no common neighbour
in G**. Indeed p is the common normal. A common neighbour
would equal the private p. If x and y were perpendicular,
x would be the third ray in the basis on y,p, contrary to
the unlisted right angle. At most one charge can go to
this pair, since p is unique and belongs to just one basis.

At a loose basis each centre can contribute at most once.
If two perpendicular centres contribute there, they must hit
the same slot, since distinct slots would produce a square.
Thus both can contribute together at only one loose basis,
and never if their edge lies in H or on a triangle of G.
In particular the contributing centres are independent
in H and include at most one member of each triangle of G.

## 2. Twofold centres only

Suppose there are s centres, all twofold. Then s ≤ 5
and the number of loose bases is L = 9−2s+a. Let e be
the number of edges of G outside H, and d the number
of nonedges of G with a common neighbour. With α the
independence number of H, §1 gives

    S ≤ C(s,2) − a + 2e − d + Lα.                           (1)

Here 3e counts edges outside H and C(s,2)−a−e−d counts
pairs eligible for a private charge. We prove S ≤ 15.

For s ≤ 2 this follows directly, using α = 1 when
s = 2 and a = 1. For s = 3 a triangle gives at most
9 + 3 = 12 by the loose-basis rule. Otherwise there are
at most two edges, with d ≥ 1 for two. If a = 0 use
L = 3, α = 3. If a ≥ 1 use α ≤ 2. These give S ≤ 15.

For s = 4,5 write m = a+e. The graph G has no four-cycle.
On four vertices it has at most four edges and at four
is a triangle with one pendant edge. On five vertices
here a ≥ 1. Again G has at most five edges in this case.
Indeed a vertex of degree three has a matching in its
neighbourhood and the remaining nonneighbour can see at
most one member of that neighbourhood. A vertex of degree
four permits at most two more edges, and at six all edges
are on triangles, impossible for H. Maximum degree at most
two also gives at most five edges.

The independence bounds below follow since H consists of
paths, possibly isolated vertices, or is a five-cycle.

| s | a in order | L in order | Upper bounds on α |
|---|---|---|---|
| 4 | 0,1,2,3 | 1,2,3,4 | 4,3,3,2 |
| 5 | 1,2,3,4,5 | 0,1,2,3,4 | 4,4,3,3,2 |

For four vertices use 2m−d ≤ 6 since at four edges
d = 2. Thus (1) gives at most 12−3a+Lα, which suffices
for a ≥ 1. When a = 0 the only concern is 2m−d = 6.
This requires a triangle, since a three-edge forest on
four vertices has d ≥ 1. The loose basis then contributes
at most two.

For five vertices, at five edges d ≥ 3. Indeed the graph
is connected and unicyclic. A cycle of length five gives
d = 5. A triangle with two pendant edges, or a triangle
with a path of length two attached, gives d ≥ 3 by direct
counting. Therefore 2m−d ≤ 7 except possibly at four
edges. If m = 4 and d = 0 the graph is a union of
cliques, hence a triangle and a separate edge. This
requires a = 1 since no H edge is on a triangle.
It gives S ≤ 15 directly. Otherwise use
S ≤ 17−3a+Lα, which is at most 15 in every column.

## 3. A product obstruction

The argument here is the two-by-two obstruction of
[057e §6](../frame-cliques/057e-seven-dense-frames.md)
and [056bs §2](056bs-three-centres.md), specialised
to the centre graph above.

Suppose three centres A,B,C form a path in G with both
edges outside H, and A,C are nonadjacent. Pick two bases
through A and two through C, all avoiding B. **The four
cross pairs cannot all be disjoint and in contact.**

Indeed suppose they were. A contact cannot use A or C,
since their common normal B is absent from the bases.
Each of the other two slots at A must hit a different
basis at C. A single slot hitting both would be the
common normal C of their two different targets. Likewise
for the slots at C.

Take a unit vector on B and horizontal unit vectors u,v
perpendicular to A,C respectively in B⊥. The two slots
at each A basis have the form

    u + t B,      u − B/t,

with t finite and nonzero since B is absent. Use the same
form with v at C. Each contact says that the product of
the corresponding slopes is −u·v. Multiplying the four
equations gives

    1 = (u·v)⁴,

impossible since u,v represent different rays.

## 4. A threefold centre

Let X be threefold. This spends three missing pairs, so
there are at most two other centres Y,Z, each twofold.
Without other centres S ≤ 12. With just Y there are four
loose bases. For X,Y nonperpendicular their pair contributes
at most two and the loose bases at most twelve. Otherwise
their pair contributes five but only one loose basis can
use both, giving S ≤ 5 + 9 = 14.

If Y,Z share a listed basis, there are three loose bases,
each contributing at most three. At most one of Y,Z can
be perpendicular to X. If one is, the other forms a pair
with X having a common neighbour. Thus the centre pairs
give at most five. Without such perpendicularity they
give at most four.

It remains to consider X,Y,Z with no H edges. There are
two loose bases. The five missing pairs have all been
spent on intersections, so every other pair is disjoint
and in contact. If G has no edge, the charges to centre
pairs are at most 2+2+1 and the loose charges at most
eight. With one edge the centre pairs give at most 5+2+1.
The loose bases give at most seven since the adjacent
centres can contribute together only once. With two edges §3 gives a contradiction.

Thus S > 15 requires a triangle on X,Y,Z. Its direct
contribution is 5+5+3 = 13. A loose basis cannot use Y.
Indeed it then hits Y by a slot in the plane X,Z having
both components nonzero. The loose basis cannot also
use X by the triangle rule. Therefore to contact the
three X bases it needs three different slots, as in §3.
But its slot in the plane X,Z can hit only Y among rays
of X⊥, and none of the X bases contains Y. Likewise a
loose basis cannot use Z.

Each loose basis consequently contributes zero or two.
Thus S > 15 implies S = 17 and both use X. This proves
the numerical assertion.

## 5. Rigidity at S = 17

Use X,Y,Z as orthonormal axes. One loose basis U has a
horizontal slot in X⊥. Write its other two slots as

    X + t D,      X − D/t,         D = a Y + b Z,

with a²+b² = 1. All a,b,t are nonzero, since Y,Z are
in other bases. Neither the horizontal slot nor the Y
centre can be used to contact a Y basis. Indeed the
horizontal slot has both Y,Z components nonzero and the
private slots of a Y basis lie in the X,Z plane with
both components nonzero.

The oblique slots therefore hit the two Y bases in some
order, one each. In the X,Z plane their projected slopes
are tb and −b/t. Each projected ray is a member of its
corresponding Y basis, being perpendicular to the target
there. The two slopes have product −b² strictly between
−1 and zero.

For the other loose basis V, the projected slopes must
select **the very same members** from those two bases.
Changing one replaces a slope p by −1/p, making the
product positive. Changing both gives a product below
−1. Similarly the projections in the X,Y plane hit
exactly the same two choices at the Z bases.

Thus V has the same absolute coefficients of D as U,
by the products in the two planes. Its horizontal slot
differs from that of U, so choose the sign to write
D′ = aY−bZ. Equality of the slope sets in the X,Y plane
says the two oblique coefficients are the same unordered
pair for U and V. Equality in the X,Z plane says this
pair is its own negative. Hence t² = 1.

Oblique rays of U,V cannot now be perpendicular since
their products are 1 ± D·D′ with |D·D′| < 1. A horizontal
slot of one cannot hit an oblique slot of the other since
D,D′ differ as rays. Their required contact must therefore
be horizontal, so D ⟂ D′ and a² = b² = 1/2.

Put D₊ = (Y+Z)/√2 and D₋ = (Y−Z)/√2. The six bases away
from X are now exactly

    {D₋, X+D₊, X−D₊},     {D₊, X+D₋, X−D₋},
    {Y, X+ε Z/√2, X−ε √2 Z},       ε = ±1,
    {Z, X+ε Y/√2, X−ε √2 Y},       ε = ±1.

In the frame X,D₊,D₋ these give the claimed seventeen
rays together with X. Add the three disjoint pairs on X,
avoiding all four occupied horizontal directions. The
listed intersections are precisely the three among the
X bases and one at each of Y,Z. The X bases contribute
eighteen contacting pairs with just four witnesses.
Among the remaining six bases there are four contacts
by Y,Z, eight between the loose bases and the Y,Z bases,
and one between the loose bases. These use ten different
witnesses. Thus J = 31 and E = 14, and deleting any basis
leaves J ≤ 25.
