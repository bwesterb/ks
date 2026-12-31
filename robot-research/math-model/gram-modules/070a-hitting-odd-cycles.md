# Hitting odd cycles recovers every ray and almost the entire field

X is a finite ray-critical uncolourable system of real rays in
dimension three. Use its perpendicularity graph and all geometric
bases. Let S be any set meeting every odd cycle, equivalently
such that the graph on X minus S is bipartite. Write

    L = ℚ(c(x,y) for x,y in S),      F = ℚ(c(x,y) for x,y in X),

where c denotes squared cosine.

**Theorem, by hand.** S generates X by taking common
perpendiculars present in the graph. Moreover **[F:L] ≤ 2**.
There is no bound on |X| in either assertion.

For instance, take any proper four-colouring. The union of
**any two colours** works. If that union contains three vertices
of internal degree at least two, or two such vertices that are
not adjacent, then **F = L**. Proper four-colourings always
exist, by the four antipodal pairs of open octants of a generic
frame. The two-colour statement does not assume the colouring
arises from octants.

Another example is the set Z in
[070](070-the-unsquared-gram-matrix.md). At a binary place we
may throw away **every** ray incident to a pole of maximal
order in the squared-cosine table. The remaining rays suffice
for the theorem.

## 1. Generation

Close S by repeatedly adding a vertex of X with two neighbours
already present. Each such vertex is the unique common
perpendicular of its two known neighbours. Call the result C.

Suppose W = X minus C is nonempty. Every member x of W lies
in a basis, since otherwise it could always be restored at zero
after deletion. Every basis meets S, and x has at most one
neighbour in C. Thus x has exactly one such neighbour h,
and its basis is x,h,y with y in W. The pair x,h determines y,
so the basis is unique. This gives a matching on W.

Colour C, possible by ray-criticality. Fix a bipartition of W.
In each matched pair select its member on the first side if h
is zero. Select neither if h is one. This hits every remaining
basis, respects all edges to C and is independent inside W.
Contradiction.

The same argument allows a useful weakening. Suppose S meets
each basis and A is an independent set disjoint from S such
that every basis **missed** by A contains at least two members
of S. Then S generates. In the proof each matched pair outside
C has its normal h in S, so it has a member of A. Use this
member in place of the first side.

In particular, for any two disjoint independent sets A,B the
remaining rays generate. With two 45° caps about perpendicular
axes, every ray has probability 2(1−1/√2) to be discarded in
a uniformly rotated frame. The caps are disjoint, and the rays
in either open cap are independent. Hence one can take

    |S| ≤ floor((√2−1)|X|).

This gives 12 through 31 and requires only two cap tests to
specify the set given coordinates. For the smallest possible
number of unrestricted seeds there are better bounds such as
[034b](../skeleton-general/034b-six-starting-rays.md).
Here the main property is which subsets work, including
the field assertion. Reconstruction assumes the graph or
instructions for the successive pairs.

## 2. A perpendicular pair leaves at most one sign root

We give a more general lemma. Let S be **any finite set of
distinct real rays in dimension three containing a perpendicular
pair**. Define L as above. Then all rays of S have projective
representatives and a common positive diagonal metric over a
subfield of ℝ of degree at most two over L.

Complete the perpendicular pair to a frame. All three squared
coordinates of any unit ray in S belong to L since the third
is one minus the other two. Call a ray with three nonzero
coordinates interior. For a ray x using both positions i,j set

    dᵢⱼ(x) = square class of xᵢ² xⱼ² in L*/L*².

Work with additive notation for classes. If two rays overlap
in exactly two positions i,j, their labels there agree. Indeed
the square of their dot product gives 2 xᵢxⱼ yᵢyⱼ in L after
subtracting the squared terms. The assertion holds also when
the rays are perpendicular.

Suppose first there is no interior. On each coordinate pair
there is at most one class, common to all non-axis rays in that
plane. Scale the three coordinate axes by positive lengths λᵢ
with λᵢ² in L. The class of λᵢ² plus that of λⱼ² should be
the prescribed class on each pair i,j. Solve this along a
forest of pairs, starting each tree with length one. The
possible third equation can require just one more square root,
namely the root of a representative of the sum of the three
classes. After adjoining it all coordinate ratios in the
scaled frame belong to the resulting field. Its metric has
diagonal entries λᵢ².

Suppose next there is an interior u. For each interior x the
three labels d₂₃,d₃₁,d₁₂ sum to zero. Compare x and another
interior y. In the expansion of (x·y)² the three cross terms
have square classes given by the three label differences.
Here the class of a cross term means the class of its **square**.
Terms in distinct square classes are independent over L by
the elementary sign-change argument of
[049l §1](../fields/049l-signs-on-an-independent-set.md).

If the label triples differ, their three differences must
therefore be

    0, α, α           in some order, with α nonzero.

Indeed three nonzero differences summing to zero would have
to be distinct. If the zero is at dⱼₖ, the two non-L terms
must cancel. This says exactly

    xⱼ yⱼ + xₖ yₖ = 0.                                          (1)

Compare all interiors with u. For a fixed position of the zero
difference there is only one possible nonzero α. Two such
interiors project onto the same line perpendicular to the
projection of u in (1). If their α differed, their projections
would have to be perpendicular to each other as well.
Comparisons with different zero positions also require the
same α, since otherwise the comparison of the two interiors
would have no zero difference.

Now use uᵢ as scale on axis i. Every coordinate ratio of x
in the scaled frame has its square in L, with class zero or α.
For a non-axis plane ray the corresponding class is zero
by comparison with u. Thus one square root suffices for
**all** the ratios, with metric diag(uᵢ²), as claimed.

## 3. Finishing the proof and removing the last root

Every S meeting each basis contains a perpendicular pair,
since otherwise selecting S would be a colouring. Apply §2.
Taking common perpendiculars in the resulting metric uses
only linear algebra over that same field. All squared cosines
in the closure are therefore in it. This proves [F:L] ≤ 2
for §1, including its weakening.

The following give **F = L** whenever S generates, contains a
perpendicular pair and satisfies at least one of these tests.

* S contains a simple cycle of length greater than three.
* In the graph induced on S there are two nonadjacent vertices
  each having two nonadjacent neighbours.
* S is triangle-free and has at least three vertices of internal
  degree at least two.

To see this, list the possibilities left by §2 if a root
is needed.

**No interior.** S lies on the three coordinate planes.
A non-axis ray has only its axis and its unique in-plane mate
as possible neighbours. Those two are adjacent. Any cycle
using it must be their triangle, since the mate has the same
axis and no further possible neighbour. The three axes are
pairwise adjacent, so none of the tests can hold.

**Exactly two interior label triples.** By (1) the two groups
project onto two perpendicular lines in one coordinate plane.
Every non-axis plane ray must be in that very plane since its
two-position label agrees with both groups. Rotate the axes
in that plane to the two projection lines. Now S again lies
on the three coordinate planes.

**At least three interior label triples.** There is no non-axis
plane ray, since no label position is constant across the triples.
Every interior group is a singleton. Indeed, comparing with two
other groups fixes projections onto two different coordinate
planes by (1). The two known ratios determine the ray.
Interiors in different groups are nonperpendicular since (1)
leaves the product of the remaining two nonzero coordinates
in their dot product. Thus S consists of at most three axes and
at most four isolated vertices. Again the tests cannot hold.

In particular, for a union of two colour classes it suffices to
look for three vertices of internal degree at least two or two
nonadjacent such vertices.

## 4. How much does a completely arbitrary subset remember?

Combine §2 with [049l](../fields/049l-signs-on-an-independent-set.md).
**Any set of at least seven real rays** has all its projective
coordinates in some frame with a positive definite metric over
at most one square root of its squared-cosine field. For a set
with a perpendicular pair use §2. For an independent spanning
set use 049l §1 and diagonalise the resulting metric over the
same field. For an independent set spanning only a plane the
same proof uses two basis vectors and all triple products
are in the base field. Add an orthogonal third direction.

The extension degree can be four on six independent rays,
as in 049l §5. A metric and projective representatives over
a field would put all products of three consecutive unit
inner products around a triangle in that field, by cancelling
the normalisations. This explains why the degree-four example
also applies to this formulation.

## 5. Examples

Run `python3 -B odd_cycles.py`. The [checker](odd_cycles.py)
branches on a remaining triangle whenever possible, otherwise
on an odd cycle found by a breadth-first search. It tries
each possible first chosen member, forbidding earlier choices
in subsequent branches. Disjoint sets of remaining triangle
options give a lower bound. Counts are on labelled vertices.

| System | Smallest size | Number at that size | S also bipartite | Of those, passing the degree test |
|---|---:|---:|---:|---:|
| Conway–Kochen 31 | 10 | 344 | 204 | 92 |
| Peres 33 | 11 | 276 | 276 | 0 |
| Cubic 39 | 12 | 2,696 | 180 | 0 |

All these minimum sets pass the closure test. In fact **every
odd cycle transversal, of any size, gives F = L on these three
systems**. For Conway–Kochen and the cubic example this follows
from the odd degree of F over ℚ and the theorem. For Peres
the checker tries to hit every odd cycle while requiring all
internal squared cosines rational. It finds no such set.
The field lies in ℚ(√2), so any one irrational measurement
suffices. The smallest transversals actually contain at least
14 irrational measurements on unordered pairs.

It remains open here whether the last square root can be
necessary for an odd cycle transversal of a ray-critical KS
system.
