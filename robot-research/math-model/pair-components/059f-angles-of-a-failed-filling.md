# The angles at centres that cannot all be zero

Work in real dimension three, with all perpendicular pairs
and a list of required orthogonal triples. Each listed basis
contains one of some distinct pairwise nonorthogonal centres.
Call its other two members leaves. A filling is an independent
choice of one leaf per basis, giving every centre zero.

**Hand theorem.** There is an exact obstruction in the angles
of the centres to the existence of *any* finite list of bases
forbidding this filling. It uses two products of orthogonal
projections and one scalar equation, with two weak inequalities.
For any fixed finite words the equation is a genuine polynomial
restriction, even on Gram matrices of rank at most three.

In particular, for a generic finite set of centres **every
finite list admits a filling**. For three centres that fail,
**any one squared cosine is algebraic over the other two**.
With b listed bases its relative degree is at most 8b−4.
This is a restriction on the centres alone, however the
individual bases were placed.

The problem here is precisely the initial filling needed in
[064zh](../island-skeleton/064zh-exact-extension-by-projection.md).
For the sharp example with three centres and six bases see
[056bs](../base-types/056bs-three-centres.md).

## 1. Two walks through the same plane

Write Pᵢ for perpendicular projection to the plane normal
to the unit representative Aᵢ. Start at any index i. A walk
returns to i after s ≥ 1 steps with consecutive indices
distinct. Its operator is

    M = Pᵢ P_{i_{s−1}} ⋯ P_{i₁} Pᵢ.

This is an operator of the starting plane, also written in
three dimensions with zero in the normal direction. Take
two returning walks at i of lengths s,t and operators M,N.
Write S,T for their symmetric parts. Take traces on the plane
or in three dimensions. Determinants below are **on the plane**.

The test for the existence of a finite obstruction is that
some two such walks satisfy

    det S ≤ 0,           det T ≤ 0,
    (tr(ST))² = 4 det S det T.                                   (1)

If b bases suffice for the obstruction there are walks with
s,t ≤ 2b−1. Conversely walks passing the test give an obstruction
on at most s+t−1 bases. They may introduce new rays.

To see this, give each pair of leaves one binary choice.
If choosing one leaf excludes a leaf of another pair,
it implies the other choice there. All implications have
their contrapositives. The choices are inconsistent precisely
if some leaf x implies its own partner y and y implies x.
Indeed in the absence of this obstruction, contract mutually
implying choices and order the resulting classes topologically,
implications pointing forward. In every pair use the later
class. The contrapositives ensure that every implication from
a chosen leaf leads to a chosen leaf.

Leaves in different pairs of one star cannot be perpendicular.
An implication across stars takes a leaf to its projection
in the new plane, since the excluded leaf is perpendicular
to it. Leaves shared between two pairs cause no problem.
Their partners give implications enforcing equal choices on
the shared ray. The projections between different planes are
invertible because the centres are nonorthogonal.

Thus a contradiction gives walks with

    Mx parallel to y,        Ny parallel to x,        x ⟂ y,       (2)

using paths in a graph with 2b vertices. Conversely, given (2)
include the starting pair x,y and the pair determined by the
arrival after each intermediate step on both walks. The same
implications now give a contradiction.

## 2. Eliminating the starting leaf

Condition (2) means that in the orthonormal basis x,y the
first diagonal entry of S and the second of T vanish. Thus
(1) follows immediately by multiplication of the matrices.

Conversely, if S = 0 choose y null for T, possible by its
determinant, and take x perpendicular to y. Otherwise choose a
unit x null for S and use x,y as orthonormal basis. Write

    S = [0 a]      T = [c d]
        [a b]          [d e].

The trace equation becomes

    e (4abd + b²e + 4a²c) = 0.

If e = 0 we are done. If e ≠ 0, take x′ = (−b,2a) and
y′ = (2a,b). They are nonzero and perpendicular. The first
is null for S and the second null for T by the equation.
This proves the equivalence.

## 3. A proper algebraic restriction

Write gᵢⱼ = Aᵢ·Aⱼ. In (1) use

    2 det S = (tr S)² − tr(S²),

and similarly for T. A cyclic trace of a product of projections
is a polynomial in the gᵢⱼ of degree at most the length of the
product. Expand Pᵢ = I − Aᵢ Aᵢᵀ. Each nonconstant term uses the
inner products around a cycle on the chosen indices. Consecutive
equal projections combine, also across the ends of the trace.
Transposition reverses a walk. Thus the equation in (1) has
degree at most **2(s+t)**.

For a simultaneous check that it is nontrivial, place all
centres in a plane, distinct as rays. Use the common normal
as first coordinate of the starting plane. Then

    S = diag(1,q),      T = diag(1,r),

where q,r are products of transverse overlaps, each of absolute
value strictly less than one. The difference of the two sides
of (1) is **(1−qr)² > 0**. So for any fixed two walks the
equation cuts out a proper algebraic subset of the space of
unit representatives. It has measure zero, for example by
rational charts on the sphere and the polynomial zero set
bound in Euclidean space. There are only countably many
finite walks. This proves the generic assertion, simultaneously
for every finite list of bases at the chosen centres.

For three centres call the signed unit inner products a,b,c.
After sign choices fix a,b in (0,1). The coplanar assignment

    c = ab − √((1−a²)(1−b²))

still has three different rays. The argument works even if
this value of c is zero. Hence the polynomial D(a,b,c) in
the trace equation really gives a nonzero polynomial in c
for **every** fixed a,b, when moved to one side. The product

    D(a,b,c) D(a,b,−c)

is even separately in all three overlaps, since changing
the sign of a representative does not affect a projection.
It gives a nonzero polynomial in c² over ℚ(a²,b²), of degree
at most 2(s+t) ≤ 8b₀−4 for b₀ listed bases. This gives the
claim with any of the three overlaps singled out.

## 4. A cut in a ray-critical KS system

Let R be any proper subset meeting every geometric basis
and closed under common perpendiculars present in the system.
In a ray-critical system every outside ray belongs to a basis,
has exactly one neighbour in R and therefore lies in a unique
outside pair labelled by that neighbour. This is the setting
of [059e](059e-twenty-through-thirty-one.md).

**For every colouring of R**, take the labels set to zero.
Among them there must be two returning walks satisfying (1),
using only transitions between nonorthogonal labels. If b of
the outside pairs have zero labels, both lengths are at most
2b−1. The conclusion needs no bound on the system size.

Indeed only those b pairs still need choices. Every leaf
in them is compatible with every selected member of R. If
the choices could be made, the system would be coloured.
Although the labels may include perpendicular ones, between
two such labels there is no implication. In coordinates at
the labels, leaves from the two planes have inner product
equal to the product of their third components. Neither can
vanish since both leaves lie outside R. So §1 gives the walks
as before.

In particular **at least three zero labels must participate**,
since one or two would be coplanar. When exactly three participate
they are pairwise nonorthogonal, so the degree bound of §3
applies.

To prove that last assertion, suppose one pair of labels
is perpendicular. The only possible transition graph on
three participating labels is a path, with middle label C.
The contradiction can be started at a C pair. Indeed on a
path from a literal to its partner and back all choices are
mutually reachable, and reversing and taking partners shows
that their partners are in the same class.

In the plane C⊥ the two common normals of C with the two
end labels are nonorthogonal. This follows by taking the
inner product of the two cross products, since the end
labels are perpendicular and neither is perpendicular to C.
Orient the normals acutely and put a 90° interval around
their midpoint, containing both strictly inside. Every
two-step excursion to an end label and back takes the
closed interval strictly inside itself. In slope coordinates
with the corresponding common normal at zero, it multiplies
by the squared overlap in (0,1). At least one leaf of the
starting pair belongs to the interval. No returning walk can
send it to its partner. This contradicts (2).

## 5. Examples

In the numbering of [056bs §5](../base-types/056bs-three-centres.md)
the two implications start in the first Z pair and read

    8 → 0 → 5 → 9,         9 → 6 → 3 → 11 → 7 → 8.

Thus the walks use the centre sequences ZXYZ and ZYXZYZ.
The second revisits a pair at Y.

Here is another way to get examples. Take three unit centres
with the same pairwise product p in (0,1). A full turn U
through the three planes, starting and ending at the first,
has plane trace 3p²−p³ by expansion and determinant p³.
For the determinant, orient each plane by its unit centre.
The signed area factor of projection between two planes
is the inner product of their normals.

Choose p so that

    √p (3−p) = 2 cos(π/(2n)),         n ≥ 2.

There is a unique such p since the left side increases from
0 to 2. The eigenvalues of U are p^{3/2} exp(±iπ/(2n)).
Thus Uⁿ has trace zero, so its symmetric part has trace
zero as well. In some orthonormal basis both its diagonal
entries vanish. This gives (2) with M = N = Uⁿ. For n = 2
one may take **p = 2−√3**, giving a construction with at
most eleven bases.

Conversely, no transcendental p in this same interval admits
a finite obstruction. For two fixed walks D(p,p,p) is
a nonzero polynomial since at **p = −1/2** the three unit
representatives are coplanar and distinct as rays. Hence
this family has infinitely many exceptional overlaps but
only algebraic ones.
