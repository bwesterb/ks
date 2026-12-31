# If the original bases fail to span, at most ten rays carry all the repetitions

Use a finite list of distinct orthogonal triples of real rays
in dimension three. Require one selection in each and at most
one per perpendicular pair. Let n count the rays covered by the
list, T the number of triples. The seven-dimensional span
question is that of [067](067-seven-independent-frames.md), now
for the **listed bases alone**.

**Theorem, by hand.** Suppose the system is uncolourable and the
listed frame polynomials fail to span all seven dimensions.
There is a set S of **at most ten original rays** with the
following properties.

* Every ray in at least two listed bases lies in S. Every extra
  pair, meaning a perpendicular pair in no listed basis, lies
  wholly inside S or wholly outside it.
* The induced graph on S is an induced subgraph of one of
  two fixed graphs. One is the ten-vertex Petersen graph.
  The other is a triangle with a fourth vertex joined to
  each corner by a path of length two, with the three intermediate
  vertices distinct. This second graph has seven vertices.
* Put q equal to the number of listed bases avoiding S. Then

      2T − n + q ≤ 5.                                             (1)

  For the seven-vertex graph the right side is one. If the
  left side is positive in the triangle-free case, the full
  set of special directions in space must be a Petersen graph.

In particular **eighteen bases on at most thirty rays span
all seven dimensions**, as do eleven repeated rays at any
order. Another test starts with the repeated rays and takes
all their components in the graph of extra pairs. The graph
induced by this whole union must fit into one of the two
graphs if the span is deficient.

## 1. Special directions are closed under common perpendiculars

Take a nonzero harmonic cubic C orthogonal to all the listed
frame polynomials. As in 067 let U be the set of **all**
directions x at which C(x,−,−) is scalar on x⊥. We consider
directions in the whole real projective plane here.

C cannot be a zonal cubic (067, equation (2)). Its axis
would have no listed basis entirely nonorthogonal to it.
Thus every x in U has at most three neighbours in U, by
the binary cubic of 067 (1).

**Closure rule.** If distinct x,y in U are nonorthogonal,
their common perpendicular z belongs to U.

Use an orthonormal frame x,u,z with y = a x + b u and
ab nonzero. We have C(x,u,z) = 0. Since y is special,

    0 = C(y,−b x + a u,z) = ab (C(u,u,z)−C(x,x,z)).

Together the two equations say exactly that z is special.
The rule uses only symmetry of the trilinear form.

Consequently any two vertices of U are at distance at most
two in its perpendicularity graph. If U is nonempty, counting
from any one vertex gives

    |U| ≤ 1 + 3 + 3 × 2 = 10.

This argument needs no finiteness hypothesis on the zero set.
There are at most three special directions on **any** projective
line. Indeed among four there would be a nonorthogonal pair,
so the normal to the line would be special and have four neighbours.

## 2. When U contains no triangle

There is no four-cycle, since two rays have at most one common
perpendicular. Thus two nonadjacent distinct vertices have
exactly one common neighbour and adjacent ones have none.
For adjacency matrix A, degree matrix D and all-ones matrix J,

    A² = J − I + D − A.

Commuting the two sides with A shows that nonadjacent vertices
have equal degree. If degrees differ the graph is a star.
Indeed every two different degree classes are joined completely,
so triangle-freeness allows only two. There are no edges inside
either class and the absence of four-cycles makes one class
a singleton.

If regular of degree d, the graph has 1+d² vertices by counting
distance layers. Degrees zero through two give a singleton, an
edge or a pentagon. For degree three fix a vertex and its three
neighbours. The remaining six vertices have degree two among
themselves, so form a six-cycle. The two attached to the same
neighbour must be opposite on this cycle by the triangle and
four-cycle exclusions. This describes the Petersen graph.
Equivalently its vertices are the ten two-element subsets
of a five-element set, adjacent when disjoint. The smaller
possibilities, including the empty graph, are induced subgraphs
of this one.

## 3. When U contains a triangle

Take the triangle as coordinate axes. Being special fixes the
two equal transverse entries of C at each axis to minus one
half of its axial entry. The entry with three different
indices vanishes. Thus, for some real cᵢ,

    C(t,t,t) = Σᵢ cᵢ (5tᵢ³ − 3tᵢ(t·t))/2.

At a direction x, testing the scalar condition reduces to testing

    diag(c₁x₁, c₂x₂, c₃x₃) restricted to x⊥.

Indeed the terms involving t·t give a scalar on x⊥ when one
argument is x. If x has support i,j, use the other coordinate
axis and the unit direction of (xⱼ,−xᵢ) in this plane as
test vectors. The condition reduces to

    cᵢ xⱼ + cⱼ xᵢ = 0.

If x has full support, the three diagonal entries must be
equal. To see it, subtract the required scalar matrix. The
remaining diagonal form vanishes bilinearly on x⊥. Test it
on the two vectors xⱼ eᵢ−xᵢ eⱼ and xₖ eᵢ−xᵢ eₖ with i,j,k
distinct to force its ith entry zero.

Thus when all cᵢ are nonzero the additional directions are

    cᵢ eᵢ − cⱼ eⱼ for the three pairs,      (1/c₁, 1/c₂, 1/c₃).

The last is perpendicular to all three pair directions. The
pair directions are mutually nonorthogonal and each is
perpendicular to exactly one axis. This gives the announced
seven-vertex graph. A single vanishing coefficient leaves only
the original triangle and one pair direction. Two vanishing
coefficients give the excluded zonal case.

## 4. Returning to the original system

Take S to be the intersection of U with the covered rays.
A repeated ray is special by the two-frame criterion of 067.
If x in S is perpendicular to an original ray y and the pair is
extra, their completed frame has zero pairing with C since x is
special. A listed basis through y supplies a different frame
with zero pairing, so y is special as well.

Let h = |S| and bᵢ count listed bases with i members in S.
All rays outside S occur exactly once. Therefore

    n = h + 3q + 2b₁ + b₂,     T = q + b₁ + b₂ + b₃,
    2T − n + q = b₂ + 2b₃ − h.                                  (2)

The graph induced by S has at least b₂+3b₃ edges. In the
Petersen graph the number of edges minus vertices is five,
and passing to a nonempty induced subgraph cannot increase
this quantity. Add the missing vertices back in connected
order, gaining at least one edge per vertex. For a star or
pentagon the same argument gives at most zero.

In the seven-vertex graph there are nine edges. If S contains
the triangle, its three edges can contribute at most two to
b₂+2b₃, by uniqueness of the frame of a perpendicular pair.
If S omits a triangle vertex, removing that vertex removes
three edges, leaving a connected graph on six vertices with
six edges. Thus in either case b₂+2b₃−h ≤ 1.

## 5. Sharpness of the ten-direction bound for a cubic

Take C(t,t,t) = t₁t₂t₃. All six directions with coordinates
proportional to a permutation of (1,±1,0) are special. For
example at (1,1,0) the form vanishes on the plane spanned
by (1,−1,0) and (0,0,1). The four body diagonals are special
too. At (1,1,1) the restriction is scalar by invariance under
a rotation of order three about that axis. Signed changes of
coordinates preserve the condition. Thus U has exactly ten
members. This proves sharpness for the geometry of the cubic.
It gives no example of a KS system with deficient span.
