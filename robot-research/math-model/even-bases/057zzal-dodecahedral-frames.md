# Thirty rays with an even family of twenty bases

**Theorem, by hand.** There is an arrangement of 30 distinct
real rays in dimension three with exactly 20 bases, every ray
in exactly two bases, and **no further perpendicular pairs**.
Its basis-by-ray incidence matrix has binary row rank 19.
Thus full row rank, observed in all 21,153 graphs of
[057zzaj](../path-signs/057zzaj-signs-and-rank.md), already
fails on 30 rays in general.

The rays are indexed by edges of the icosahedron and the
bases by its faces. Equivalently, rays are edges of the
**dodecahedron** and bases are the three edges at each vertex.
There are exactly **two labelled placements** modulo orthogonal
maps, exchanged by an antipodal relabelling. The unlabelled
arrangement is unique. This includes placements in which
extra perpendicularities are allowed a priori.

This is a colourable arrangement. It has **36** zero-one
colourings and **60** proper three-colourings with named
colours. Exactly 30 of the 36 zero-one colourings extend to
a proper three-colouring with the ones as one colour class.

## 1. An edge formula

Put

    p = (1−√5)/2,        s = √(−p),        s⁴+s² = 1.

Take the twelve vectors given by cyclic permutations of
(0, ±1, ±p) with both signs independent. Each has squared
norm r = 2+p. Join a,b when a·b = p. These are the incidences
of an icosahedron. Indeed replacing p by its algebraic conjugate
gives the usual icosahedron coordinates with adjacency at
distance two. In the actual coordinates the chosen edges
are longer than the other non-antipodal chords.

For clarity, apart from the two antipodes on a given axis
all dot products are p or −p. The five neighbours of (0,1,p)
in cyclic order are

    (0,−1,p), (p,0,1), (1,p,0), (−1,p,0), (−p,0,1).

Among these, adjacency holds exactly for the consecutive pairs.
This description transfers to every vertex by coordinate signs
and cyclic permutations. Each edge thus belongs to two
triangles, giving 30 edges and 20 faces. For a chosen pole N
write Uᵢ for the five neighbours in cyclic order modulo five,
S = −N, and Lᵢ = −Uᵢ₊₃. The edges between the two pentagons
are UᵢLᵢ and Uᵢ₊₁Lᵢ.

Assign the following ray to the edge ab.

    w_ab = a×b + s(b−a).

Reversing the edge negates the vector. The summands are
orthogonal and |w_ab|² = r²−p²−4p = 4. On a face abc
the cross-product terms in w_ab·w_bc give p²−pr = −2p,
the linear terms in s cancel, and the remaining term is
−2s². Thus the dot product is zero. This construction works
more generally on triangles of equal-norm vectors with the
same negative inner product on each edge, using the square
root of its negative as the coefficient.

**Distinctness.** Over K = ℚ(√5), the element −p is not a
square since its conjugate is negative. Changing s to −s
fixes the twelve original vectors. An equality of two rays
would persist under this change. A vector w_ab and its
conjugate span the plane perpendicular to a+b. Hence the
sums on the two edges must be parallel, so equal up to sign.

The sum a+b determines its edge. Its dot with either endpoint
is r+p = 2+2p. At the two antipodes this value is negated.
At any other vertex the dot is one of 2p, 0, −2p. Thus
the only other possibility is the antipodal edge, and its
ray is the independent conjugate.

**No extra pairs.** Write J(a,c) = a·c−p. The part over K
and the coefficient of s in w_ab·w_cd are respectively

    J(a,c) J(b,d) − J(a,d) J(b,c),
    det(b−a,c−a,d−a).                                           (1)

Both would have to vanish. For edges sharing a, the first
expression reduces to 2J(b,d), giving exactly the faces.

Now take disjoint edges. If c = −a, both off-diagonal factors
J(a,d), J(b,c) equal −2p > 0, whereas J(a,c) = −2p² < 0.
The other diagonal factor could only be negative at d = −b,
and then the products differ since p⁴ ≠ p². This covers
any antipodal cross-pair by interchanging endpoints.

Otherwise all four factors are 0 or −2p. If none vanish then
−c and −d are the two common neighbours of a,b. These are
nonadjacent, as seen in the five-cycle at a, contradicting
the adjacency of c,d. If some factor vanishes, equality
of the products forces a zero in each product. Two cross
edges with a shared endpoint thus give a face among the
four vertices. A face plane contains no fourth vertex.
Indeed the dot of the face sum with each member is r+2p,
whereas other vertices give its negative or one of ±p, ±3p.
This contradicts the determinant in (1).

The triangles of the resulting ray graph are exactly the
faces, since three edges of the icosahedron adjacent in
pairs in this graph either form a face or share a vertex,
and a five-cycle has no triangle. The only binary relation
among the 20 incidence rows is their full sum. Along each
edge the coefficients of its two faces must agree, and the
face adjacency graph is connected.

## 2. Pentagon equations for an arbitrary placement

At an edge e = ab the two incident faces give two orthogonal
pairs in the plane normal to the ray of e. Let c_e be the
absolute dot product of the unit vectors on the two other
edges at a in those faces. Taking the two other edges at b
gives the same value by the perpendicular mates in that plane.
We have 0 < c_e < 1 by distinctness. Put

    s_e = √(1−c_e²),         X_e = −log s_e,       Y_e = −log c_e.

At either vertex of e consider its cyclic list of five
incident edges. Then

    Y_e = X_f + X_g,                                             (2)

where f,g are the two nonconsecutive neighbours of e in
that list, meaning the entries at distances +2 and −2.
Indeed the other way round the pentagon from the predecessor
of e to the successor of e is a three-edge walk through f,g.
Only the components along the common normal of the middle
two rays contribute to the endpoint dot product. Their
magnitudes are s_f and s_g, giving c_e = s_f s_g.

We show the following identity for **any real arrays X,Y**
satisfying the linear equations (2) at both ends. Bars
denote means over the 30 edges.

    Σ_e (X_e−X̄)(Y_e−Ȳ) = ½ Σ_e (X_e−X̄)².                         (3)

For the logarithms the left side is nonpositive, since Y is
a decreasing function of X. Indeed multiplying the left
side by 30 gives the sum of (X_e−X_f)(Y_e−Y_f) over unordered
pairs. It follows that X is constant. By (2) all c_e = s_e²,
so s_e = s and c_e = s² throughout.

## 3. Proof of the covariance identity

First the space of X satisfying the endpoint equalities
has dimension at most six. Use the pole notation from §1 and
abbreviate entries of X by the following lower-case letters.

| Edge | Entry | Edge | Entry |
|---|---|---|---|
| NUᵢ | aᵢ | SLᵢ | fᵢ |
| UᵢUᵢ₊₁ | bᵢ | LᵢLᵢ₊₁ | eᵢ |
| UᵢLᵢ | cᵢ | Uᵢ₊₁Lᵢ | dᵢ |

Here cᵢ is an entry of X, unrelated to the dot products c_e.
Set the five aᵢ to zero. At Uᵢ the other vertices are in
order N, Uᵢ₊₁, Lᵢ, Lᵢ₋₁, Uᵢ₋₁. At Lᵢ they are in order
S, Lᵢ₋₁, Uᵢ, Uᵢ₊₁, Lᵢ₊₁. Applying (2) at both ends of
the edges of types a,b,c,d,f gives

    0 = cᵢ + dᵢ₋₁,
    dᵢ₋₁ + bᵢ₋₁ = cᵢ₊₁ + bᵢ₊₁,
    bᵢ₋₁ = eᵢ + fᵢ,
    bᵢ₊₁ = fᵢ + eᵢ₋₁,
    fᵢ₊₂ + fᵢ₋₂ = cᵢ + dᵢ.

The first two give cᵢ = bᵢ₋₁−bᵢ, as a homogeneous alternating
sequence on an odd cycle is zero. The next two give
eᵢ = K−bᵢ−bᵢ₊₁ and fᵢ = bᵢ₋₁+bᵢ+bᵢ₊₁−K for some constant K.
The last now gives bᵢ+bᵢ₊₂+bᵢ₋₂ = K. Hence bᵢ₋₁+bᵢ₊₁
is constant, again forcing all five b's equal. Just one
parameter remains when all a's vanish.

For each of the six antipodal pairs P let Xᴾ be the indicator
of edges in the two neighbour pentagons of P. By the same
cyclic lists, (2) holds with Yᴾ the indicator of all edges
**not incident** to P. The five spokes at a vertex of P
have Xᴾ zero, whereas at every other vertex the two edges
of its pentagon have Xᴾ one and the other three have zero.

Each Xᴾ has ten ones, each Yᴾ twenty. For different pairs
P,Q exactly two edges have Xᴾ = Xᑫ = 1. To see it fix
a vertex in P. Exactly one vertex in Q is nonadjacent to
it, and these two have a unique common edge in their
neighbour pentagons, as seen from the two rings. The other
edge is its antipode. Also exactly four of the ten edges
marked by Xᴾ touch Q. Thus for the two 30 by 6 matrices
U,V with the Xᴾ,Yᴾ as columns, and J the all-ones matrix,

    Uᵀ U = 8I+2J,             Uᵀ V = 4I+6J.

The six Xᴾ are independent and hence span. Subtracting column
means changes the two matrices of products to 8I−4J/3 and
4I−2J/3 respectively. This gives (3) for every combination.

## 4. Exactly two labelled placements

Fix the rays of a first face to be the coordinate axes.
Each adjacent face has just two choices. Its shared ray
is fixed and the other two are a perpendicular pair with
the absolute coordinate values fixed by §2. Thus there
are at most eight choices on the first face and its three
neighbours. The four diagonal sign changes modulo global
negation act freely on these choices, as every nontrivial
one interchanges the two choices on some adjacent face.
This leaves at most two classes.

This patch determines the rest. At each vertex of the
central face four consecutive incident rays are now known.
The fifth is the common normal of its two known neighbours.
Completing triangles determines all the faces at that
vertex. Each adjacent face now has all three of its own
neighbours known, so repeat across the connected dual graph.

Both classes occur. Take the edges (a,b) and (c,d) with

    a = (0,−1,−p),          b = (−1,−p,0),
    c = (0,−1,p),           d = (0,1,p).

Their unit dot product in §1 is 1−s²−s³. Its square changes
under s ↦ −s. Thus the conjugate placements are distinct
as labelled arrangements. But w_ab at −s is w_{−a,−b} at s,
so as sets they agree. Moreover the field generated by the
squared overlaps is precisely the quartic field ℚ(s). Indeed
s⁴ = c_e² recovers s², and the displayed pair's squared
overlap then recovers s³.

## 5. Counting the colourings

The dual graph has an outer decagon u₀,…,u₉, ten spokes
uᵢvᵢ and two inner pentagons using vᵢvᵢ₊₂. To see the labels,
take for u₂ᵢ the face UᵢUᵢ₊₁Lᵢ, and for u₂ᵢ₊₁ the face
Uᵢ₊₁LᵢLᵢ₊₁. The v vertices are the corresponding faces
at N or S. The ray graph is the line graph of this
dodecahedral graph.

A zero-one colouring is a perfect matching of the dual.
For a fixed set of selected spokes, the remaining runs
of vertices on each cycle must have even length. Then
each run has a unique matching. Both pentagons require
an odd number of selected spokes. On the decagon the
selected spokes must alternate in parity, so the two
pentagons have the same count k.

* At k = 1 any choice of one even and one odd works.
  This gives 25 matchings.
* At k = 3 each pentagon omits a consecutive pair.
  For an omitted even pair i,i+2 the odd pair is i−1,i+1
  or i+1,i+3 since the four omissions must pair along
  the decagon. This gives ten matchings.
* At k = 5 there is one matching.

To extend a matching as the first class of a proper
three-colouring, alternate the two other colours round
each complementary cycle. Here are all possibilities
up to rotation and reversal of the decagon. The lengths
are obtained by following the two unused edges at each
vertex.

| Selected spoke indices | Count | Complementary cycle lengths |
|---|---:|---|
| 0,1 | 10 | 20 |
| 0,3 | 10 | 20 |
| 0,5 | 5 | 5,10,5 |
| 4 through 9 | 10 | 20 |
| All | 1 | 10,5,5 |

So exactly 30 matchings extend, with two extensions each.
There are ten proper three-colourings modulo permutation
of the three colours.
