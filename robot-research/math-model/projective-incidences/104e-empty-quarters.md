# Empty quarters from an edge of the polar arrangement

**Hand tests.** Take n distinct real rays in dimension three,
with perpendicularity graph G and all geometric bases. Assume
minimum degree three. Use unit representatives, writing N(x)
and dₓ for the neighbours and degree of x in G, and rₓ for
its number of bases. A perpendicular pair in no basis is extra.

Draw the polar lines Lₐ = a⊥ as in [104d](104d-seventy-five-on-thirty.md).
Let H have just the n given rays as vertices. Join x and y in H
when they are **nonperpendicular** endpoints of one arrangement
edge. Thus the shorter arc between them on a common line L_z
contains no arrangement vertex. In fact Lₓ itself cuts the
longer arc. The common normal z is unique.

A proper path here means a path x,u,v,y of three edges of G
between H neighbours x,y, with no chords. It closes a pentagon
with z. The following tests relate such paths to the angular
costs of [062e](../frame-cover/062e-prescribing-a-hole.md).

* If the middle edge u,v is in a basis u,v,t, **t has an
  empty quarter**. It is in only this one basis and all its
  extra neighbours are in the same one of the two open arcs
  between u and v on L_t. Hence at t one gap is 90°.
* If x,u,c is a basis, there are three possibilities. There is
  an empty quarter at c, all H neighbours of v lie on one weak
  side of a diameter in its tangent directions, or there is
  a **strictly shorter H edge** v,c. See §2 for the precise
  side test. The statement also works from the other end.
* If all five pencils at z,x,u,v,y have nearly equally split
  halves as specified in §3, and d_z is five or six, then u,v
  is extra and **at least one of u,v is a degree-five private
  ray** with both path edges there extra. Three degrees of
  error in each gap are allowed.

Sections 4–5 give counts without assuming the gaps are small.

## 1. The sign of an edge

For x,y adjacent in H orient them acutely. Then for every ray a,

    (x·a)(y·a) ≥ 0.                                               (1)

Indeed a strict change of sign would give a crossing of Lₐ
in the interior of the edge. Conversely (1), together with
a common normal in the family, suffices for H adjacency.

Consider a proper path x,u,v,y with the middle basis u,v,t.
The projections of x,y into t⊥ point along v,u respectively,
and both are nonzero. Thus on all a perpendicular to t,

    (x·v)(y·u)(a·v)(a·u) ≥ 0.

The first two factors are nonzero. Except at u,v this confines
the neighbours of t to a single open quarter of the full
circle, an arc of 90° on the projective circle. Two rays in
this open arc cannot be perpendicular. This proves the first
test. In particular at t the erasure cost in 062e is at most
U(90°)+(d_t−1)U(90°/(d_t−1)).

There is also a test at a shared ray t other than x,y. In any
basis through t expand x·y in its three coordinates. Each
summand is nonnegative by (1). Equality x·y = (x·t)(y·t)
would make the two nonzero projections in t⊥ perpendicular
and place them on the two axes of every such basis. Therefore

    (x·t)(y·t) < x·y      at each shared t distinct from x,y.

## 2. Passing to a shorter edge

Suppose x,u,c is a basis, with v as in the path. Keep x·y
positive and orient v with x·v positive. Orient every H
neighbour w of v with v·w positive. If all of them have
y·w ≥ 0, this is the one-sided alternative. Indeed y⊥v, so
the same inequalities hold after projection onto v⊥.

Otherwise choose w with y·w < 0. Applying (1) at v,w and
at x,y gives x·w ≥ 0 and x·w ≤ 0. Thus v,u,x,w is a path.
If u and w are not perpendicular then the path is proper,
and §1 gives an empty quarter at c.

In the remaining case w = c as rays. Resolving the two ends
of the original path in the basis on u,v gives

    (x·y)² = (1−(x·v)²)(1−(u·y)²)
           = (c·v)² (1−(u·y)²) < (c·v)².

So v,c is an H edge and its angle is strictly smaller.
This last possibility is important when using the test at
edges other than a shortest one.

For example, if no empty quarter occurs and every vertex has
H neighbours on both strict sides of every tangent diameter,
then **every proper path on a shortest H edge uses only extra
edges**. More generally the same holds for any H edge of
angle no greater than the least angle on an H edge with a
basis incidence at its support. Here a basis incidence means
that an endpoint and the common normal lie in a basis together.
The shorter edge above has just such an incidence at c,u.

## 3. A three-degree window

At each of the five vertices of the pentagon assume a basis
splits the circle of neighbours into two arcs of length 90°.
In each arc require either two gaps each within 3° of 45°,
or three gaps each within 3° of 30°. This is a neighbourhood
of the equality case of the separate concavity bounds on the
two arcs. Call a pencil satisfying this condition regular
in this section only.

At a regular pencil every separation of two different neighbours
is at least 27°. An acute separation above 66° must be

1. at least 84°, or
2. between 69° and 81°, at a degree-five pencil and between
   two extra neighbours.

Indeed the shorter separation to a basis axis is a gap or
90° minus a gap, hence at most 63° unless it is 90°.
Compare the interior points in opposite arcs by measuring
from the same end. Two two-gap halves or two three-gap halves
give either a separation at most 66° or one at least 84°.
With halves of different sizes one interior point is within
3° of 45°, the others are within 3° of 30° and 60°. Their
separations lie between 69° and 81°. These positions also
show there is no second perpendicular pair at a regular
degree-five pencil.

At z suppose d_z = 5 or 6. Write α for the angle on x,y.
At degree six α ≤ 33° since it is a single gap. At degree
five the two gaps near 45° each have an interior crossing by
a line polar to a neighbour in the other half. Its intersection
with L_z is obtained by a shift of 90°, so the two crossings
are within 3° of 30° and 60° in the two-gap half. Thus again
α ≤ 33°.

Write β for the angle on x,v at u and γ for the angle on u,y
at v. On a pentagon of perpendicularities the angle θ on the
two neighbours of any vertex satisfies

    cos θ = sin θ₁ sin θ₂,

where θ₁,θ₂ are the corresponding angles at the two vertices
at distance two. This follows from the same three-edge identity
as in §2. Here cos α = sin β sin γ. In particular

    sin²(66°) < cos(33°) ≤ sin β sin γ,

so one of β,γ exceeds 66°. Also every cosine in the pentagon
is at least sin²(27°) > cos(84°). These strict numerical
comparisons follow, for instance, by the alternating Taylor
bounds through degrees six and eight for cosine with
3.14159 < π < 3.14160, using 2sin²(66°) = 1+cos(48°) and
2sin²(27°) = 1−cos(54°).

Thus case 2 applies at a middle vertex. In particular **every
proper path across an H edge with a regular degree-five
or degree-six support** either uses this pair of extra neighbours
or visits an irregular pencil. This use of the test does not
require any surrounding hypothesis.

## 4. Counting paths on one edge

Fix xy in H with common normal z. Put bₓ = 1 if x,z are in
a basis together, zero otherwise, and likewise bᵧ. The number
pₓᵧ of proper paths across xy satisfies

    pₓᵧ ≤ min(dₓ−1−bₓ, dᵧ−1−bᵧ, dₓ+dᵧ−rₓ−rᵧ−3).               (2)

The paths using only extra edges number at most

    min(dₓ−2rₓ−1+bₓ, dᵧ−2rᵧ−1+bᵧ).

Indeed take the list at x of its neighbours except z and any
mate of z in a basis at x. Make the analogous list at y.
Each path gives one matching edge u,v across the lists, and
any such edge gives a proper path. A repeated endpoint would
give two common normals to one pair. This proves the first
two bounds in (2) and the extra-edge count.

Add all mate pairs within each list. This union of matchings
is a forest. To see it, take the projections of x,y into
each other's perpendicular planes and normalise, choosing the
two resulting unit rays a,b with a·b = x·y = q in (0,1).
Each list entry is represented uniquely by a+t z or b+s z
for finite nonzero slopes t,s, since z and its mates are
absent. A cross pair has ts = −q while a mate pair has slope
product −1. A cycle would alternate the two kinds of edges.
Repeating a cross step then a mate step multiplies the slope
by 1/q, excluding a return. Counting forest edges, including
rₓ−bₓ+rᵧ−bᵧ mate pairs, gives the last bound in (2).

## 5. Counting missing matches

For a ray y let h_y be its degree in H. Write F(y) for the
other rays u that are neither perpendicular to y nor have any
common normal with y in the family. Put f_y = |F(y)|. Then

    f_y = n−1−d_y − Σ_{w∈N(y)}(d_w−1) + 2r_y.

This counts two-step endpoints from y, all distinct except for
the starting point, and corrects for those already in N(y).
Let W be the sum of pₓᵧ over unordered H edges. Define

    L = Σ_{xy∈H} (dₓ+dᵧ−2−bₓ−bᵧ).

Then the exact missing-match count and a bound are

    L − 2W = Σ_y Σ_{u∈F(y)} |H(y) ∩ N(u)|,
    L − 2W ≤ Σ_y ( f_y + min(f_y, h_y, binom(h_y,2)) ),           (3)

where H(y) denotes the set of H neighbours.

Indeed for each ordered edge xy of H the list at x has
dₓ−1−bₓ entries. Such an entry u cannot be perpendicular to y,
and it fails to be matched precisely when u belongs to F(y).

For any u not perpendicular to y, at most two H neighbours of y can lie
on L_u. Orient these neighbours positive against y. If three
were present, one, say w, would be a strictly positive linear
combination of the other two. For a polar line through w,
the other two products against its normal sum to zero with
positive coefficients. By (1) both have to be zero unless
the line also goes through y. Thus w lies on at most two
polar lines, contrary to minimum degree three.

Thus the regular proper paths isolated in §3 number at most
eight per regular degree-five middle vertex. There are two
possible pairs of extra neighbours at separation 69° to 81°,
two orders on each pair, and at most two ways to finish
the path by this observation.

Moreover for u in F(y) any double contributes a consecutive pair
around y. The H edges to the two neighbours form the sides of
a triangle with base on L_u. Use the positive spans for its
arcs. The base has angle at most 90° if the neighbours are
acutely or orthogonally oriented, and in any case below 180°.
The triangle lies in an open hemisphere since all three
representatives are positive against y. No polar line can
meet its interior except one through y, since it could not
cross either H side. In particular no arrangement vertex can
lie inside. A third H edge entering the open sector would end
in the interior, cross L_u, or end on L_u. The first is
impossible, the second would violate H adjacency, and the
last would give three neighbours on L_u. Thus each double
uses a sector, and also a distinct unordered pair by uniqueness
of the common normal. This proves (3).

Finally in the notation of 104d §§1 and 4,

    2|E(H)| ≤ t − 3D + 15h − 15 − A.                             (4)

Let M count monochrome triangles, M₀,M₃ the two parts. Count
edges of the arrangement with two heavy ends using their
incident faces. A triangle with two H corners contributes one,
an all-H triangle three, and other triangles none.
Nontriangles contribute at most S. Hence

    2|E(H)| ≤ Y + 3M₃ + S
            = 2F − 4t + P + f + M,

where F is the face count. For the equality, count the ordinary
triangle corners as 4t−P−3f+S, or as 2(F−f)−Y+M₀−2M₃.
Keeping the monochrome terms of 104d (2) gives
2Δ−P ≥ 2M+3A+R, whence f+M ≤ Δ−A. Substitute to obtain (4).
This bounds the size of the edge set on which to apply
(2)–(3). Extra heavy vertices and degrees outside five and
six are allowed throughout.
