# Twelve bases on 29 or 30 rays force a pentagon

**Theorem, computer-assisted.** Let n = 29 or 30 distinct real rays
in dimension three form a ray-critical KS system with exactly
twelve bases. Count all orthogonalities and bases. The graph
contains a pentagon. By [052d](052d-two-holes-from-a-pentagon.md)
it therefore contains **two vertex-disjoint odd holes, one of
them a pentagon**.

The basic test below applies to any graph of rays with no pentagon.
At distance two from any vertex there is just a matching and isolated
vertices. Selecting these vertices very often gives a colouring.
Requiring the test to fail at every vertex gives a degree inequality
that can be combined with the two spherical averages of
[046f](../winner-backup/046f-both-mates-and-high-rays.md).
The [checker](twelve_without_five.py) uses the types of shared rays,
with no enumeration of ray graphs. Only three tree shapes remain at
the end. The proof does not use a
lower bound on the number of extra ends at shared rays.

## 1. Selecting the vertices at distance two

Write T for the number of bases. At any vertex x let rₓ count bases
through x, dₓ its degree, eₓ = dₓ−2rₓ its extra degree and

    kₓ = Σ_{p∼x} rₚ − 2rₓ.

Vertices in a common base are mates. An extra edge is perpendicular
and in no base. The graph has no four-cycle, so each base avoiding x
has at most one neighbour of x. Thus kₓ counts bases avoiding x but
containing a neighbour. Call them touched at x. Call vertices at
distance two from x the second sphere.

Assume that there is **no pentagon**. Every vertex of the second
sphere has a unique common neighbour with x. Two adjacent vertices
in the second sphere have the same common neighbour, since two
different ones would give a pentagon. Thus they form a base with
this common neighbour. It follows that the second sphere induces
a matching and isolated vertices. The matching edges correspond
exactly to the kₓ touched bases. Every base avoiding x and its
neighbours meets the second sphere at most once.

Let Uₓ count bases entirely at distance at least three from x,
including infinite distances. Call a vertex shared if r ≥ 2 and
private if r = 1. Let Jₓ be one if some edge in the second sphere
has both endpoints shared, and zero otherwise. Then

    Uₓ + Jₓ ≥ 1                                                    (1)

is necessary for uncolourability. Otherwise select x, all the
isolated vertices in its second sphere and one vertex on each
matching edge, preferring shared vertices. These choices are
independent. They hit all touched bases. Every remaining base
away from x contains a vertex in the second sphere. If it is on
a matching edge it must be shared, so the choices hit this base too.

## 2. A degree identity

The sum of multiplicities in the second sphere is 2kₓ plus
T−rₓ−kₓ−Uₓ, counting the two vertices of each touched base and one
of each other base meeting this sphere. Counting the same sum by
length-two paths from x gives

    Σ_{p∼x} (kₚ+2rₚ) − dₓ rₓ − Σ_{p mate of x} rₚ.

Here the corrections remove returns to x and paths around a
triangle. Rearrangement gives

    Uₓ = T−3rₓ + dₓrₓ − Σ_{p∼x} kₚ − Σ_{p extra to x} rₚ.          (2)

To sum (2), put R₂ = Σ rₓ², let E be the number of extra edges,
and count unordered pairs in

    Eᵣ = Σ_{xy extra} rₓrᵧ,        Wᵣ = Σ_{xy mates} (rₓ−1)(rᵧ−1).

Multiplying by rₓ and summing gives the exact identity

    Σ rₓ Uₓ = 3T² + 12T − 7R₂ + Σ dₓrₓ² − Σ kₓ² − 6Eᵣ − 4Wᵣ.     (3)

Indeed Σ rₓ Σ_{p∼x} kₚ = Σ kₓ(kₓ+2rₓ) and
Σ rₓkₓ = 2Eᵣ + 2Wᵣ + 2R₂ − 6T. These identities use only
dₓ = 2rₓ+eₓ and the definition of kₓ.

## 3. Counting the shared pairs that spoil the selection

Assume every ray lies in a base, as in a critical system. Let
q be the number of shared rays in a base. Let ℓ,a,b,c count
bases with q = 0,1,2,3 respectively. At each shared vertex let
bₓ,cₓ count incident bases of the last two kinds. Write

    zₓ = bₓ+2cₓ,        kₓ⁰ = zₓ + eₓ ≤ kₓ.

Sum rₓ Jₓ by charging each occurrence to a neighbour p of x in
a touched base with both remaining vertices shared. For each p
take the union of possible x before summing their multiplicities.

* A private p in a base with q = 2 allows just its extra neighbours,
  of total multiplicity at most kₚ−2.
* A shared p with cₚ = 1 allows all neighbours except its two
  mates in that base, of total multiplicity at most kₚ+2rₚ−4.
* A shared p with cₚ ≥ 2 allows all neighbours, of total
  multiplicity kₚ+2rₚ.

No other p contributes. The following bound now uses only the
shared types and their extra degrees.

    K = 2E + Σ_shared (r−1)(2r+e),
    E₀ = E + Σ_shared (r−1)e,         W₀ = b+3c + Σ_shared (r−2)z,
    L = Σ_shared (k⁰−2)₊(k⁰−3)₊,
    P = Σ_{shared, cₓ>0} (kₓ⁰ + 2rₓ − 4[cₓ=1]).

Then

    3T ≤ Σ rₓ(Uₓ+Jₓ) ≤ 3T² + 12T − 7R₂ + Σ dₓrₓ² − 5K + 6n
                         − 6E₀ − 4W₀ − L + b + P.                  (4)

To check the upper bound use (3), K = Σ kₓ, Wᵣ ≥ W₀ and
Eᵣ = E₀ + Σ_{xy extra} (rₓ−1)(rᵧ−1). Expand

    k² = 5k−6 + (k−2)(k−3).

The last product is nonnegative at integer k and covers the term
in L at each shared vertex. At a private p with q = 2 it absorbs
all but one of the contribution kₚ−2. At a shared p with
cₚ > 0 and kₚ⁰ ≥ 3 the same product
absorbs kₚ−kₚ⁰ **in addition** to its term in L, since the
product increases by at least two at each integer step from three
onwards. If cₚ > 0 and kₚ⁰ = 2, then cₚ = 1, bₚ = eₚ = 0.
Every neighbour outside the one all-shared base is private.
Thus in this case the exact contribution is 2rₚ−2, already
the term in P, even when some mates in the all-shared base have
multiplicity three or more. This proves (4).

The difference between the right side of (4) and 3T is called
the slack. In particular it pays for each of the following,
simultaneously.

* At each x it pays at least rₓ(Uₓ+Jₓ−1).
* At a private ray in a q = 1 base it also pays the entire
  product (k−2)(k−3), since this ray made no contribution in
  the upper bound for Σ rₓJₓ.

## 4. Checking the possible types for T = 12

Run the standard Python [checker](twelve_without_five.py) with
assertions enabled. It imports the functions for the two averages
from [046f](../winner-backup/046f-both-mates-and-high-rays.md)
and [046g](../winner-backup/046g-extra-pairs-with-high-rays.md).

    python3 -B twelve_without_five.py
    29 24 (4, 5, 0, 3) 4 2 rows 2 slack 2
    29 25 (4, 5, 0, 3) 2 2 rows 2 slack 2
    30 26 (5, 4, 1, 2) 4 0 rows 3 slack 3
    30 26 (5, 4, 1, 2) 4 1 rows 6 slack 3
    30 27 (5, 4, 1, 2) 1 1 rows 1 slack 10
    30 27 (5, 4, 1, 2) 2 0 rows 3 slack 3
    30 27 (5, 4, 1, 2) 2 1 rows 3 slack 3

All remaining rows have **every r at most two and every private
e at least two**. The first columns are n, E, (ℓ,a,b,c), the
sum M of shared extra degrees and the number of shared rays
joining two q = 3 bases. The last columns count surviving rows
and give the maximum slack from (4) in those rows.

Here are the details of coverage.

1. By [027c](../zero-arcs/027c-nine-required.md), r ≤ 3. As in
   046g partition 3T−n into parts r−1 at shared rays. For each
   multiplicity take every multiset of pairs bₓ,cₓ describing
   its occurrences. There are h shared rays and p = n−h private
   rays. Thus zₓ < h. Require nonnegative integral counts of
   bases of each kind with enough bases for each individual ray.
   Apply the two path counts of 046g, namely

       Σ binom(r,2) + W₀ ≤ binom(a+b+c,2),
       Σ_shared z² ≤ h(h−1) + 6c.

2. When all r ≤ 2 use the graph on bases having one edge per
   shared ray. It is simple of girth at least six. A triangle
   would give the same geometric base three times, a square
   would give a four-cycle of rays, and a five-cycle would give
   a pentagon of rays. When b+c < 6 the graph on t = a+b+c
   nonisolated vertices is a forest. Thus h < t. Its t−h
   components include one per edge joining two leaves, with at
   least one further component if b+c > 0. At most (c−1)₊ edges
   can join two degree-three vertices.
3. At each shared vertex range over e with k⁰ ≤ T−r−4−[r≤2],
   by the triangle rules as in 052d. Require e ≥ 1 at each
   private vertex and also at shared vertices with z ≤ 1, by
   criticality as in 046f. In particular 2E ≥ M+p. By
   [052b, inequality (1)](052b-pentagons-at-a-base.md) the lack
   of a pentagon requires 14E ≤ 36n−684. Test all E in this
   range. Equation (4) is determined since the private sum of
   degrees is 2p+2E−M.
4. For the two inequalities of 046f, use the actual shared
   charges for each type and e. The odd-cycle allowance there
   is at most one if h = 7 and b+c ≥ 7, and zero otherwise.
   Indeed a cycle of odd length would have to use at least
   seven distinct shared rays by the girth argument, also for
   the incidence graph at multiplicity three. There are at most
   seven shared rays, with equality only if they all have
   multiplicity two. In that case the seven edges themselves
   must form a single cycle.
5. If j counts private vertices with e = 1 then
   Σ_private (e−2)₊ = 2E−M−2p+j. Use the minimum possible savings
   for j computed by the function `private` of 046g, separately for
   the two inequalities. It tries all choices of bases carrying
   these private vertices, even allowing arbitrary pairings of
   the shared occurrences at q = 2. Both savings are nondecreasing
   with j, since removing a mark never increases that base's saving.
   Test the lowest possible j and, for the remaining rows, verify
   that j = 0 and even the relaxed bounds fail at j = 1.

## 5. The remaining trees

In all the printed rows the nonisolated base graph is a tree.
It has fewer than six vertices of degree at least two, and has
one less edge than vertex. A vertex of degree three represents a
base of three shared rays. A leaf represents a base with a single
shared ray. For brevity we refer to the **edges** of the tree as
rays. At a shared ray x, (2) becomes

    14−Uₓ = Σ_{p mate of x} kₚ + Σ_{p extra to x} (kₚ+rₚ−2)
           ≥ Σ_{p mate of x} kₚ + 2eₓ.                           (5)

Indeed a private extra neighbour has e ≥ 2 and a shared extra
neighbour x, hence k ≥ 3. A shared extra neighbour has k ≥ 2.
In each base with q shared rays a private member has k ≥ 2+q.

### 29 rays

The three degree-three vertices form a path. Call the two
connecting rays X,Y. Each has k at least four and each ray
to a leaf has k at least two. The middle vertex has one leaf ray.
Its mates include X,Y and two private rays of k ≥ 3. Equality
is necessary in (5), forcing k_X = k_Y = 4, no extra neighbour
of the middle leaf ray and k = 2 there. In particular X,Y have
no extra neighbours.

The two leaf rays at either end of the path have k values with
sum at most five. In fact for one such ray with extra degree e
the mate sum is at least 4+2+6, so e ≤ 1. If positive, the other
ray has k = 2. Here k = 2+e, because no two shared rays can make
an extra pair. Along the tree any two shared rays are at mate
distance at most three. Distance two would complete an existing
base and distance three would give a square.

Now the mate sum for X is at most 5+4+2 = 11. Thus U_X ≥ 3 by
(5), costing at least 2·(3−1) = 4 slack, above the printed two.

### 30 rays

There are two degree-three vertices and one degree-two vertex.
If the two degree-three vertices are adjacent, the degree-two
vertex connects one of them to a leaf. The ray from this vertex
to the leaf has z = 1, so e ≥ 1 by criticality. Its mate sum is
at least 3+4+3+3 = 13, using a shared ray with three shared mates
and a private ray in the q = 2 base. This contradicts (5).

Otherwise the degree-two vertex lies between the degree-three
vertices. As on 29 rays all shared pairs are at mate distance at
most three, so k = z+e on shared rays. Each side has a connector
to the degree-two vertex and two rays to leaves. The connector
has k ≥ 3. Its mate sum is at least 2+2+3+4 = 11, so e ≤ 1.

At a leaf ray x, if eₓ is positive then the extra neighbours
are private and cannot include the private ray in the q = 2
base. Indeed that ray and x already have the connector as
common perpendicular, and would complete its existing base. No mate of x
lies in an all-shared base other than the one containing x
itself. Therefore Jₓ = 0 and Uₓ ≥ 1. Its mate sum is at least
3+2+6 = 11, so (5) gives eₓ ≤ 1. If positive the connector has
k = 3 and the other leaf ray has k = 2. Hence on each side at
most one of the three shared rays has an extra neighbour.

At least two of the four leaf rays have e = 0. For each such
ray, its two shared mates have total k at most six. If the two
private mates each have k = 3, (5) gives Uₓ ≥ 2, costing at least
two slack. If a private mate has k ≥ 4, the discarded product
(k−2)(k−3) at that mate already costs two slack. The private
mates at different leaves are distinct. Thus the slack is at
least four, contrary to the printed maximum of three when the
degree-three vertices are nonadjacent. This proves the theorem.
