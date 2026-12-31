# A tight-frame obstruction on six centres

**Theorem, by hand.** Take six vertices and a simple directed
graph with two arcs out of each vertex and two into each.
There are no loops or opposite arcs. Use one ray for each
vertex x, and two more rays n(x,y), p(x,y) for each arc x→y.
Require the following bases.

* For the two arcs x→y,z, use {x, n(x,y), n(x,z)}.
* For every arc x→y, use {y, n(x,y), p(x,y)}.
* Partition the twelve rays p(x,y) into any four more bases.

No such list of 22 bases on **30 distinct real rays** is
realisable in dimension three. Additional perpendicularities
are allowed. We do not assume any symmetry of the placement,
or even that the list is uncolourable.

The underlying undirected graph has degree four and hence
is the octahedron. The proof gives a hand obstruction to
the [30-ray near miss](../../notebook/10-near-misses.md)
of the symmetric search and covers every orientation and
partition of the stated kind. Another check of that individual
graph is in [057zzaj](../path-signs/057zzaj-signs-and-rank.md).

## 1. Subtracting sums of bases

Write P(u) for the orthogonal projector of a ray. More generally
allow arbitrary in-degrees and even out-degrees, pairing the
outgoing arcs at each vertex into bases of the first kind.
If there are m arcs, the first, second and third kinds have
m/2, m and m/3 bases respectively. Sum the projector identities
for the second kind and subtract those for the first and third.
Every projector of type n or p cancels, leaving

    Σ_x (in(x) − out(x)/2) P(x) = (m/6) I.                      (1)

Here this says the six centres are a unit norm tight frame
with frame operator 2I. Write D for their 6 by 6 Gram matrix
in any unit representatives. Then D² = 2D and D has rank three.
Consequently

    S = D − I,           S² = I,           det S = −1.

The diagonal of S is zero and S_xy = D_xy = x·y for x ≠ y.
For complementary triples of vertices one obtains

    D_ab D_bc D_ca = −D_de D_ef D_fd.                            (2)

Indeed compare coefficients of the product of the variables
at a,b,c in det(I + S X) = −det(S + X), for diagonal X with
six independent entries. Each 3 by 3 principal minor of S
is twice the corresponding product.

For an arc x→y the dot D_xy is nonzero, since otherwise the
remaining ray p(x,y) at y would equal x. We have

    n(x,y) ∥ x×y,         p(x,y) ∥ x − D_xy y.

For arcs x→y,z orthogonality of the two cross products gives

    D_yz = D_xy D_xz.                                            (3)

In particular that triple has a positive product in (2), and
|D_yz| is strictly smaller than either factor in (3).

Two perpendicular rays of type p must come from **disjoint
arcs**. For a common target, the second ray would be the
orthogonal mate of the first in the target plane, already
occupied by its n. For arcs x→y and y→z, if the two p rays
are perpendicular then p(x,y) is perpendicular to both y
and p(y,z), so equals n(y,z). For a common source x the dot
of the displayed representatives of p(x,y), p(x,z) is

    1 − D_xy² − D_xz² + D_xy D_xz D_yz
      = (1−D_xy²)(1−D_xz²) > 0.

Each basis of the last kind thus gives a perfect matching of
the octahedron.

## 2. Just two orientations to check

Call two vertices opposite if they are the missing pair at
one another. Choose an arc x→y minimising |D_xy|. By (3)
the other target of x must be opposite y. Denote the three
opposite pairs by A,B,C with x in A and both targets in B.
Both vertices of C send arcs to x. The other vertex of A
cannot send both arcs to C, as then two triples with positive
products would be complementary, contrary to (2).

If both vertices of A send their arcs to B then the remaining
arcs are forced from B to C and from C to A. This is the
cyclic case of §3. Otherwise the other vertex of A sends one
arc to each of B,C. Relabel the three opposite pairs as
{Aᵢ,Bᵢ}, i modulo three, with x = A₀. Choose A₁ and B₂ as
the two targets of B₀. Filling the remaining in-degrees and
out-degrees gives

    Aᵢ → Aᵢ₊₁, Bᵢ₊₁,            Bᵢ → Aᵢ₊₁, Bᵢ₋₁.             (4)

Indeed A₁ already has both incoming arcs and A₂ already has
both outgoing arcs. This leaves only the arc B₂→B₁ to orient.
We treat (4) in §4.

## 3. The cyclic orientation

Orient each pair so its internal dot t_A, t_B or t_C is
positive, possible by (3). For B = {y,y′}, the y,y′ entry
of S² gives

    0 = 2t_B + Σ_{z in C} D_yz D_y′z.

Each contribution from A was t_B by (3). The two terms in
the sum have product t_C², also by (3). They are negative,
so t_B ≥ t_C by arithmetic and geometric means. Cyclically
all three t values are the same t and each summand equals −t.

Hence in the 2 by 2 block from A to B the row products equal
t and the column products equal −t. This block has the form

    [  u   v ]
    [ −v  −u ],      uv = t.

This holds at each of the three interfaces. In the block
(A,B) of S² the contributions through A and B therefore
cancel, since multiplying the block by the row-swap matrix
on the left gives the negative of multiplying on the right.
The product of the two blocks through C must be zero. Both
are nonzero, so both have rank one. Applying this cyclically
shows that **every cross-pair dot has magnitude √t**, since
rank one forces u = v. The diagonal of S² gives

    t² + 4t = 1.                                                 (5)

Any external matching has one edge at each interface, so
includes arcs x→y from A to B and y′→z from B to C.
The dot of the two corresponding p representatives is

    D_xy′ − D_y′z D_xz − D_xy t + D_xy D_y′z D_yz
      = D_xy (1−2t) − D_y′z D_xz.

Here D_xy′ = D_xy and D_y′z D_yz = −t. Vanishing would
require 1−2t = √t since (5) gives t < 1/4. The only positive
solution is t = 1/4, impossible.

## 4. The split orientation

Use (4) with indices modulo three. Abbreviate the signed dots

    uᵢ = Aᵢ·Aᵢ₊₁,            vᵢ = Bᵢ·Bᵢ₋₁,
    bᵢ = Aᵢ·Bᵢ₋₁,            cᵢ = Aᵢ·Bᵢ₊₁,           dᵢ = Aᵢ·Bᵢ.

All are nonzero by the arc property and (3), which reads

    dᵢ₊₁ = uᵢ cᵢ,            cᵢ = bᵢ vᵢ₋₁.                       (6)

Apply (2) to the source triple at Bᵢ₋₁ and then at Aᵢ.

    cᵢ²   = −uᵢ₊₁ cᵢ₋₁ bᵢ₊₁,
    dᵢ₊₁² = −cᵢ₋₁ dᵢ₋₁ vᵢ = cᵢ² vᵢ².

The last equality uses dᵢ₋₁ = uᵢ₊₁ bᵢ₊₁ vᵢ. Thus
|uᵢ| = |vᵢ| = aᵢ. By (2) the products of the u's and v's
have opposite signs. Choose signs within the two triples of
representatives so uᵢ = τaᵢ and vᵢ = −τaᵢ, for a common
τ in {−1,1}. We then have

    aᵢ₋₁² bᵢ² = cᵢ² = aᵢ₊₁² bᵢ₋₁ bᵢ₊₁.                         (7)

So all b's have the same sign. Reverse the entire B triple
if necessary and put bᵢ = −qᵢ with qᵢ positive. The Aᵢ,Bᵢ
entry of S² gives

    0 = uᵢ bᵢ₊₁ + uᵢ₋₁ cᵢ₋₁ + cᵢ vᵢ₊₁ + bᵢ vᵢ,
    aᵢ (qᵢ−qᵢ₊₁) = τ aᵢ₋₁ aᵢ₊₁ (qᵢ−qᵢ₋₁).

If the q's were all distinct, take their median for τ = 1
or their maximum for τ = −1. The signs disagree. Two equal
force all equal, so write qᵢ = q. Equation (7) now gives
aᵢ = a for all i. In particular cᵢ = τaq and dᵢ = a²q.
The Aᵢ,Aᵢ₊₁ and diagonal entries of S² give respectively

    0 = a²(1−q²) − τa(1−a²)q²,
    1 = 2a² + (1+a²+a⁴)q².                                     (8)

Hence τ = 1 and q² = a/(1+a−a²).

Every perfect matching uses one edge between each two opposite
pairs. Code it by three bits recording whether Aᵢ or Bᵢ is
matched to the next pair. Two words at Hamming distance one
share an edge, so the four matchings have pairwise distance
at least two. At least one word must be constant. Indeed
the six nonconstant words form a six-cycle under Hamming
distance one, allowing only three independent choices.

A constant word uses either all Aᵢ→Bᵢ₊₁ or all Bᵢ→Aᵢ₊₁.
For arcs x→y, u→v the dot of the p representatives is

    D_xu − D_xy D_yu − D_uv D_xv + D_xy D_uv D_yv.

For consecutive arcs of the first kind this becomes
a[1+(1−2a²)q²], strictly positive. For the second kind
it becomes a[−1+(2+a)q²]. Vanishing in this case gives
q² = 1/(2+a). Combining with (8) gives a = 1/2 and
q² = 2/5, for which the right side of the second equation
of (8) is 41/40. Both possibilities fail.

## 5. Identifying the near miss

Use zero-based vertices in line 58 of
[open_all.g6](../../data/symmetric/open_all.g6), graph 57 in
the [search notes](../../writeup/constructive.md). The cyclic
pairs are {24,26}, {25,29}, {27,28}. Each entry below gives
the target y, the connector n(x,y) and the remaining ray
p(x,y), in that order.

| Source x | First arc | Second arc |
|---:|:---:|:---:|
| 24 | 25, 15, 7 | 29, 14, 6 |
| 26 | 25, 20, 1 | 29, 22, 4 |
| 25 | 27, 19, 10 | 28, 23, 5 |
| 29 | 27, 17, 2 | 28, 18, 9 |
| 27 | 24, 13, 3 | 26, 21, 8 |
| 28 | 24, 12, 0 | 26, 16, 11 |

The four remaining bases are 012, 345, 789 and {6,10,11}.
Thus already §§1–3 exclude this graph.
