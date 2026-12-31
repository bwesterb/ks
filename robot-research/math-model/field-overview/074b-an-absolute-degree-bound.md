# An absolute degree bound over the rationals

Let X be a ray-critical KS system of n ≤ 31 real rays in
dimension three. Keep its exact labelled perpendicularity graph.

**Theorem, by hand.** In the orthonormal frame of a suitable
basis, X admits arbitrarily close placements over number fields
of degree at most

    3^(n+6) ≤ 3^37.

One field works for all the projective coordinates together.
Consequently the squared-cosine field of each such placement
has at most this degree as well. If the original shape is
isolated up to rotation, the bounds hold for the original
placement itself.

This is an absolute upper bound, much too large to decide
rationality in practice. The more useful steps for small
examples may be the reduction to **at most n+6 variables with
only quadratic equations**, and the per-frame bound (1) below.
No list of candidate graphs or assumption on their multiplicity
is needed. We use the angular constant of
[011](../twelve-bases/011-bowtie-bound.md).

## 1. Eliminate coordinates using a frame

Choose a basis B as coordinate axes. The h non-axis rays on
the three coordinate planes will be called plane rays. There
are m = n−3−h interiors, with all coordinates nonzero. Let r
count the perpendicular pairs among the plane rays. Each is
in a single coordinate plane, and its two rays have the
corresponding axis as common neighbour. No plane ray occurs
in two such pairs.

Every ray is in a basis and has degree at least three, by
restoration after deletion. Every plane ray has an interior
neighbour, since the only other possible neighbours are its
axis and its in-plane mate. An unpaired plane ray has at least
two interior neighbours. Every interior has an interior
neighbour, since a basis containing two plane rays could not
include an interior.

In each plane take all unpaired rays and **one** member of each
pair, choosing the one with more interior neighbours, ties
arbitrary. For i = 1,2,3 let Fᵢ count the incidences of these
chosen rays in plane i with interiors, where plane i means
coordinate i is zero. Choose i, and write j,k for the other
two indices. Put f = Fⱼ + Fₖ.

The following chart uses N real variables with

    N ≤ n−3−r + floor((m−f)/√2).                                  (1)

Here are the details.

* Each unpaired plane ray takes one slope, each pair together
  also one slope. In planes j and k give a chosen ray the
  coordinates (t,1) in its support, listing position i first.
  Its mate, if present, gets (1,−t). Thus there are h−r variables.
* Among the interiors with **no** contact counted by f, take
  an independent set S of size at least (1−1/√2)(m−f). Indeed
  there are at least m−f eligible rays. A uniformly rotated
  open 45° cap on projective directions contains each with
  probability 1−1/√2, and its rays are pairwise nonorthogonal.
* For every interior outside S set coordinate i equal to one.
  Each of the f incidences now sets another coordinate equal
  to −t. These eliminate f **different** variables. An interior
  cannot have two perpendicular neighbours in a single coordinate
  plane since its projection there is nonzero.
* For x in S normalize at position j instead. Every neighbour of
  x has coordinate i equal to zero or one. Indeed its interior
  neighbours are outside S, and in planes j,k it can only touch
  mates of the chosen rays. Use one interior neighbour to solve
  for xᵢ as a polynomial of degree at most two. This introduces
  no higher degrees anywhere. That variable occurs only with
  coefficient zero or one in all the remaining equations, and
  no two members of S are neighbours.

This gives N = h−r+2m−f−|S|, proving (1). Keep all perpendicularity
equations after substitution. Each has rational coefficients
and degree at most two. The reconstructed rays are polynomial
in the parameters, and the original placement is represented
in these charts. Distinctness and the nonzero inner products
persist in a small neighbourhood of its parameter point.
## 2. A basis giving N ≤ n+6

A plane with b rays and a pairs contributes at least
2b−3a to Fᵢ. Each pair contributes at least one, or at least
two if either member has degree at least four. An unpaired
ray contributes at least two. Hence some i gives
f ≥ 2(2h−3r)/3. For h ≥ 7 use r ≤ h/2 to obtain

    h + f + √2 r ≥ (7/3)h − (2−√2)r
                  ≥ (4/3 + 1/√2)h > 28 − 10√2.

Then m−f ≤ 28−h−f < (10+r)√2 and (1) suffices.
We may suppose every basis has h ≤ 6.

Write d(x) for the degree of x in the perpendicularity graph.
In the frame of B,

    h = Σ_{x in B} (d(x)−2).

No ray can be in three or more bases. It would have degree
at least six, and every mate in every one of its bases would
then have degree three by the bound on h. Thus it has degree
exactly six, and all its neighbours belong to just one basis
each. Delete that ray, colour the rest, then give it one and
its six neighbours zero. This would colour X.

Form the graph of bases, one edge per shared ray. Write
ℓ,a,b,c for the counts of bases of degrees 0,1,2,3 in this
graph. The degree of B here is exactly r. For each of its
shared rays, the other basis contributes the two members of
one plane pair. This pair contributes at least two to Fᵢ if
the other basis has degree at least two, since it has another
shared ray.

Suppose no chart attains N ≤ n+6. When h = 6, the following
values of f would suffice by (1).

| r | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Sufficient f | 8 | 7 | 6 | 4 |

For r = 0 the sum of the three Fᵢ is at least twelve, giving
eight from the best two. For r = 1 the basic lower bounds
sum to nine. One bound is odd and the other two even, so the
best two sum to at least seven. Thus h ≤ 5 at degrees zero
and one.

For r = 2 there are two pairs in different planes and two
unpaired rays. One unpaired ray must be in the third plane
by the minimum degree at its axis. If both neighbouring bases
have degree at least two, each pair contributes at least two.
The three bounds are then 4,2,2 in some order. Hence **each
degree-two basis with h = 6 must have a leaf neighbour**.

For r = 3 there is one pair in each plane. Two neighbours of
degree at least two would already give f ≥ 4. Thus **each
degree-three basis has at least two leaf neighbours**. Indeed
it always has h = 6.

Write u = Σ_B (6−h(B)). Different bases needing leaf neighbours
use different leaves. Thus a ≥ 2c and at most a−2c of the b
degree-two bases can have h = 6. We get

    u ≥ ℓ + a + b − (a−2c) = ℓ + b + 2c.                          (2)

## 3. Averaging over directions contradicts (2)

Use the winner rule of [013](../flat/013-flat-pair-budget.md).
For a uniform direction select all shared rays winning at least
one basis by absolute projection, then the private winners of
still unhit bases. Ignore the null set of ties. All bases are
hit, so there is a perpendicular conflict. Either it is an
extra edge, belonging to no basis, or both endpoints are shared
mates in a basis. Charge its weaker endpoint.

Write mₓ for the extra degree, zₓ for the number of shared
mates of a shared ray, and A = 0.0155524. The cost of winning
one specified basis and losing to one specified perpendicular
neighbour is at most A by 011. Thus a private ray costs at
most A mₓ. A shared ray costs at most A(2mₓ+zₓ), since when
beaten by a mate it can only win its other basis.

For each shared ray its two occurrences contribute 4+2mₓ
to Σ h(B), and Σ zₓ = 2b+6c. With T = ℓ+a+b+c and the
number of shared rays (a+2b+3c)/2, we obtain

    1/A ≤ Σ h(B) − 2(a+b)
        = 6T − u − 2(a+b)
        ≤ 5ℓ + 4a + 3b + 4c
        ≤ 2n.

The last step uses 2n = 6ℓ+5a+4b+3c and a ≥ 2c. This is
impossible since 62A < 1. This proves §2 without any search.

## 4. A degree bound also for singular real solutions

We give the general algebraic step to handle the possibility
that a real point is isolated among the reals but belongs to
a higher-dimensional complex variety.

Let p₁,…,pₗ have degree at most two in N variables over a
subfield K of ℝ. Every real common zero a is approximable by
real common zeros of **joint degree at most 3ᴺ over K**.
An isolated zero therefore already satisfies that bound.
The assertion is immediate for N = 0.

Write f = Σ pⱼ². Choose a rational vector c close to a.
For real u > 0 minimize on all of ℝᴺ the polynomial

    gᵤ(x) = Σ (xᵢ−cᵢ)⁴ + u f(x).

A minimum exists by growth at infinity. Its value is at most
Σ (aᵢ−cᵢ)⁴, so all minimizers stay close to c. Along a sequence
u → ∞ take a converging subsequence of minimizers. Its limit
b satisfies f(b) = 0 and is as close to a as desired by the
choice of c. We show that b has the asserted degree.
Treat u as indeterminate. In the polynomial ring over K(u)
take the quotient by the N partial derivatives of gᵤ in x.
This algebra has dimension at most 3ᴺ over K(u). Indeed, at
each homogeneous degree d, start with all monomials of degree
d. For each divisible by a cube xᵢ³, choose one such i and
replace this factor by the cubic homogeneous part of
(∂gᵤ/∂xᵢ)/4. These polynomials still form a basis, since at
u = 0 the change is the identity. Modulo the partial derivatives
each such replacement therefore reduces to smaller degrees.
Induction leaves just the monomials with every exponent at most
two as a spanning set. Only degrees through 2N+1 are needed,
since at 2N+1 every monomial is divisible by a cube.

For any rational linear form L, the powers 1,L,…,L^(3ᴺ) are
linearly dependent in the quotient. Clearing denominators
gives a nonzero polynomial P(u,Z) over K of Z-degree at most
3ᴺ such that P(u,L(x)) belongs to the ideal of the derivatives
over K[u,x]. Thus it vanishes at the minimizers. Dividing by
the highest power of u in P and taking the chosen subsequence
shows that L(b) is a root of the corresponding nonzero leading
coefficient polynomial in Z.

In particular the coordinates of b are algebraic. A rational
linear combination generates their joint field over K. Indeed
it suffices to separate the finitely many distinct embeddings
over K, which is possible by avoiding finitely many proper
linear subspaces of the rational coefficient space. The
extension is separable since K has characteristic zero. The
bound for that combination proves the claim.

Apply this step over ℚ to §1. Substitution back into the
original charts requires no further field extension. A sufficiently
close approximation preserves the exact graph. In the isolated
case only finitely many sign choices remain after fixing the
labelled basis, so the approximation proves the same statement
for the original coordinates.

For a flexible placement this argument bounds the degree of a
placement one can **choose** arbitrarily nearby. No absolute
algebraicity claim for every point of such a family follows.
