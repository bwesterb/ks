# What changes at four and five further bases

Fix a ray X with two neighbours A,B in real dimension three.
Call the bases through A or B the two stars. Give X one
and try to select an independent transversal of both stars
and k more bases, none containing X,A,B. Height means
squared inner product with X on unit representatives.

* For **k ≤ 3** [091l](091l-two-stars-and-three-bases.md)
  permits prescribing any highest slot of the further bases.
* At **k = 4** this fails. A rigid rational example on 27
  rays forces the unique **lowest** slot of every further
  basis, of height **1/9**. It still permits X at one.
* At **k = 5** X can be forced zero, even when the five
  further bases have no horizontal slots. The example uses
  30 rays with X of degree two.

These examples use hand arguments. The subsequent
[091q](091q-two-stars-and-four-bases.md) proves X can
always receive one at k = 4 without a prescription.

## 1. Four choices forced low

Write (x,y) for the ray (x,y,1). Take X = (0,0) and
A,B to be the horizontal axes along y,x respectively. Include
the twelve leaves

    U(t) = (t,0),    V(t) = (0,t),    t ∈ {±1, ±2, ±1/2}.

Each star contains three pairs of leaves, with parameters
t and −1/t. Take also the four bases F(s,t) indexed by
independent signs s,t, with slots

    P(s,t) = (−s,t/2),     Q(s,t) = (s/2,−t),     R(s,t) = (2s,2t).

Their heights are 4/9, 4/9 and 1/9. These four bases, the
six leaf pairs completed by their centres, and X,A,B are all
the geometric bases. The only other perpendicular pairs are
the contacts of a slot (x,y) in any F with U(−1/x) and V(−1/y).
These statements follow directly from the test

    1 + x x′ + y y′ = 0.

Select X. Let the choices on the two unit-slope pairs be
U(s),V(t). They exclude P,Q in F(s,t), forcing R(s,t).
This in turn forces U(2s),V(2t) by excluding their partners.
These exclude Q,P respectively in F(−s,−t), forcing
R(−s,−t) and hence U(−2s),V(−2t). Now all P,Q are excluded.
Conversely all four choices of signs work. Thus apart from
the two free signs the selected rays are exactly

    S = { (x,y) : x,y ∈ {−2,0,2} }.

In particular no uniform height guarantee strictly above 1/9
can hold for four further bases.

## 2. Five bases can force zero

Take t = −4 + √19 and add the basis of three ordinary
Cartesian vectors

    (1,t,−2),      (t,3,2t),      (t+4,−1,2).

Indeed t²+8t = 3. Their respective perpendiculars in S
include U(2), U(−2), V(2). This prevents selecting X.

Each new slot has exactly one rational perpendicular ray.
Indeed, writing it as a vector over ℚ plus t times a
vector over ℚ gives two independent rational vectors.
Any rational perpendicular must be perpendicular to both.
Thus the family has 30 rays, 63 perpendicular pairs and
twelve geometric bases, eleven of which miss X. All five
further bases consist entirely of rays nonorthogonal to X.

A colouring still exists. Take A, the three leaves V(1),
V(1/2), V(−1/2), all four P, and any one new slot.

## 3. All ways to close the example by one more basis

There are exactly **104** bases one can add to §1 to prevent
selection of X, keeping all perpendicular pairs and requiring
the old bases and the new one. Exactly **64** have no
horizontal slot. Every extension uses three new rays and
has the counts of §2. For the other 40, X has a third
neighbour. Each extension is colourable.

Indeed a candidate slot is compatible with some selection
from §1 if and only if it is nonorthogonal to every ray
in S. On each unit-slope pair it can then avoid a clash
since the only ray perpendicular to both leaves is the
horizontal centre. The two sign choices are independent.

Consequently an obstruction requires three perpendicular
contacts, one per slot, to three distinct rays of S.
One ray of S cannot block two slots, since then it would
itself be the third slot. Conversely three such contacts
suffice.

For an unordered triple a,b,c of the nine displayed
representatives (x,y,1) of S, put

    l = a·a,    m = b·b,    n = c·c,
    x = a·b,    y = a·c,    z = b·c,
    D = lmn − nx² − my² − lz² − 2xyz.

The matching lemma of [091h §2](091h-two-five-pair-completions.md)
gives zero, one or two matching bases for D negative, zero
or positive, respectively. Here is the full arithmetic table
up to signed permutations of the two horizontal coordinates.
For compactness −,0,+ in a point denote −2,0,2.

| a | b | c | D | Orbit size |
|:---|:---|:---|---:|---:|
| −− | −0 | −+ | −100 | 4 |
| −− | −0 | 0− | −84 | 4 |
| −− | −0 | 00 | −4 | 8 |
| −− | −0 | 0+ | 76 | 8 |
| −− | −0 | +− | 124 | 8 |
| −− | −0 | +0 | −116 | 8 |
| −− | −0 | ++ | −356 | 8 |
| −− | −+ | 00 | 60 | 4 |
| −− | −+ | +− | 284 | 4 |
| −− | −+ | +0 | 220 | 4 |
| −− | 00 | 0+ | 28 | 8 |
| −− | 00 | ++ | 28 | 2 |
| −− | 0+ | +0 | 108 | 4 |
| −0 | 0− | 00 | 12 | 4 |
| −0 | 0− | 0+ | 76 | 4 |
| −0 | 00 | +0 | 12 | 2 |

The orbit sizes sum to 84. Exactly 52 triples have positive D,
of which 32 omit X. Each positive D is nonsquare.

### No accidental old contacts

For any positive row write a candidate slot perpendicular to a
as Z = u+tv in a rational basis u,v of a⊥, allowing also the
projective endpoint v. The required equation of 091h is

    (b·Z)(c·Z) − z (Z·Z) = 0.

Its discriminant is d²D where u × v = d a. Indeed in an
orthonormal basis of a⊥ the symmetric matrix of the form
has eigenvalues

    (−z−xy/l ± √((m−x²/l)(n−y²/l))) / 2.

Thus minus four times its determinant is D/l. Changing basis
multiplies this by the squared area d²l.

Every slot is therefore genuinely quadratic over ℚ in
projective coordinates. As in §2, its unique rational
perpendicular is its designated ray from S. Thus none of
these bases is counted twice. They all give the same numbers
of rays, edges and bases, since each adds three slots, their
three mutual edges and exactly three old contacts. The
colouring in §2 uses none of S and works unchanged. The
horizontal slots are exactly those with contact at X.

## 4. Every basis away from X is needed

For any of the 104 obstructions each of the eleven bases
missing X is needed to prevent X at one. Thus deleting any
ray other than X also permits X at one.

Omitting the last basis works by §1. When omitting one old
basis, it suffices to find selections for the remaining old
bases with X and no other **common** ray from S. We can
then use some selection omitting one of the three contacts
in S and add its corresponding new slot. By symmetry there
are three cases.

* Omit F(+,+). Take U(1),V(1) and all four leaves of
  absolute slope 1/2. In each remaining F(s,t) take P if
  s = −1 and Q otherwise.
* Omit the basis of U(1),U(−1). Take V(1) and the four
  leaves of absolute slope 1/2. Take all four P.
* Omit the basis of U(−2),U(1/2). For either sign t take
  U(−1), U(−1/2), V(t), V(2t), V(t/2). On the four bases
  take R(−1,t), P(1,t), Q(−1,−t), Q(1,−t). The only
  selections in S besides X are V(2t) and R(−1,t), which
  both change on reversing t.

## 5. Rigidity even without the edge between centres

The perpendicularities in §1 force the displayed geometry
up to orthogonal transformations, even if the edge AB is
omitted. Require distinct rays throughout.

Indeed fix X vertical. Write U,V for horizontal unit
directions in A⊥ and B⊥ respectively, and p = U·V. The
centres are distinct so |p| < 1. In each star the leaves
can be written as X plus a nonzero multiple of U or V.
A horizontal leaf would require its partner to equal X.
Perpendicular leaves have slope product −1.

Let xₛ,uₛ be the unknown slopes of U(s), U(2s), and let
yₜ,vₜ be those of V(t), V(2t). Then x₊x₋ = y₊y₋ = −1.
Each slot P,Q,R is nonhorizontal. Indeed it is perpendicular
to a leaf at each centre, so a horizontal slot would have
to be perpendicular to both U and V. Write it as X+w
and use coordinates (w·U,w·V). Its two leaf contacts give
the table

    P(s,t)     (x₋ₛ, −1/v₋ₜ)
    Q(s,t)     (−1/u₋ₛ, y₋ₜ)
    R(s,t)     (uₛ, vₜ).

For two rows (a,b), (c,d) at matching signs the equation is

    1−p² + ac + bd − p(ad+bc) = 0.

Each first coordinate depends on s alone, each second
on t alone, and each changes when its sign changes.
Subtract the two s cases, then the two t cases. If p
were nonzero we would have

    Δa Δd + Δb Δc = 0.

Thus the ratios of the first and second differences in the
three rows would be nonzero and pairwise opposite, impossible.
So p = 0, proving AB.

The P,Q equation now gives

    x₋ₛ/u₋ₛ + y₋ₜ/v₋ₜ = 1.

The two terms are constant, say r and 1−r. The P,R equation
then gives

    1 − 1/r − vₜ/v₋ₜ = 0.

The ratio is constant in t and differs from one, so it
equals −1 and r = 1/2. The Q,R equation similarly forces
uₛ/u₋ₛ = −1. Hence x₊,y₊ are signs. Orient U,V so that
both are positive, recovering exactly §1.

Finally every extension in §3 has two placements for its
given labelled contacts, interchanged by conjugation over ℚ
after fixing §1. The least real field for a homogeneous
Cartesian placement is ℚ(√D). Indeed the quadratic construction
suffices. Conversely in a placement over a field L, take
representatives of X,A,B over L and rescale A,B so their
sums with X give the two positive unit-slope leaves. This
is possible over L by solving linear equations. The three
vectors are orthogonal with equal lengths by rigidity, so
the coordinates in this basis recover §1 up to choices
of signs. The projective quadratic slot then gives √D in L.

## 6. Counting up to symmetry

With X marked the 104 extensions give **14** classes up to
orthogonal transformations. Eight classes have no new
horizontal slot.

An isometry preserving X must preserve the pair A,B. These
are its two neighbours of degree eight, since any third
neighbour is a new slot of degree three. Thus up to the
sign of the whole transformation we have exactly the eight
signed permutations of the horizontal axes, fixing the
vertical unit vector. They all preserve §1.

For one fixed triple a,b,c the two matching bases are
interchanged by any horizontal reflection preserving that
triple as a set. To see this take orthonormal representatives
P,Q,R of the matching basis perpendicular to a,b,c in order,
and in these coordinates write

    a = (0,u,v),      b = (w,0,t),     c = (j,k,0).

The sign of

    det(P,Q,R) (utj − vwk)

is independent of the choices of signs for P,Q,R and of
the ordering of the three contacts. Indeed a transposition
changes both factors' signs. It changes under reflection
of the whole configuration and is nonzero by 091h §2.
Here a,b,c have their fixed last Cartesian coordinate one,
preserved by the horizontal symmetries.

Consequently any triple orbit having a reflection in its
stabiliser gives one class. An orbit of size eight gives two.
All smaller orbits in the table have such a reflection.
Indeed the quarter turns fix no triples, and a triple
invariant under a half turn consists of X and two opposite
points, which also admits a reflection. Counting the positive
rows gives the stated numbers.
