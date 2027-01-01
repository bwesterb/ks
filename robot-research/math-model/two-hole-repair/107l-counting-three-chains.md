# Counting the three chains eliminates the sign loss through 29

Use [107k](107k-an-interior-and-the-field.md). Let X be a
ray-critical uncolourable family of at most 31 distinct real
rays, using every perpendicular pair and all T geometric bases.
Let S be independent, generating X by common perpendiculars and
meeting every basis except F. Let h count its interiors in F.
Write K and L for the respective squared-cosine fields of X
and S.

**Theorem.** If h ≥ 1 and K differs from L then

    N ≥ T + h + 15,          N ≥ 23 + 2h,          2 ≤ h ≤ 4,

where N is the number of rays. In particular **K = L through
29 rays whenever h is positive**. This follows by the thirteen
bases theorem [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
At order 30 the only possibilities with positive h have
T = 12 or 13 by [056x](../base-types/056x-twelve-through-thirty.md)
and h at most 3. At order 31 we need T ≤ 14.
There is no flatness hypothesis.

## 1. Three chains and private leaves

Suppose K differs from L and h is positive. We are in the
exceptional case of 107k. Use its notation. There are exactly
two blockers per axis. The slopes a < a′ at the first axis are
positive, and those in each other pair have opposite signs.
Their products α,β,γ satisfy

    β = −1/(1+α),      γ = −(1+α)/α.

In any met basis call the two rays outside S leaves. Say a leaf
is free if it has no other neighbour in S besides the selected
centre of that basis. Every met basis has a free leaf. Indeed
if both leaves were blocked by other choices, the argument of
[064i §§1–2](../island-skeleton/064i-one-square-root.md) would put
S in the three coordinate planes of F, contrary to h positive.
Here K is the field of the signed triple products together with L
by generation. Every free leaf is outside F since the F axes
have two blockers each. It is private since in another met
basis there would be a different selected centre.

For each axis select it and drop its two blockers. Use a
shortest obstruction chain as in [064k §2](../island-skeleton/064k-signs-after-any-deletion.md).
This chain uses j+1 sides through the blockers for some j ≥ 1,
alternating between them. The case j = 0 would have both leaves
blocked. Write the leaves of each side as xᵢ,yᵢ, for 0 ≤ i ≤ j.
The contacts are

    u ⊥ x₀,      yᵢ ⊥ xᵢ₊₁,      yⱼ ⊥ v,

for retained choices u,v. The chain sides are distinct. All leaves
are interior. **Every leaf except x₀,yⱼ is free.** Indeed a block
at xᵢ would give a shorter chain from i onwards if i > 0, and a
block at yᵢ would give a shorter chain ending at i if i < j.
The other dropped blocker cannot be perpendicular to any such
leaf since this would force it onto the axis.

Write J for the sum of the three j values. The chains have J+3
distinct sides since each has just one plane normal. They contain
2J distinct free leaves. In §§2–4 we prove two more facts.

* The six end leaves x₀,yⱼ are distinct.
* At the first axis j ≥ 2, so J ≥ 4.

This will suffice. Each of the T−4−J remaining met bases
contributes a further free leaf. There are at least h such
bases, since each selected interior occurs somewhere by
criticality and none lies in a chain basis. Hence

    N ≥ 3 + (6+h) + 2J + 6 + (T−4−J) = 11 + h + J + T,
    N ≥ 3 + (6+h) + 2J + 6 + h       = 15 + 2h + 2J.

## 2. A chain has two plane ends or two interior ends

Use unit vectors when taking squared cosines c(x,y). The
notation c for a slope will only occur without arguments.
At the first axis use transverse unit directions

    wₐ = (0,−a,1)/√(1+a²),         d = wₐ·wₐ′.

For a retained choice u at the end with normal A(a), put
H(u) = (u·wₐ)/u₁. Use its own normal at each end. Then

    H(u)H(v)dʲ = −1,           H(u)² + 1 = (1−c(u,A(a)))/c(u,e₁).

The first formula follows by successive projections and the
second by decomposition into orthogonal components. At the
other axes use cyclic coordinates, allowing a negative d.

All blocker squared coordinates lie in L, as do d² and the
numerator on the right. Every squared coordinate of a selected
interior lies outside L. Indeed the conjugate changes tᵢ² to
Tᵢ² and the difference is UᵢVᵢ ≠ 0 in 107k §1. Thus the
squared equation forces u,v to be either both interiors or
both plane blockers.

In the latter case the two plane blockers must be in the
same plane as each other. Otherwise H(u)H(v)dʲ is a nonzero
L-multiple of abc, which changes sign under the conjugation
of 107k §2. To see the multiple directly, in the first
axis coordinates

    H(B(b)) = 1/(b√(1+a²)),       H(C(c)) = −ac/√(1+a²).

The square roots cancel since d = (1+α)/√((1+a²)(1+a′²))
and the end normals differ exactly when j is odd. All slope
squares and within-plane slope products are in L. The claim
on abc follows also by taking the signed triple product of
A(a),B(b),C(c). It belongs to K and changes sign. The same
calculation applies cyclically.

## 3. No end leaf shared by two chains

First consider plane ends at the A chain. For two B ends
their slopes must be opposite in sign, hence they use both
B blockers. If j is odd their H product is −d, impossible.
If j is even its absolute value is (1+α)/(1+a²) when the
end normal is A(a). This must exceed one, so only the smaller
slope works. Likewise with C ends the even product in absolute
value at slope a is a²(1+α)/(α(1+a²)), so only the larger
slope works. The odd product is again −d.

At the B chain we have d = (1+β)/√((1+b²)(1+b′²)) > 0.
Two C ends give absolute product (1+β)/(1+b²) < 1 in the
even case and d < 1 in the odd case. Two A ends give the
wrong sign in the even case since both slopes are positive.
In the odd case with end choices A(f),A(g) the absolute
product is d fg/α. Thus **both must be the larger A blocker**.
Exchanging coordinates 2 and 3 exchanges B and C, inverting
all slopes. Hence the C chain with plane ends needs **both
ends at the smaller A blocker**.

Suppose an end leaf belonged to two chains. It would be
perpendicular to two blockers of different planes. No third
blocker can be perpendicular to it. Two in one plane would
force the leaf to be an axis, while one in each plane would
give abc = −1, impossible by §2.

Nor can a selected interior be perpendicular to this same
leaf. Cycle the coordinates so its two known blockers are
A and B, and align them in the two placements of 107k.
The leaf stays fixed as their unique common perpendicular.
If an interior t were perpendicular to the leaf, both U
and V from 107k §1 would be perpendicular to it. But the
leaf is one of the directions (1,ab,−b) for choices of a,b
from the two pairs. The directions U,V themselves use two
complementary choices. Of the other two directions, each
has nonzero inner product with U. Indeed the products for
representatives with first coordinate one, sharing either
a or b with U, are

    1 + (1+a²)β,       1 + (1+α)b²,

respectively. Vanishing would require a² = α or b² = β,
impossible with distinct slopes. These equations use (1) of
107k, valid also after cycling.

Thus a shared end leaf would use exactly the two blockers,
each a chain normal and a retained end choice for the other
chain. The restrictions on plane ends at the beginning of
this section exclude this in all three pairs of chains.
Within each chain the two end leaves are different since two
different sides at the same normal cannot share a leaf, and
two different normals in one plane have only the axis as
common perpendicular.

## 4. At least two contacts in the A chain

Section 3 already proves this for plane ends. For interior
ends use positive p,q with p+q = 1 and q/p = α. Put
a = w√(q/p),   a′ = √(q/p)/w,  where 0 < w < 1.
Write b = √p u and c = v/√q. Then u runs through one pair
of numbers with product −1, and so does v. We now use u,v
as parameters of an interior. Formula (2) of 107k becomes

    t(u,v) = (1−wuv, √q(v+wu), −√p(u+wv)).

Put P = p+w²q and Q = q+w²p. The transverse ratios at
the two A normals are

    Hₐ(t)  = −(Pu+wv)/(√P(1−wuv)),
    Hₐ′(t) = −(wu+Qv)/(√Q(1−wuv)),        d = w/√(PQ).

Suppose j = 1, starting at A(a). Let t(u,v) and t(s,t₀)
be the two end choices. The chain equation is

    0 = (Pu+wv)(ws+Qt₀) + (PQ/w)(1−wuv)(1−wst₀).

Divide by w. All of p,q,w²,u²,v² and the ratios s/u,t₀/v
belong to L. The product wuv = abc changes sign under the
nontrivial automorphism. Separating the two parts gives

    0 = Pus + Qvt₀ + (PQ/w²)(1+w²usvt₀),
    0 = PQ(ut₀−uv−st₀) + w²sv.

If s = u or t₀ = v the second equality requires PQ = w²,
whereas PQ−w² = pq(1−w²)² > 0. Otherwise us = vt₀ = −1 and
the first equality requires

    0 = −P−Q + (PQ/w²)(1+w²) = (1+w²)(PQ/w²−1),

again impossible. This proves J ≥ 4, completing the count.
