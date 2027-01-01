# A unique hexagon at three coplanar leaves

Take a unit normal e and three distinct pairwise
nonperpendicular rays d₁,d₂,d₃ in e⊥, with unit
representatives. We call them leaves here. Write

    P(X) = (e·X)(d₁·X)(d₂·X)(d₃·X),
    σ = (d₁·d₂)(d₂·d₃)(d₃·d₁).

Call a real orthogonal basis **level** when the sum of P
over its three unit rays is zero. Rank loss requires this condition
in the star alternative of [101h](101h-high-rays-force-factors.md)
with these three leaves. It also requires it with just three
coplanar high rays if they are pairwise nonperpendicular.

Select all three leaves. Remove the bases met. A slot in
a remaining basis is **blocked** if it is perpendicular to
some leaf. In particular e is blocked.

**Hand theorem.** Consider even the family of **all** real
level bases. After the selection, the requirements on
available slots have size zero, two or three. For size
two, make a graph joining the two available slots.

* If σ < 0 there are exactly two completely blocked bases,
  exchanged by reflection in e⊥. The pair graph is a matching.
* If σ > 0 there is no completely blocked basis. The pair
  graph consists of isolated edges and **exactly one cycle
  of length six**. Reflection in e⊥ sends each cycle vertex
  to its opposite. There are no further perpendicular pairs
  among the six vertices.

In particular any finite list of level bases inherits a
subgraph of this graph, with all possible overlaps confined
to one hexagon. The unrestricted family here is a description
of which individual bases satisfy the equation. It need
not be simultaneously satisfiable.

## 1. Zero slots and labels

A remaining basis through e has two slots in e⊥. Neither
can be blocked since then the third ray completing e and
that slot would be a leaf. Such pairs are disjoint.

In a remaining basis away from e, a blocked slot h has
a unique label i with h perpendicular to dᵢ. Two labels
would make h equal to e. Neither of the other slots can
be in e⊥, since then h would be the common perpendicular
of two distinct rays there. In particular a pair from a
basis through e never overlaps a pair from a basis away
from e.

If one slot is blocked, the P values on the other two sum
to zero. If either is also blocked then both are, since
each has nonzero e component. The labels of three blocked
slots must be distinct or the basis would contain a leaf.
Each has the form

    hᵢ = e × dᵢ + sᵢ e

up to scale. Its component on e × dᵢ is nonzero since we
are away from e. The orthogonality equations are

    sᵢ sⱼ = −dᵢ·dⱼ.

There are exactly two solutions, negatives of each other,
when σ < 0, and none when σ > 0. No slot in these solutions
is a leaf or e. This proves the completely blocked assertion.

It remains to classify the overlaps of pairs away from e.
Every endpoint u has P(u) ≠ 0, and a label i determines
the other endpoint as the projection of dᵢ perpendicular
to u. The degree is at most two. Indeed the frequency-four
argument of [101h §1](101h-high-rays-force-factors.md#1-restricting-to-a-pencil)
gives at most two level bases through u, since the four
linear factors of P all have nonzero projection onto u⊥.

## 2. A repeated endpoint forces a continuation

Take a unit endpoint u and write

    h = e·u,     t = h²,       x = dᵢ·u,      y = dⱼ·u,      z = dₖ·u,
    p = dᵢ·dⱼ,      q = dᵢ·dₖ,      r = dⱼ·dₖ,

where i,j,k are the three indices in some order. A pair
of label i at u would have other endpoint

    v = (dᵢ−x u)/√(1−x²),       h′ = e·v = −hx/√(1−x²).

Since (e·v)(dᵢ·v) = −hx, the level test is

    yz = (dⱼ·v)(dₖ·v).

Equivalently

    Eᵢ = (1−2x²)yz + x(pz+qy) − pq = 0.                         (1)

Conversely this makes the basis level with P(v) ≠ 0, so
the pair occurs. The completion perpendicular to u and dᵢ
cannot be e or a leaf.

Suppose two labels i,j occur at u. We claim

    p = (1+2t)xy.                                                 (2)

Indeed write dₖ = a dᵢ + b dⱼ. Then z = ax+by, q = a+bp,
r = ap+b. Equations Eᵢ = Eⱼ = 0 are homogeneous linear
in a,b. The row of Eᵢ is

    ((1−x²)(2xy−p),  y²−p²+2pxy−2x²y²),

and the row of Eⱼ exchanges x,y and swaps columns. Expanding
their determinant gives

    (p−xy)(1−p²)[p−(1+2t)xy],

using x²+y²−2pxy = (1−p²)(1−t) by horizontal projection.
The first factor cannot vanish since dⱼ·v ≠ 0. This proves
(2). Conversely given (2) and Eᵢ = 0 we also get Eⱼ = 0,
provided the row of Eᵢ is nonzero. Its first entry could
vanish only at t = 1/2, and then the second becomes
y²(1−2x²). The exception x² = t = 1/2 gives the rays
proportional to dᵢ ± e, which pair with each other at
label i. They cannot be repeated since then Eⱼ would be
(q−pr)/2 up to signs, nonzero as the projections of dᵢ,dₖ
off dⱼ are nonzero and parallel.

Now (2) and the level test give

    dⱼ·v = −2hh′y,               z = −2hh′(dₖ·v).                (3)

Hence

    q = xz + (dᵢ·v)(dₖ·v) = (1+2h′²)(dᵢ·v)(dₖ·v).

The exceptional pair would also make u exceptional.
By the converse just proved, v has a second pair, of
label k. Thus in either direction from any repeated endpoint
the edge labels continue in period three.

## 3. Six steps close the cycle

At a repeated vertex u let k denote its **missing label**,
the one other than the two incident labels. Put

    Zₛ(u) = h(dₛ·u)             for s ≠ k,
    Zₖ(u) = h(dₖ·u)/(2t).

All entries are nonzero and independent of the sign choice
for u. By (3) and the formula for v,

    Z(v) = −Z(u).

Take a fixed linear relation Σ cₛdₛ = 0 among the leaves
with every cₛ nonzero. Write S = Σ cₛ Zₛ(u). Then

    S = (1−2t)cₖ Zₖ(u).                                         (4)

S cannot vanish. Otherwise every consecutive vertex would
have t = 1/2. For consecutive vertices u,v the formula for h′
then gives x² = 1/2, the exceptional pair already excluded.

The missing label therefore determines t along the component.
Indeed the entire vector Z changes at each step only by its
sign. After three steps the missing label repeats, t agrees
and Z is negated. Thus h times the horizontal projection of
the new vertex is the negative of that for the old vertex,
by taking scalar products with the leaves. This is reflection
of the ray across e⊥. It changes the ray, since h and the
horizontal part are nonzero. Six steps return to the same
ray. Since the missing label has period three, all six rays
are distinct.

Distance-two vertices cannot be perpendicular. Reflecting
one of them would give a neighbour of the other, changing
their scalar product by a nonzero amount. Opposite vertices
have product 1−2t up to sign, nonzero by (4).

By (2), on the vertex missing k the sign of p equals that
of ZᵢZⱼ. Going around the three missing labels shows that
σ must be positive.

## 4. Finding the cycle and proving uniqueness

Suppose σ > 0. Sign the leaves so all three mutual scalar
products are positive. Their angles lie in an open interval
of length π/2. Name the extreme leaves i,j, placing them
at angles θ,−θ with 0 < θ < π/4, and put the middle leaf k
at angle δ, with |δ| < θ.

In any cycle exactly the two vertices missing k have t > 1/2.
To see this take cᵢ,cⱼ positive and cₖ negative in §3.
All three Z entries have equal sign since p,q,r are positive.
Thus (4) makes the heights at the two other missing labels
both above 1/2 or both below. They occur consecutively and
consecutive squared heights sum to at most one, ruling out
the first option. The claimed heights follow.

At a vertex u missing k with t > 1/2 choose x,y positive.
Write χ for the angle of the horizontal projection of u.
With p = cos(2θ), equation (2) becomes

    cos(2χ) = p (2−f)/f,          f = (1−t)(1+2t).               (5)

Here x = √(1−t) cos(χ−θ) and y = √(1−t) cos(χ+θ).
As f < 1 and x,y are positive, this implies |χ| < θ.

Equations (3) and their versions starting at label j give

    q = z [1/x + (2t−1)x]/(2t),
    r = z [1/y + (2t−1)y]/(2t).                                  (6)

Indeed substitute dₖ·v = (q−xz)/√(1−x²) in (3).
Divide the difference by the sum in (6), and use
(q−r)/(q+r) = tan δ tan θ and (x−y)/(x+y) = tan χ tan θ.
The result is

    tan δ = −tan χ (1−g)/(1+g),        g = p(2t−1)/(1+2t).        (7)

These equations give exactly one choice of t,χ. Increase t
from 1/2 to the unique value below one at which f = 2p/(1+p).
Then f decreases strictly and by (5) the magnitude of χ
decreases continuously from θ to zero. Since g increases
from zero and stays below one, the magnitude of the right
side of (7) decreases strictly from tan θ to zero. This fixes
t > 1/2, and the sign of χ is opposite to that of δ, or zero
when δ = 0.

For existence, take this t,χ and either sign of h = ±√t.
Then x,y,z are positive, and (2) holds. The right sides of
(6) have the ratio q/r by (7). To see the scale is correct
use the linear identity

    (x−py)q + (y−px)r = (1−p²)z.

This follows from projecting u onto the plane of dᵢ,dⱼ.
The right sides of (6) satisfy the same identity, since
after dividing by z/(2t) the left side becomes

    2 − p(x²+y²)/(xy) + (2t−1)(x²+y²−2pxy)
        = 2t(1−p²)

by (2) and the horizontal projection formula in §2.
Hence (6) holds. Reversing the calculations gives (3) and
the level test at i, then also at j by symmetry.

Thus this vertex is repeated and §3 gives a six-cycle.
The only two possible vertices missing k are exchanged
by reflection and already belong to this cycle. This
proves uniqueness.
