# An exceptional blocker

Use [096](096-four-centres-and-two-bases.md). Suppose A is a
common blocker with f_A perpendicular to g_A. Choose these
axes and A as an orthonormal frame. Let B be another
common blocker and take it as (p,q,1) with p,q > 0 by
reflection. Then the two missed bases have representatives

    F     (1,0,0),    (0,1,−q),    (0,q,1),
    G     (0,1,0),    (1,0,−p),    (p,0,1),

where B blocks the middle axis in each. Set L = 1+p²+q².
Only A can be exceptional.

## 1. Three common blockers

Here C = (−1/p,−1/q,1) blocks the last axis in both bases,
and D is interior in both. The triple of A,B,C has negative
product of the three overlaps, so no witness is possible
on it. At B,C there must be witnesses using D. They cannot
both use the other of B,C. By interchanging B,C as needed,
the two witnesses are BAD and either CAD or CBD. After an
interchange use the same frame convention with the new B.

Use A as first coordinate and the projection of B for the
second, with b = √(p²+q²). Since B·C = −1 and we have BAD,
the representatives become

    A = (1,0,0),    B = (1,b,0),    C = (1,−2/b,c),    D = (1,b,d).

The first coordinate stays one. Thus C·D = cd−1.
In case CAD this equals C·C > 1, giving cd > 2. In case
CBD it equals −(B·B)(C·C) < −1, giving cd < 0.

Drop A,B and keep C,D. With k = 1/√(1+b²), the two columns
are

    −2/(bc),             b/d
    −k(2+b²)/(bc),       0.

If cd < 0 all entries have the same weak sign. Otherwise
the products are 2/(cd) and k²(2+b²)/(cd), both below one.

## 2. Two common blockers

Now C blocks just the last axis of F and D just the last
axis of G. In the initial frame write

    C = (c,−1/q,1),     D = (−1/p,d,1).

We first show

    a = −pc > 1,        e = −qd > 1.

Use F as a coordinate frame. Consider the closed octant
of the interior D, selecting the rays with nonzero coordinate
along the middle axis f_B of F. The selection includes D.
It meets G since G contains g_A, a blocker at the first
axis, and the coordinate required to be nonzero is the
second. Thus by [064p §1](../island-skeleton/064p-blockers-by-octants.md)
the sign of B on the first and last coordinates must match
D. Otherwise F and every basis through the three blockers
of F are met, giving a colouring. The two products have
signs of p(1+q²) and −(1+qd)/p respectively, so e > 1.
Exchanging the frames gives a > 1.

Now B·C = −a, B·D = −e. Neither BAC nor BAD can hold
as A has positive product with all three. The required
witness at B is BCD. Thus

    L(1+a/p²+e/q²) = ae,        a > L/q².                          (1)

Drop A,C prescribing B,D,g_A. Use the common normal H and
transverse vectors W₁,W₂ given by

    J = c²+1/q²,          k = 1/√(1+J),
    H = (1/q,c,0),        W₁ = (c,−1/q,0),      W₂ = k(c,−1/q,−J).

All have length √J, and the transverse overlap after
normalisation is k. Write sᵢ(X) = (X·Wᵢ)/(X·H).
The denominators for B,D,g_A are

    (p²−a q²)/(pq) < 0,       (ae−1)/(pq) > 0,       c < 0.

All three first slopes are positive. Indeed their
numerators are −a−1, a/p²+e/q², −1/q. Moreover

    s₂(B) > k s₁(B) > k s₁(g_A) = s₂(g_A) > 0,

using s₁(B) = (a+1)pq/(aq²−p²) and s₁(g_A) = p/(aq).
Only s₂(D) could be negative, so it suffices to show
1+s₂(B)s₂(D) > 0.

Let P_C be orthogonal projection at C. By (1),

    B·P_C D = −e + a²e/[L(1+J)] < 0,

since a² = (B·C)² < (B·B)(C·C). This product is
(B·H)(D·H)[1+s₂(B)s₂(D)]/J, with negative prefactor.
This proves the last test and finishes the argument.
