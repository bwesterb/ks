# Which box mates can give overlapping requirements?

Use the rectangular box alternative of
[101h](101h-high-rays-force-factors.md). The four diagonal rays
have unit representatives

    d₁ = ( A, B, C),    d₂ = ( A,−B,−C),
    d₃ = (−A, B,−C),    d₄ = (−A,−B, C),

where A,B,C > 0. Put

    a = A²,       b = B²,       c = C²,       a+b+c = 1,
    p = 2a−1,     q = 2b−1,     r = 2c−1,     pqr ≠ 0.

Write D for these four rays. Call a basis **level** if for
P(X) = ∏ (dᵢ·X) it satisfies

    Σ_{u in the basis} P(u) = pqr                             (1)

on unit representatives. All bases through D are level.
When the four rays each occur at least three times, quartic
rank below ten forces every required basis to be level.

Select D. Call a ray **blocked** if it is perpendicular to
some member of D. The **residual** bases are the level bases
avoiding D. Each has one, two or three available rays, since
three blocked rays would violate (1). A blocked ray belongs
to at most one residual basis. Indeed it already occurs
in a basis through D, and by the pencil argument of
[101i §3](101i-four-diagonals.md#3-which-blocked-rays-can-occur-at-a-residual-pair)
every ray outside D lies in at most two level bases.
In particular a common normal of two diagonals occurs in
no residual basis.

**Theorem.** Take any common normal m of dᵢ,dⱼ. Complete
dᵢ,m to a basis by a third ray w. If w occurs in a residual
basis, then

* both other slots are available,
* neither available slot occurs in **any other** residual
  basis containing a blocked ray.

In particular all two-ray requirements obtained this way
are disjoint both from one another and from every other
one- or two-ray requirement. This takes no order bound.
If the sides transverse to dᵢ+dⱼ have equal lengths, w
occurs in no residual basis at all.

## 1. The quadratic for a new basis through w

By sign changes and relabelling coordinates take i = 1,
j = 2. Write L = b+c and choose m = (0,C,−B)/√L. In the
ordered plane d₁,m perpendicular to w the four diagonal
projections have coordinates

    (1,0),     (p,0),     (q,s),     (r,−s),      s = 2BC/√L.

In a residual basis w,u,v we can write

    u = (d₁+z m)/√(1+z²),     v = (m−z d₁)/√(1+z²),

with z finite and nonzero. Expand (1) and divide the
difference pqr−P(u)−P(v) by 2pz/(1+z²)². This gives

    E(z) = z(qr+s²) − s(c−b)(1−z²) = 0.                       (2)

If b = c this is impossible, as q = r. Also u is
nonperpendicular to d₁,d₂. It cannot be perpendicular to
d₃ since

    2s E(−q/s) = −(q+r)(s²+q²) > 0.

Interchanging b,c gives the same conclusion for d₄,
and interchanging u,v proves that both slots are available.

## 2. A phase test at a repeated slot

In the plane perpendicular to u let φᵢ be the direction
angle of the projected dᵢ. These projections are nonzero.
The sum in (1) on bases through u is

    constant + λ cos(4θ − Σφᵢ)

where θ is the angle of a second slot and λ ≠ 0. Indeed
the product of the four cosines cos(θ−φᵢ) has a single
frequency-four term with this phase. Adding its quarter-turn
removes frequency two and doubles the term of frequency four.

The basis w,u,v gives a solution at θ = φ₁, since w is
blocked by d₁. If a distinct basis through u uses a blocked
ray, it gives another solution at φᵢ for some i ≠ 1. Their
phases must be opposite modulo 2π, since equal phases would
give the same basis. Thus with j,k the remaining two indices

    φ₁ + φᵢ − φⱼ − φₖ = 0    mod π.                          (3)

Here is a polynomial test for (3). Use unnormalized
coordinates U = (X,Y,Z) for u, and write

    Hₗₘ = (dₗ·dₘ)(U·U) − (U·dₗ)(U·dₘ),
    Jₗₘ = U·(dₗ × dₘ).

Taking the sine of (3) gives

    J₁ⱼ Hᵢₖ + Jᵢₖ H₁ⱼ = 0.                                    (4)

For i = 2, j = 3, k = 4 this is

    X [(b−c)X² − (a+c)Y² + (a+b)Z²] = 0

after division by −4BC. For i = 3, j = 2, k = 4 the
test exchanges X,Y and a,b. Case i = 4 follows from
i = 3 by swapping Y,Z and b,c.

## 3. Incompatibility with the quadratic

Put t = z/√L, hence U = (A, B+Ct, C−Bt). Equation (2)
multiplied by √L becomes

    F(t) = t(Lqr+4bc) − 2BC(c−b)(1−Lt²) = 0.

For i = 2 the left side in the test after (4) becomes

    A t [(b−c)t − 2BC(1+a)].

But at t = 2BC(1+a)/(b−c),

    (b−c) F(t)/(2BC) = 2a²(L+2abc) > 0,

using qr = a²−(b−c)².
For i = 3 the expression becomes

    (B+Ct) L t [(1−2c)t − 2BC].

The remaining possibilities are excluded by

    F(−B/C)          = −BL(1−2ab)/C,
    F(2BC/(1−2c))    = 4Babc(1−2ac)/[C(1−2c)²].

Both values are nonzero since ab,ac ≤ 1/4 and r ≠ 0.
Swap b,c and reverse t for i = 4. We can use v in place
of u throughout, proving the theorem.

## 4. Two consequences for unequal boxes

**One available slot.** Each unordered pair of blocking
labels gives at most two possible rays for the available
slot. For labels 1,2 these are the unit rays

    (±√[p+(a+4)bc], C(1−b), B(1−c)) / √(a+bc).               (5)

There are none if the square root is nonreal or b = c.
Indeed the two labels must be distinct, since otherwise
the basis would contain a diagonal. For the available
unit ray U = (X,Y,Z) put Dᵢ = U·dᵢ. In the basis with
two blocked rays we have D₁D₂ = p, hence D₃D₄ = qr by (1).
Subtract and add these products to obtain

    YZ = BC,       aX²−bY²−cZ² = a²−b²−c².

Using X²+Y²+Z² = 1 gives Y² = b or Y² = c(1−b)/(1−c).
The first gives a diagonal, the second yields (5) after
choosing Y,Z positive. At b = c the two roots coincide.

**Counting blocked rays.** Suppose k required bases use D
and s of the common normals occur twice among these bases.
They use 4+2k−s rays, since no three diagonals are coplanar.
The s doubled normals account for 2s separate bases.
Indeed at any diagonal the normals to the other three are
pairwise nonperpendicular. For example the product of the
unnormalized normals d₁×d₂ and d₁×d₃ is r−pq = −4ab.

Let e count other blocked rays outside these k bases.
At most

    2(k−2s)+e

blocked rays can supply a one-ray requirement or a two-ray
requirement that shares an available slot with another
one- or two-ray requirement. The common normals cannot do
so and the other mates in their 2s bases are excluded by
the theorem.

Consequently any uncolourable family with at most nine
available rays in its residual requirements must satisfy

    2(k−2s)+e ≥ 2.                                             (6)

Indeed otherwise there are only disjoint pairs and full
triples, colourable by
[101i §4](101i-four-diagonals.md#4-a-graph-lemma-on-available-rays).
No triangle of available rays can use an edge of one of
the pairs because its unique completion is blocked.
In particular if k = 12 and s = 6, an uncolourable family
through 31 covered rays needs at least two additional
blocked rays and has at most seven available rays in the
residual requirements.
