# The path with different interiors

This is the common setup for type 14 of
[064q](064q-witness-types.md). Suppose five independent
real rays A,B,C,D,E meet every listed basis except F,
with all perpendicularities imposed in dimension three.
The blockers A,B,C are perpendicular to different axes
of F and the interiors D,E are perpendicular to none.
Assume the three right angles

    ABD,       BCE,       CDE,

where ABD means B,D project perpendicularly onto A⊥.
The right angles need no listed bases.

## 1. Parameters

Argue by contradiction to colourability. Use the
coordinates of [064zz](064zz-the-cycle-forces-a-negative-product.md)
with the blockers relabelled. They span by
[064zb](064zb-three-blockers-span.md) and there is no
projected right angle among them by 064q.

    B = (1,0,0),    C = (1,b,0),    A = (bT,u,1),
    f_B = (0,a,1),  f_C = (b,−1,a), f_A = (1+a²,b,−ab),
    T = (a−u)/(1+a²),   g = u+T,    b,u > 0.

Indeed the y coordinate of A is nonzero by the absence
of BAC, and we can reflect axes to fix the signs shown.
The last coordinate of f_B is nonzero by BCE and
interiority of E. Then a ≠ 0 since f_B does not block C.
The remaining axes and f_A·A = 0 give the displayed
equations.

BCE and CDE give respectively

    E = (1,0,b n),    D = l C + (−b n,n,1).

For the second, the component perpendicular to C is
nonzero and parallel to the common normal of C,E.
Define

    R = b²,     M = 1+R,       P = 1/M,      K = R/M,
    L = 1+u²,   Z = L+R T²,    w = u−R T,    Δ = 1+u w,
    X = 1+u g,  V = 1+R n²,    W = 1+M n²,   J = 1+M n u,
    q = L−R T n,        j = M L n+R T.

We have w,Δ nonzero by the absence of CAB,ABC respectively.
The values T,g,n are nonzero by nonorthogonality and
distinctness. Now ABD is equivalent to

    l = b(n X+T)/Δ,     D = (b T J/Δ, j/Δ, 1).

Thus l,J are nonzero since C·D = M l and B·D ≠ 0.
Also 1+a n and M n−a are nonzero by interiority of E,D
against f_C. Finally 1+w n and w−M n cannot vanish. A
vanishing value would give CAD or CAE, completing a
cycle by ABD and BCE. Such a cycle has been excluded in
[064zzb](064zzb-no-cycle-with-one-repeated-interior.md).

## 2. Four two-star tests

Write AD for dropping A,D and retaining B,C,E,f_A.
Similarly BE,CE,CD each retain the three remaining
selections and prescribe the dropped blocker's axis.
In each case this gives independent prescriptions meeting
all bases outside the two stars.

Each table has two columns α,β and two positive bounds
U,V₀. By [064m §2](064m-five-for-one-miss.md) it suffices
for colourability that

* every product within α exceeds −U,
* every product within β or across columns exceeds −V₀.

Indeed take a common normal N and transverse vectors H,I
in the two planes, each perpendicular to N. The table
entries at a prescription Y are H·Y/(N·Y), I·Y/(N·Y).
In each case

    H·H = H·I = U (N·N),         I·I = V₀ (N·N).

Thus the slopes in orthonormal coordinates are α/√U,
β/√V₀ and the transverse unit vectors have product
√(U/V₀). This gives both bounds. As usual use a table
only when its denominators are nonzero.

### AD

Take c = (M n−w)/J and G = (0,1,−u). Then
D = (J/Δ)(A+cG). Use

    N = (L,−b T u,−b T),    H = Z G/b,   I = (Z G−c L A)/b,
    U = Z/R,       V₀ = (Z+L c²)/R.

| Ray | α | β |
|:---|---:|---:|
| B | 0 | −T c |
| C | Z/Δ | (Z−c L g)/Δ |
| E | −n u Z/q | −(n u Z+c L(T+n))/q |
| f_A | g/a | g/a |

Equivalently the last column for C,E is

    (X−M n T)/J = −T c+Z/J,       −T c−n Z j/(q J).

### BE

Use

    N = (0,1,0),   H = (0,0,1),    I = (−b n,0,1),
    U = 1,         V₀ = V.

| Ray | α | β |
|:---|---:|---:|
| A | 1/u | (1−R n T)/u |
| C | 0 | −n |
| D | Δ/j | (Δ−R n T J)/j |
| f_B | 1/a | 1/a |

Equivalently the last column for A,D is

    −n+(1+w n)/u,       −n+W Δ/j.

### CE

Put N₁ = (−b n,n,1), N₂ = (−b,1,−M n),
r = (1+a n)/(M n−a). Use

    N = N₁,        H = N₂/M,       I = N₁ × E,
    U = P,         V₀ = V.

| Ray | α | β |
|:---|---:|---:|
| B | P/n | −n |
| A | (P w−n)/(1+w n) | (u−n+R n² g)/(1+w n) |
| D | 0 | b l |
| f_C | r | r |

### CD

Put s = 1/(b M l). Use

    N = N₂,        H = N₁,         I = N₁−W C/(M l),
    U = P,         V₀ = P+R W s².

| Ray | α | β |
|:---|---:|---:|
| B | n | n+W s |
| A | (1+w n)/(w−M n) | (1+w n−R g W s)/(w−M n) |
| E | 0 | s |
| f_C | P/r | P/r |
