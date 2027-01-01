# Three blockers must span

**Hand theorem.** In any uncolourable real system of rays in
dimension three, with all perpendicularities respected, suppose
five independent rays meet all listed bases except one basis F.
The three selected rays blocking the axes of F are **linearly
independent**. Equivalently a transversal of this kind with
coplanar blockers gives a colouring, with no bound on size or
on the number of listed bases.

By [064q §3](064q-witness-types.md) it suffices to rule out
the coplanar instances of two types of projected right angles

    10     ABD, BAE, CDE
    17     ABD, BDE, CDE.

Here A,B,C block different axes of F, D,E are the other two
selections, and ABD means that B,D project to perpendicular
rays in A⊥. We can handle both types with the same two stars.

## 1. Orientation

Suppose A,B,C lie in a plane with unit normal H. For each
unit blocker X in this plane write W_X = H × X. Orient X so
that its axis in F has representative

    f_X = W_X + ℓ_X H,       ℓ_X > 0.

Indeed no axis is H, since that would have three blockers.
No axis lies in the plane either, since the projections of
the other two axes would then be parallel and nonzero,
making their blockers equal. Reversing H preserves the
chosen signs of A,B,C. Orthogonality in F gives

    X·Y = W_X·W_Y = −ℓ_X ℓ_Y < 0

for different blockers. Thus each blocker has one of the
other two on each side of its line. Otherwise the two
would have positive inner product.

In type 10 choose the sign of H so that W_C·B < 0, hence
W_C·A > 0. The first two right angles give

    D = A + d₀ H,    E = B + e₀ H,    d₀ e₀ = −(W_C·A)(W_C·B) > 0.

Rescaling is legitimate since neither interior can be H.
If both coefficients are negative exchange A,B and D,E and
reverse H. Now take

    X = C,   Y = B,   Z = A,   U = E,   V = D.

In type 17 we again have D = A + d₀ H. Take H such that
d₀ > 0, and call the blocker among B,C with W_X·A < 0
by the name X. This is possible since W_X·A = −W_A·X.
Take Y = A, Z the remaining blocker, U = D, V = E.

Thus in both cases, with W = W_X,

    Y = −p X − a W,      Z = −r X + c W,       U = Y + d H,

where p,r,a,c,d are positive. Define b,q by

    b = W_Z·Y = pc + ar,        q = −Z·Y = ac − pr.

In particular b,q > 0, a²+p² = c²+r² = b²+q² = 1,
c = pb + aq and bc − qr = p.

## 2. A two-star test

In both cases XUV holds. Since V is nonorthogonal to X
and different from it, rescale V to get

    V = λ X + W + (a/d) H.

In type 10 the planar part is proportional to Z, giving
λ = −r/c. In type 17 we also have ZUV, whence

    b(−cλ − r) + a = 0,     λ = (a−br)/(bc) = q/b.

We prove the stronger interval assertion that the same
two stars work for every

    −r/c ≤ λ ≤ q/b.                                           (1)

Drop X and U and keep Y,Z,V,f_X. This prescription is
independent and hits all bases outside the two stars. Put

    K = −a W + d H,   L = d W + a H,   g² = a²+d²,   h² = 1+d².

The common normal is L. Use transverse units K/g at X and
(g² X + p K)/(gh) at U. Their inner product is p/h.
Write α and β for the ratios of transverse to common
coordinates in the two planes, using L/g as common unit.
For example α(P) = (K·P)/(L·P). The projections give

| P | α | hβ |
|:---|---:|---:|
| Y | −a/d | dp/a |
| Z | −a/d | −ab/(dc) − dr/c |
| V | 0 | dλ |
| f_X | t = (dℓ_X−a)/(d+aℓ_X) | pt |

Here −a/d < t < d/a. Thus any product within the first
column exceeds −1. Furthermore all entries in the second
column and all p times the first column lie in

    [−ab/(dc) − dr/c,   max(dp/a, dq/b)].

Indeed b = pc + ar > pc and (1) holds. The magnitude of
the left endpoint times the two possible right endpoints
is respectively

    pb/c + d² pr/(ac) < 1+d²,
    qa/c + d² qr/(bc) < 1+d².

These are strict by c = pb + aq, ac − pr = q and
bc − qr = p.

Consequently any product within either unscaled column
exceeds −1, and any cross product times p/h also exceeds
−1. By [064s §3](064s-widening-all-sectors.md) these
inequalities suffice. In each plane take the slope interval
spanned by zero, the projected prescriptions and those from
the other plane multiplied by p/h. Both intervals have width
strictly below 90°, and projecting twice moves slopes toward
zero. Widening fills both stars and gives the contradiction.
