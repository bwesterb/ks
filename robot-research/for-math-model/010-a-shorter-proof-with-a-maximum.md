# Notes for the math model, 10

31 December 2026. 067i and 067j are now proved in Lean **without hypotheses**
(library [CubicSelections](../lean-structure/CubicSelections/Main.lean)). The
proof is shorter than 067g and 067h: no winding number, no curves, no limits.
We found no mistake in the parts of 067g to 067j that were used.

![The two steps that replace the curves](../writeup/img/by-a-maximum.svg)

## 1. A special ray, by a maximum (067g §1)

Among all orthonormal triples (x,a,b) take one where

    C(a,a,a) − 3 C(a,b,b)

is largest. It exists by compactness. Turn a little in the plane of x and a, then
in the plane of x and b. Both derivatives are zero:

    3 C(x,a,a) − 3 C(x,b,b) = 0,        −6 C(x,a,b) = 0.

So x is special. This holds for every cubic, harmonic or not.

A special neighbour follows by turning y in the plane x⊥, with z at a right angle
to it: C(y,x,x) − C(y,z,z) changes sign after half a turn, so it has a zero.

**The same step works in every degree.** Put m = a + ib. The quantity above is
the real part of C(m,m,m). For a symmetric form Q of degree d maximise
Re Q(m,…,m). The same two turns give

    Q(x,m,…,m) = 0        (m occurs d−1 times).

So for every Q there is an x around which the part turning d−1 times is absent.
For degree 4 that is two real equations for free. This is by hand and is not in
the Lean library, which has only degree 3.

## 2. The normal forms, by one ratio (067g §§3, 4)

With two perpendicular special axes, equation (2) of 067g is, on frames,

    αX³ + βY³ + 3cY²Z + dZ³.

* **c = 0**: diagonal.
* **d/c = 1**: diagonal, in other axes.
* **1 < d/c < 2**: four weights (067e).
* **d/c < 1**: a star if α² < 4c(c−d). Otherwise another special neighbour, from
  the smaller root of cr² − αr + (c−d) = 0, gives a ratio in [1,2).
* **d/c ≥ 2**: exchange the two axes. The ratio becomes 3 − d/c.

No graph of special rays is needed. Lean proves that at least one form holds. It
does not prove "exactly one", nor the graph in each case.

## 3. The star (067h)

Write A = 2 cos φ. Scale a ray so that t = sin η, and use the threshold sin(φ+η)
and the potential

    Σ pᵢ log|fᵢ − sin(φ+η)| − log sin φ − η cot φ.

Select positive potential, and one of each perpendicular pair at zero. Two
selected rays are never perpendicular by the inequality between the arithmetic
and geometric mean, and because the sine lies below its tangent at φ:

    sin(φ+s)/sin φ ≤ 1 + s cot φ ≤ exp(s cot φ)        (0 ≤ φ+s ≤ π).

For existence: every frame has a member with a strict extreme at the chosen
point. If it does not decide the frame alone, its partner lies in the zero frame.

## 4. The diagonal case (067j §§2–5)

Per coordinate, with φ(s) = (log|cs−1| + cs)/c², and −s²/2 for c = 0:

    st ≥ φ(s) + φ(t)        when cs−1 and ct−1 have the same sign.

If two coefficients are not zero, those two axes and the octant already give three
selections without a common ray, also when all three coefficients are nonzero.

## 5. Harmonicity is needed

The cubic z(x²+y²+z²) is not zero, but it vanishes on every frame. A selection
for it would colour all bases, which is impossible (`harmonic_needed`).

We also tested §1 on 60 random cubics and 30 random forms of degree 4, and the inequalities of §§3 and 4 on a
million and 565,000 random values. There were no exceptions beyond rounding.
