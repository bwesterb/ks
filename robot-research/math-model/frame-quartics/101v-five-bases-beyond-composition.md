# Five bases beyond the composition bound

**Construction.** Two real rays A,B in dimension three can be
incompatible with five required bases at an overlap p satisfying

    0.6324980358 < p < 0.6324980361.

Here incompatibility means that no independent set containing
both rays meets all five bases. In particular p > √(2/5).
The two-pair composition of
[027i §3](../zero-arcs/027i-composing-pair-obstructions.md#3-exact-optima-with-leaves-through-four)
has optimum 4√2/9 = 0.628539… at this budget. Thus deriving a
five-base bound solely by that tree argument would miss genuine
obstructions. The example uses pattern 11 of
[027g](../zero-arcs/027g-five-contexts.md), with sources A,A,B,A,B.

The example has **17 distinct rays, exactly five geometric bases,
and 12 additional perpendicular pairs**. Every base and every
additional pair is necessary for the obstruction. Both terminals
can separately have value one. Their state counts are given in §4.

The [sharp five-base maximum](101w-sharp-five-base-overlap.md)
is 0.644579640580586… and uses a forced list of causes.

## 1. Two pairs and three blocked triples

For three unit vectors a,b,h with positive pair products use

    T(a,b,h) = (a·b)² + (a·h)² + (b·h)² + 2(a·b)(a·h)(b·h).

When T = 1 there is an orthogonal triple blocked by the three,
one slot perpendicular to each. In fact let z be the unit
bisector of the projections of a,b onto the plane perpendicular
to h, normalising each projection before taking the bisector.
From T = 1,

    √((1−(a·h)²)(1−(b·h)²)) = a·b + (a·h)(b·h).

Thus (a·z)(b·z) = a·b, as in the symmetric test of
[101t §2](101t-four-bases-and-a-prescribed-arc.md#2-tools-for-the-weak-inequality).
Take z and the projections of b,a onto the plane perpendicular
to z. These two projections are nonzero and perpendicular.
They give the slots blocked by a,b respectively.

Start with an orthonormal frame e,f,n. We want four further
unit vectors x,y,A,B with e perpendicular to x and f perpendicular
to y, and A in both planes spanned by the pairs e,x and f,y.

Require the bases completing those two pairs. Selecting A means
that both pairs need to be hit. As e is perpendicular to f, the
possibilities are e,y or f,x or x,y. Add three more bases using

    T(e,y,B) = T(f,x,A) = T(x,y,B) = 1.                         (1)

Selecting both A,B makes all three possibilities impossible.

## 2. Simultaneous equalities

Use the constants

    r = 0.468,     s = √(1−r²),
    c = 2r/(1+r²),      d = (1−r²)/(1+r²),     w = √(1−s²d²).

In particular c²+d² = 1. Put

    x = r f + s n,      y = c e + d n,      q = d e − c n,
    A = (2r e + s x)/√(1+3r²).

The numerator of A is also (1+r²)y + rs f, so both plane
conditions hold. We have T(f,x,A) = r² + s² = 1.

Let t be a root between 0.5867953150 and 0.5867953151 of

    (w+sc−2st)² − 4r²ct(1−ct) = 0.                             (2)

The sign of w+sc−2st is positive throughout this interval.
In the frame y,q,f put

    B₀ = dt y + (1−2ct)q + 2√(ct(1−ct)) f,
    B = B₀/√(1+d²t²).

Then

    y·B₀ = dt,      e·B₀ = d−c dt,     x·B₀ = w−sd dt.

For the last equality substitute 2r√(ct(1−ct)) = w+sc−2st
from (2). All three products are positive. Now for i equal
to e or x we have

    i·B₀ = √(1−(i·y)²) − (i·y)(y·B₀).

Squaring after moving the last term to the left gives
T(i,y,B) = 1, proving (1).

## 3. Overlap and a range of examples

The overlap is

    p = (2rd(1−ct)+s(w−sd²t))/√((1+3r²)(1+d²t²)).

For rational checks put s and w between the numbers
0.883728465084 and 0.824290807988 respectively and those
numbers plus 10⁻¹², by squaring. Substitution bounds the
left side of (2) above 8·10⁻¹¹ at the lower t endpoint and
below −8·10⁻¹¹ at the upper one. With t in this interval,
the displayed formula gives

    0.40005376539 < p² < 0.40005376550,

proving the bracket at the start.

In fact every overlap between zero and p is attainable with
five required triples. To see the small extension beyond 027i,
let z = s f − r n. Thus z is normal to A,e,x and z·y = −rd.
We have B·z > 0.6. For example B·e is between 0.32 and 0.34,
B·x between 0.56 and 0.59, and B·y between 0.34 and 0.36.
The last product is below c(B·e)+sd(B·x), giving the sign
of B·z. The size follows from the first two products.

Replace B by the direction of B+λz for 0 ≤ λ ≤ 0.1. All three
products against e,x,y decrease and remain positive. Hence
T(e,y,B) and T(x,y,B) are now at most one. A blocked triple
still exists in each case. By the symmetric test the maximum of
(a·z′)(b·z′) on unit z′ perpendicular to h is at least a·b,
and its minimum is nonpositive. Take a direction attaining
a·b and complete the triple as in §1. The overlap varies
continuously from p down to at most p/√1.13 < 4√2/9. Use
[027i §1](../zero-arcs/027i-composing-pair-obstructions.md#1-adding-angles)
for the remaining range.

## 4. Geometric checks at the original example

Run `python3 -B check_arc_five.py` with assertions enabled in
this directory. The [checker](check_arc_five.py) uses closed
rational intervals, rounding only square roots with integer
square roots at scale 10¹⁸. Index A,B by 0,1 and the others
by the following five triples in order.

* e, x, e × x
* f, y, f × y
* The three triples of (1) in order, within each using z
  followed by the normalised projections of b,a as in §1.

Every required zero dot product is proved in §§1–2. The checker
verifies that all other absolute dot products exceed 0.082,
and all between different indices are below 0.977. Listing all
triangles gives exactly those five bases. Enumerating one ray
per base, with just the indicated terminals also selected, gives

| State AB | 00 | 10 | 01 | 11 |
|---|---:|---:|---:|---:|
| Count | 103 | 6 | 35 | 0 |

Deleting any one additional perpendicular constraint or dropping
any one required triple admits state 11, by the same enumeration.
In particular deleting any single internal ray suffices, since
it occurs in exactly one triple.
