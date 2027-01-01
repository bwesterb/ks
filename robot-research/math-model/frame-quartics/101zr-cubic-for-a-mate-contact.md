# A cubic for a contact with a mate

Use the real level bases of [101zq](101zq-two-mate-contacts-fix-the-heights.md).
The unit normal e to the three leaves has positive coordinates
a,b,c in a completely blocked basis h₁,h₂,h₃. Write A,B,C for
their squares, so A+B+C = 1. Put mᵢ = hᵢ−aᵢe and consider

    H₁ˢ = m₁ + s a e,       W₁ˢ = m₁ − s (1−A)/a e,       s = ±1.

These are mates at the first leaf. Take **any** blocker of
label 2 other than e, written

    X = m₂ + t e.

The pair on X means an orthogonal basis (X,u,v) with neither
u nor v perpendicular to any leaf, avoiding the leaves
themselves, and level for the quartic of 101zq. A contact
means perpendicularity to u or v.

**Hand theorem.** Write L = 1−A, F = 1−2A and x = s t/b.
The pair exists and W₁ˢ touches it exactly when

    G(x) = LF(x−1) − B(x+1)[1 + 2L(x−1) + AL(x−1)²] = 0,          (1)
    x ≠ ±1.

The following counts are for one fixed sign s and fixed labels.

* If A > 1/2 there is **exactly one** such blocker, with t² < B.
* If A = 1/2 there is none.
* If A < 1/2 there is **exactly one with x < −1**. The only
  possible further blockers have x > 1. These require
  **C > A + 8B**, with sharp constant 8. There are at most
  two of them.

Thus contacts with H₁ and with W₁ require **opposite sides of
the threshold t² = B**. Indeed for H₁, equation (5) of
[101r](101r-reflected-endpoints.md) gives
t²−B = (2A−1)/(1−A). At t ≠ 0 at most one sign of W₁
can touch the pair, whereas a contact with H₁ always brings
one of each sign.

**Field consequence.** Put K = ℚ(A,B,C). When C ≤ A+8B
and a mate contact occurs, the field of squared cosines of
the whole local configuration is either K itself or a
**cubic extension with two nonreal conjugates** over the
given embedding of K. Both outcomes occur. In particular
a totally real number field containing the squared cosines
forces them all to lie in K. The local configuration here
consists of e, the blocked slots and their reflections, the
leaves, their fixed horizontals and mates, and X,u,v.
There is no hypothesis on order or uncolourability.

## 1. Derivation

Use d₁ = (0,−c,b), d₂ = (c,0,−a), d₃ = (−b,a,0)
for the unnormalised leaves. Put

    D = 1−B,       R = D+t²,
    l = d₂/√D,     n = (D e−t m₂)/√(DR).

These last two vectors are an orthonormal basis of X⊥.
For equally long u,v the level test of 101zq §1 is

    Q(u) = Q(v),       Q(y) = (d₁·y)(d₃·y).

Since Q(l) = acB/D > 0 and Q(n) = −act²/(DR) ≤ 0,
this determines one unordered orthogonal pair in X⊥.
Its unit members both have Q value

    (Q(l)+Q(n))/2 = ac(B−t²)/(2R).

Neither is horizontal or perpendicular to d₂ since neither
is l or n. Thus the pair is available exactly when t² ≠ B.
For all other t both members have all three leaf products
nonzero. They cannot be leaves, which are horizontal.

To impose a contact write u = z n + l and v = n − z l.
After multiplication by DR the test is

    ac(BR+t²)(1−z²) + 2bt√R (A−C)z = 0.

Write U = ABx−DL. Perpendicularity of u to W₁ˢ gives

    s U z = −ac√R.

Eliminating z gives, by expansion with C = 1−A−B,

    0 = (BR+t²)(U²−ACR) − 2BxR(A−C)U
      = BD² (x−1) G(x).

At U = 0 the middle expression is strictly negative. Thus
the elimination is reversible, proving (1).

## 2. Locating the real roots

At A = 1/2 we have G(x) = −B(x+1)³/4. Otherwise neither
excluded endpoint is a root. For z > 0 use

    G(−1−z) = ABL z³ − 2BLF z² − F[L+B(2+F)]z − 2LF.

When F < 0 this is positive. When F > 0 it has exactly
one positive root in z by the signs of its coefficients.

On −1 < x < 1 put u = (1−x)/(1+x) and w = B/L ∈ (0,1).
We have

    −(1+u)³ G(x)/(2L)
      = w + F(1−2w)u + F[2−(2+F)w]u² + F u³.

When F < 0 the leading and quadratic coefficients are
negative and the constant positive. Again there is exactly
one positive root in u. For F > 0 the expression is positive
at every u > 0. Indeed it is affine in w, with endpoint
values at 0 and 1 respectively

    F u(1+u)²,       F(1−u)²(1+u) + (1−F)(1+F u²).

On x = 1+z with z > 0 equation (1) requires

    LF/B = (1+2/z)(1+2Lz+ALz²)
         > 1 + 4L + 2/z + 2Lz
         ≥ 1 + 4L + 4√L > 9L.

This gives 1−2A > 9B, equivalently C > A+8B.
The constant is sharp. For 0 < A < 1/2 take

    B = LF/[3(1+2L+AL)],      C = 1−A−B.

This gives x = 2 as a root, and (C−A)/B tends to 8 as
A tends to zero from above. In fact there is another root
strictly between 1 and 2. The product on the right of the
last display for LF/B has derivative 2AF > 0 at z = 1
and tends to infinity at zero.

For F > 0 the middle-interval test gives G(0) < 0, so

    G(x)+G(−x) = 2G(0) − 2BL(2−A)x² < 0.

This precludes roots of both signs at the same absolute
value. For F < 0 uniqueness already gives the assertion.

## 3. The whole field from one squared cosine

The squared cosine of e and X is

    Bx² / (D+Bx²),

so adjoining it to K gives K(x²). This equals K(x). Indeed
a nontrivial quadratic extension from x² to x would give
the additional conjugate −x as a root of G, excluded in §2.

Use the orthogonal coordinate vectors a h₁, b h₂, c h₃.
Their Gram matrix is diagonal over K. In these coordinates
e and the H, m, W slots have representatives over K. For
example a W₁ˢ = a h₁ − (A+sL)e. Each leaf is obtained
by taking the common perpendicular of two such rays,
which is linear algebra over K. Further,

    b X = b h₂ + B(sx−1)e.

Thus X is defined over K(x), and u,v are obtained by taking
common perpendiculars, first of X and W₁ˢ and then of X
and u. The first two directions are distinct because their
horizontal projections lie on different lines. All the
squared cosines belong to K(x), proving equality of fields.

If C ≤ A+8B and there is a contact, (1) has only one real
root. Its degree over K cannot be two, since its quadratic
conjugate would be a second real root. At degree three
the remaining two roots are nonreal. This proves the
field assertion.

For A = B = C = 1/3 one gets

    G(x) = −(x+5)(2x²+1)/27,

so K suffices. For A = B = 1/4, C = 1/2 the polynomial is

    −64 G(x) = 3x³ + 21x² − 11x + 19.

The cubic has no root modulo 11. Its residues on 0 through
10 are 8, 10, 6, 3, 8, 6, 4, 9, 6, 2, 4. Hence it is
irreducible over ℚ and gives the cubic alternative. These
examples concern level pairs in the unrestricted geometry.
