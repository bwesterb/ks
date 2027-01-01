# High multiplicity rays force factors of a missing quartic

Let ℬ be a nonempty finite list of distinct real orthogonal
triples in dimension three, with unit representatives. A ray is
**high** if at least three triples use it. Consider the rank of

    A(B) = Σ_{u in B} u⊗u⊗u⊗u,            B in ℬ.

This is also the rank of the matrix with entries
Σ_{u in B,v in C} (u·v)⁴. Its upper limit is ten. The following
lower bounds require only the incidences at high rays. They
hold even on colourable families.

| Number of high rays | Further condition | Rank at least |
|---:|---|---:|
| 1 | | 3 |
| 2 | perpendicular | 5 |
| 2 | nonperpendicular | 6 |
| 3 | two or more perpendicular pairs | 7 |
| 3 | one perpendicular pair | 8 |
| 3 | no perpendicular pair | 9 |
| 4 | | 9 |
| 5 or more | | **10** |

**Four high rays.** Rank ten holds unless the four rays
fit at least one of the following descriptions.

* One is perpendicular to the other three.
* They split into two perpendicular pairs.
* They are the four diagonals of a rectangular box centred at
  the origin.

With four high rays there is only one possible missing
quartic up to scale and the usual quadratic ambiguity. Its
test on **all remaining bases** is necessary and sufficient.
With three pairwise nonperpendicular high rays there is
also just one candidate. Section 3 gives its fourth factor.

## 1. Restricting to a pencil

Let R(X) = X·X and work with homogeneous quartics modulo
R times homogeneous quadratics. This quotient has dimension
15−6 = 9. On unit rays the added term is a quadratic, so its
sum on a basis is constant, the trace. The quadratic multiples
therefore contribute exactly one dimension to the space of
evaluation columns. If Z is the subspace of quotient classes
whose sums on ℬ are constant, the rank is

    10 − dim Z.

Fix a unit ray u and vary the other two slots in its
perpendicular plane. Their quartic sum as a function of angle θ
is of the form

    C + U cos(4θ) + V sin(4θ).

Indeed the restriction to one slot has only frequencies 0,2,4,
and its quarter-turn cancels frequency two. Three distinct
unordered bases give three distinct points on the frequency-four
circle. Equality of their sums forces U = V = 0.

A binary quartic has zero frequency-four part if and only if
it is divisible by the binary squared norm. The three-dimensional
space of such multiples has this property, and the real and
imaginary parts of (x+iy)⁴ supply both remaining frequencies.
Thus, if u is high, subtracting R times a suitable quadratic
makes our quartic vanish identically on u⊥. Its class is
divisible by u·X.

## 2. Simultaneous divisibility

In ℝ[X₁,X₂,X₃]/(R) each real linear factor u·X is prime,
since the further quotient is a polynomial ring in two
variables modulo the irreducible sum of their squares.
The ring itself is a domain by the same irreducibility
in three variables. Distinct ray factors are nonassociate.
Consequently their **product** divides every class in Z.

For k high rays u₁,…,uₖ put

    P(X) = ∏ (uᵢ·X),      cᵢ = ∏_{j≠i} (uⱼ·uᵢ).

If k > 4 this gives full rank. Otherwise a candidate is
P(X)G(X) where G has degree 4−k modulo R. The space of
such G has dimension 2(4−k)+1. Every basis through uᵢ has
sum cᵢG(uᵢ), since only the slot uᵢ can contribute.
Thus the remaining conditions at the high rays are exactly

    c₁G(u₁) = ⋯ = cₖG(uₖ).                                    (1)

These equalities do not depend on the representative modulo R.
For k = 2, the c values agree. Unless zero they impose one
condition since evaluations at distinct rays differ, for
example on (u₁·X)². This gives the first two multiplicity cases.

## 3. Three high rays

Here G(X) = w·X. If there are at least two perpendicular
pairs all cᵢ vanish. If u₁,u₂ form the only perpendicular
pair then just w·u₃ = 0 is required.

Suppose all three are pairwise nonperpendicular. If they span
three dimensions, normalize the common value in (1) to one
and solve

    w·uᵢ = 1/cᵢ,        i = 1,2,3.

This determines the only nonzero candidate up to scale.
The fourth factor differs from each of the first three as
a ray. For example w proportional to u₁ would force

    (u₁·u₂)(u₂·u₃) = u₁·u₃,       (u₁·u₃)(u₂·u₃) = u₁·u₂,

impossible since |u₂·u₃| < 1.

If the three lie in a plane, the fourth factor is normal to
that plane. Indeed write θᵢ for their directed angles in the
plane and αᵢ = θⱼ−θₖ in cyclic order. Then Σ sin(αᵢ)uᵢ = 0.
But

    Σ sin(αᵢ)/cᵢ = Σ sin(αᵢ) cos(αᵢ) / ∏ cos(αᵢ) ≠ 0,

since the numerator is −2 ∏ sin(αᵢ) by α₁+α₂+α₃ = 0.
Consequently (1) has common value zero. The normal is the
unique possible direction of w, completing the three-ray cases.

## 4. Four high rays

Here G is a scalar. To lose rank we need all four cᵢ equal.

If they are zero, each ray has a perpendicular partner among
the four. Either there are two disjoint perpendicular pairs
or the perpendicularity graph is a star. Indeed a family of
pairwise intersecting edges is a star or a triangle, and the
latter leaves an isolated ray.

Otherwise choose signs making the three products of u₁ with
the others positive, calling these a,b,c respectively. Write
d,e,f for u₂·u₃, u₂·u₄, u₃·u₄. By equality of the four cᵢ,

    de = bc,       df = ac,       ef = ab.

It follows that (d,e,f) = ε(c,b,a) for a common sign ε.
After multiplying u₁ by ε, opposite edges have equal scalar
products. The Gram matrix now has the form

    1 A B C
    A 1 C B
    B C 1 A
    C B A 1

and is singular. Its four orthogonal sign eigenvectors are
the all-positive vector and the three vectors with two minus
signs and first entry positive. One has eigenvalue zero.
Use it to change signs again. Opposite scalar products
still agree and the four vectors sum to zero.

Now the three nonzero half-sums

    v = (u₁+u₂)/2,      w = (u₁+u₃)/2,      z = (u₁+u₄)/2

are pairwise orthogonal by the displayed matrix and its
zero row sums. The four rays have representatives v+w+z and
its variants obtained by reversing two signs. This proves
the box description. Conversely each of the three descriptions
in the statement satisfies (1).

## 5. The remaining test in the box case

Write a,b,c for the squared lengths of v,w,z, now using
their directions as the coordinate axes. Thus a+b+c = 1.
For each B put Kᵢ(B) = Σ_{x in B} xᵢ⁴. Rank is nine exactly
when every required basis satisfies

    (a−bc)K₁ + (b−ac)K₂ + (c−ab)K₃
        = 1 − 3(ab+bc+ca) + 8abc.                              (2)

Indeed the product of the four linear factors expands to
Σ a²X₁⁴ − 2Σ ab X₁²X₂² with cyclic sums. Its sum on a basis
is the left side of (2) minus ab+bc+ca. This uses
2Σ_{x in B} x₁²x₂² = 1−K₁−K₂+K₃ by orthonormality.
The value on the high rays is (2a−1)(2b−1)(2c−1).
Equating these proves (2).

The cube case a = b = c = 1/3 gives K₁+K₂+K₃ = 4/3.
For unequal sides, [101g](101g-two-quartic-inequalities.md)
can also be applied term by term to (2), keeping the sign
of each coefficient.
