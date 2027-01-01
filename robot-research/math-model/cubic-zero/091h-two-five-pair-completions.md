# Two ways to close the same five-pair configuration

The exceptional rows of [091e](091e-eighteen-active-rays.md)
and [091g](091g-ten-contexts-through-eighteen.md) have a common
explanation. Nine contexts force four active rays to one
when X is selected. Three of these rays admit **exactly two**
orthogonal triples of perpendicular contacts. Each triple
closes the contradiction. One reuses an existing ray. Both
configurations are rigid and need coordinate fields of degree
divisible by four.

## 1. Four simultaneous implications

Take active rays 0 through 14 and prescribe X at one. Use
five specified pairs whose planes contain X, with horizontal
normals H₀ through H₄ completing them. The constraints are

    pairs      01    23    45    67    89
    triples    (0,2,10)   (1,4,11)   (3,13,14)   (5,10,12)
    extra      (1,6)   (2,8)   (4,9)   (6,8)
               (7,12)   (7,13)   (9,14).

As X excludes the normals, choose one slot per pair.
If 1 is selected, then 5 and 7 are selected. Thus 0,10,13
are excluded and 2 is selected. This excludes 3, so 14 is
selected, excluding 9. But 2 excludes 8 too.

Thus 0 is selected, forcing 3 and excluding 10. If 4 is
selected, then 5 is excluded. This forces 12, hence 6, hence
9, contradicting 4. Thus 5 is selected and so is 11.

Precisely three assignments remain. All select **0,3,5,11**.
The two further selections are (6,9), (7,8) or (7,9). By
091e §2 the geometry already forces the additional basis
(4,9,14). Requiring this basis also forces **9**, leaving
just two assignments.

## 2. Two orthogonal triples

Add one basis (P,Q,R) where

    P ⟂ 3,    Q ⟂ 5,    R ⟂ 11.

This immediately forbids X at one. For a realisation of the
first nine contexts assume distinct rays, including X and
the specified normals. Use the coordinates determined by
091e §2. With s = √3, v = 1+s, c = 1/(2v), the axes 0,2,10
give X = (1,1,1), metric (1,1/2,c), and

    3 = (1,0,1),      5 = (1,v,0),      11 = (−v/2,−1,v).

Thus P = (−c,t,1) unless P = 2. The latter is impossible.
Indeed resolving the scalar product of 5 and 11 in the new
basis requires

    (5·11) ‖P‖² = (5·P)(11·P),                                   (1)

which would give −v/2 = −v/4 at P = 2. Also P cannot be 5
because 5 is nonorthogonal to 3. So Q is the unique common
normal of P and 5, then R the common normal of P and Q.
Conversely (1) ensures R is perpendicular to 11, since 5 has
nonzero component along R. Expanding (1) gives

    v t² + (2c + 3v/2)t + 2−c = 0.

Its roots are −s/2 and s−5/2. For the first root P = 13 and
we obtain (13,15,16) of 091e. The second gives three new rays
(15,16,17) as in 091g §5. In both cases the five completed
pairs and all contacts with X are imposed. The first case
adds just (4,14) and (15,H₀) beyond the displayed requirements.
The second case adds just (4,14). Both have 46 perpendicular
pairs and eleven geometric bases.

A related **unique selection** occurs in the first case.
Delete ray 14, losing two bases. If X is selected, the
argument from 0 to 3,5,11 still applies, contradicting the
last basis. Thus 1 is selected. The first paragraph of §1
now forces 2,5,7 and 9, and the final basis forces 16.
Consequently these 22 rays with nine bases have exactly one
colouring selecting X, with ones

    X, 1, 2, 5, 7, 9, 16.

### When is a triple of contacts unique?

Here is a general test relating this construction to the
matching lemma of 091g §2. Let a,b,c be unit representatives
of three distinct, pairwise nonorthogonal rays. Write

    x = a·b,       y = a·c,       z = b·c,
    D = 1−x²−y²−z²−2xyz.

The number of ordered orthogonal ray triples P,Q,R perpendicular
to a,b,c respectively is **zero, one or two** according as D is
negative, zero or positive. In the one-triple case there is a ray
whose projections onto P⊥, Q⊥, R⊥ are a,b,c respectively.

Indeed use (1) with b,c, as in the quadratic of
[056bp26 §3](../base-types/056bp26-five-by-adaptive-colours.md).
For unit P in a⊥ the product (b·P)(c·P) ranges over

    (z−xy ± √((1−x²)(1−y²))) / 2

and the interval between these endpoints, by the cosine
product identity in this plane. Each interior value occurs
at two projective points, each endpoint at one. Thus compare
(z+xy)² with (1−x²)(1−y²). This also gives sufficiency of
[056bp28 §3](../base-types/056bp28-prescribe-after-two.md).
Indeed if xyz is negative, D is strictly positive by the
Gram determinant.

For uniqueness write a,b,c in the solution frame as
(0,u,v), (w,0,t), (j,k,0). All six entries are nonzero and

    D = (utj − vwk)².

At equality the required pole has coordinates (w/t,u/v,1).
Conversely such a pole gives uniqueness by 091g §2.

When there are two solutions their frames are disjoint.
Indeed a common corresponding slot would determine the
whole solution. A common slot in different positions,
say P = Q′, would force b along R since it is perpendicular
to both P and Q, contrary to b·c ≠ 0. No slot in one frame
is perpendicular to a slot in a different position in the
other. For instance P ⟂ Q′ would force Q′ to be the common
normal of P,b and hence Q′ = Q. The product identity gives
the absolute overlap of the two first slots as

    |P·P′| = |z+xy| / √((1−x²)(1−y²)).

Thus at most one corresponding slot pair can be perpendicular,
since z = −xy and y = −xz would imply x² = 1. For positive
xyz there are no perpendicular pairs between the frames.
This applies to the two solutions in §2.

## 3. All fields of placement

For either configuration including X, a real field L admits
a homogeneous Cartesian placement **if and only if**

    K = ℚ(√3) ⊆ L,             v = B² + 2A²     for A,B ∈ L.

Indeed the displayed diagonal coordinates and normal operations
are over K. The squared cosine of 0,5 equals 1/(v+2), so
squared cosines generate precisely K.

Given any placement over L, express a representative of X over
the basis 0,2,10. Rescale those three vectors by the resulting
coordinates in L, so they sum to X. Their squared lengths are
then d, d/2, d/(2v) by rigidity. Their determinant squared is
d³/(4v), so d/v is a square in L. Rescale over L to give lengths
squared v, v/2, 1/2. A reflection over L can send the third
vector to (1/2,1/2,0), using the difference as normal unless
the vectors agree. The first now has form (A,−A,B), giving
the stated condition. Conversely use those first and third
vectors and their cross product as the second vector. This
realises the required metric up to scale.

The conjugate 1−√3 is negative, so K fails. Every number
field of placement has degree divisible by four. Indeed a
real embedding of K extends to a real embedding of any
odd-degree finite extension, by adjoining generators in turn
and using a real root at each odd-degree step. Apply this to
the negative conjugate. Both quartics K(√v) and K(√(v/2))
work, and they differ since 2 is a nonsquare in K. Their
intersection is K. There is no least real field of placement
under inclusion.

## 4. Types and further horizontals

Delete X and encode selection of Hᵢ by 2ⁱ. Here retained
means the ten displayed bases with the extra edges explicitly
required in §§1–2. Listed uses the same bases with every
perpendicular pair. Geometric additionally imposes (4,9,14).

| Case | Constraints | Colourings | Missing masks |
|:---|:---|---:|:---|
| First | Retained | 121 | 0 |
| First | Listed | 81 | 0, 3 |
| First | Geometric | 53 | 0, 3, 20, 21, 23, 29, 31 |
| Second | Retained | 198 | 0 |
| Second | Listed | 168 | 0, 3 |
| Second | Geometric | 120 | 0, 3, 20 |

The original ten bases are necessary to exclude mask zero
in every row. Before the new basis of §2 the corresponding
counts for the common configuration are 108, 98 and 64,
with missing mask sets empty, {3} and {3,20} respectively.

**Every geometric colouring extends after adding X and
arbitrary further horizontal rays.** Give X zero. For any
active ray i let hᵢ be its perpendicular in X⊥. None of these
hᵢ are mutually perpendicular. In the second case the only
coincidences are those of each specified pair. In the first
case additionally h₁₅ = H₀ and h₁₁ = h₁₆. Thus only the
first case can give a new basis on two active rays. If the
common normal of 11 and 16 is added, select it exactly when
both are zero. Every other new horizontal with an active
neighbour gets zero. Each horizontal requiring a complementary
value at a perpendicular mate now has such a mate with no
active neighbour. Give the complementary value if present.
The remaining perpendicular pairs are disjoint and can be
coloured independently.

Run [five_pairs.py](five_pairs.py) with assertions enabled.
It uses exact arithmetic in ℤ[√3] for both labelled graphs,
including all tests of perpendicularity, coincidence and
horizontal directions. The masks come from exhaustive selection
of one compatible ray per unmet basis.

    python3 -B five_pairs.py
