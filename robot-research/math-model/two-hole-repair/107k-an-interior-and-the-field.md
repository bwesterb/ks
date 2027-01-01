# When an interior removes the last square root

Let X be a ray-critical uncolourable family of at most 31 distinct
real rays in dimension three, with every perpendicular pair and
geometric basis imposed. Take an independent set S meeting all
bases except F. For this note assume that S **generates** X by
common perpendiculars. In F coordinates let h count the members
of S with three nonzero coordinates. Call these interiors. Each
other member of S blocks one axis by being perpendicular to it.

Write K for the field of squared cosines of X and L for the
corresponding field within S.

**Theorem.** Suppose h is positive. Then **K = L** unless all
the following hold.

* There are exactly two blockers per axis, and 2 ≤ h ≤ 4.
* In just one coordinate plane the two blockers have the same
  sign for the product of their two nonzero coordinates.
* In suitable orthonormal coordinates S consists of the six
  blockers and a subset of the four interiors described in §2.

This is a hand argument given the field results of
[064i](../island-skeleton/064i-one-square-root.md). In particular
**one interior suffices for exact recovery when |S| ≤ 7**.
Together with [107j](107j-seven-at-thirteen.md) this gives exact
recovery for every seven-ray class at thirteen flat bases on 29
rays whenever it generates. By
[107i](107i-two-generating-classes.md) this includes any such class
whose missed basis has a shared axis. For arbitrary |S| the proof
leaves two possible losses, the case h = 0 and the special forms
here. It does not show either occurs.

## 1. Two placements

Suppose K differs from L. It is a real quadratic extension of L
by 064i. The other embedding gives a real placement of the same
labelled graph by [049d](../fields/049d-real-embeddings-and-one-generator.md).
Use F as the axes in each placement. Every axis has at least two
blockers, by 064i and the possibility of adding an unblocked
axis. Write the blockers as

    A(a) = (0,1,a),      B(b) = (b,0,1),      C(c) = (1,c,0).

All slopes are nonzero. We first suppose every blocker's squared
coordinates after unit normalisation are unchanged between the
placements. Section 3 treats the other possibility.

The relative signs of slopes in each plane are fixed, by the
squared cosines within that plane. By reflecting coordinates in
the second placement we can therefore keep A and B identical.
Either C stays fixed too or all its slopes change sign. Some
unit interior t must change to a different projective ray T.
Indeed if they all stayed fixed, any one of them would rule
out the change of C signs by its squared cosines with C. Then
the placements agree on S, hence on X by generation.

Put U = t−T and V = t+T. These are nonzero and perpendicular.
Each A blocker is perpendicular to U or V since its two squared
cosines with the two versions of t agree. The same holds for
B blockers. Two A blockers cannot be perpendicular to U. Then
U would be on axis 1, V would have first coordinate zero and
third coordinate twice that of t, and no B blocker could be
perpendicular to either. The other cases follow by exchanging
U,V or by the same reasoning with B. Thus there are exactly
two A blockers and two B blockers. Each of U,V is perpendicular
to one of each. In particular every coordinate of U,V is nonzero.

If C signs are unchanged, each C blocker similarly satisfies
one of the equations

    U₁ + c U₂ = 0,       V₁ + c V₂ = 0.

If C signs are changed, the alternatives are

    U₁ + c V₂ = 0,       V₁ + c U₂ = 0.

Thus there are exactly two C blockers. Writing α,β,γ for
the products of the two slopes in each plane gives

    α = U₂V₂/(U₃V₃),     β = U₃V₃/(U₁V₁),    γ = U₁V₁/(U₂V₂).

Since U and V are perpendicular, just one product is positive.
We have

    αβγ = 1,      1 + β + αβ = 0.                              (1)

## 2. At most four interiors

Suppose first that all three planes kept their signs. The
partition of the six blockers into those perpendicular to U
and those perpendicular to V is unique up to interchange.
Indeed, writing a,b,c for the slopes in the first part and
a′,b′,c′ for the others, we have

    abc = a′b′c′ = −1

by solving for the common perpendicular in each part. In a
second partition keep a fixed. Changing just b or c cannot
work. Changing both requires bc = b′c′, so 1/a² = βγ = 1/α,
contradicting a ≠ a′.

It follows that every interior that changes lies in span(U,V).
Every interior that stays fixed is perpendicular to U or V by
comparison of its squared cosines with t and T. Therefore S
lies in the three coordinate planes of the frame with axes
U,V and their common perpendicular. No axis of that frame is
in S, by independence with the blockers or with t. The
closed-octant argument of [064i §2](../island-skeleton/064i-one-square-root.md)
forces this frame to be F. This is impossible since U has all
coordinates nonzero in F.

Thus the product of the three sign changes is negative. Permute
axes to have α positive and reflect coordinates so that both A
slopes are positive, with **only C changing signs** in the second
placement. This is possible since reflecting one coordinate
reverses signs in two planes. Equations (1) still apply to this
choice by §1.

Every interior changes, by its squared cosines with C. Write the
two A slopes as a < a′. For each interior choose the sign of T
so that U is perpendicular to A(a). For some choice of b from
the B pair and c from the C pair,

    U = λ(1,ab,−b),       V = μ(1,a′b′,−b′),       μ = −abc λ.

Indeed the last equation uses the C blocker with V₁ + c U₂ = 0.
Thus the possible interiors are the four projective rays

    (1,ab,−b) − abc (1,a′b′,−b′).                               (2)

If there were just one interior, both t₂t₃ and T₂T₃ would be
positive by [064p §1](../island-skeleton/064p-blockers-by-octants.md)
in the two placements, since both A slopes are positive.
But their sum is (U₂U₃ + V₂V₃)/2, strictly negative. This proves
all claims in the case of unchanged squared blocker coordinates.

## 3. If a squared coordinate changes

If two A blockers had different absolute slopes, let Y,Z and
Y′,Z′ be the squares of their last two unit coordinates. The
ratios Y/Y′ and Z/Z′ belong to L by taking ratios of squared
cosines against any C and any B respectively. These ratios
differ, so Y+Z = Y′+Z′ = 1 determines all four squares over L.
The squared cosines between planes then recover every squared
blocker coordinate. This would give §1. The same argument applies
in each plane.

Thus each plane contains exactly two blockers of equal absolute
slope and opposite sign. Let p,q,r be the squared third coordinate
for A, first for B and second for C, all normalised. The three
within-pair squared cosines are (1−2p)² and its analogues.
Each parameter is therefore unchanged or replaced by its
complement. The cross squared cosines

    p(1−q),      q(1−r),      r(1−p)

are fixed. Hence if one changes all three change and p = q = r.
After permuting axes the blockers are

    (0,1,±z),      (±z,0,1),      (1,±z,0),       0 < z < 1,

with p = z²/(1+z²). Equality z = 1 would violate independence.
Put s = z/(1+z²). For a unit interior t, differences between
its squared cosines with the two members of each pair give

    s t₂t₃,       s t₃t₁,       s t₁t₂       in L.

Products of two divided by the third give s tᵢ² in L. Summing
gives s in L, hence all tᵢ² in L. The average of the two squared
cosines with the A blockers gives (1−p)t₂² + p t₃² in L. Since
p changes to 1−p this forces t₂² = t₃², and similarly for the
other pair. Every interior is a **body diagonal** with entries
±1 up to scale. Also z = p/s belongs to K and changes to 1/z.

## 4. The body diagonals need too many rays

Select the first axis and drop its two blockers A. The bases
still needing a choice are the sides through A, each with a
pair of interior leaves. The projection argument of
[064k §2](../island-skeleton/064k-signs-after-any-deletion.md)
gives a chain of j+1 such pairs alternating between the two
blockers. A retained choice u blocks the first leaf, so the
other leaf is the projection of u onto the first blocker's
plane. Each successive contact projects that choice to the
next plane and the last projection is perpendicular to a
retained choice v.

For the planes perpendicular to A(±z) take transverse unit
vectors w± = (0,∓z,1)/√(1+z²). The first coordinate is preserved
and the transverse component multiplied at each step by

    d = (1−z²)/(1+z²).

With H(u) = (u·w)/u₁ using the transverse direction at its
end of the chain, the final perpendicularity is

    1 + H(u) H(v) dʲ = 0.                                         (3)

This identity is rational in z since the two square roots cancel.
It holds also at 1/z with the same signed choices of blockers
and body diagonals. For B and C choices the product
|H(z)H(1/z)| is z/(1+z²) < 1/2. For a body diagonal it is
(1±z)²/(1+z²) < 2. Multiplying the two identities (3) shows
both ends must be body diagonals.

Each end now has absolute H equal to (1±z)/√(1+z²). A low
value is impossible since even its product with a high value
is d < 1. Both therefore have the high value H₀ = (1+z)/√(1+z²).
Its signed value stays unchanged at 1/z while d changes sign,
so j is even. Also j is positive since H₀² > 1. Thus

    H₀² dʲ = 1,       j ≥ 2,       z < 1/2.

Indeed for z ≥ 1/2 we would have d ≤ 3/5 and H₀² ≤ 2.
The end planes agree and the high values have opposite signs.
Consequently the two diagonals differ projectively in coordinate
1. Doing this at each axis gives three different diagonal pairs,
so at least three body diagonals are present.

The chain at the first axis uses at least six distinct interior
leaves. In coordinates relative to the axis and w their ratios
of transverse to axial components are the numbers εH₀ dᵏ with
one fixed sign ε, and their negative reciprocals, for 0 ≤ k ≤ j.
These are distinct. In ordinary coordinates they have form

    (1,±z t,t),       1/(1+z) ≤ |t| ≤ (1+z)/(1+z²).

No such leaf can be perpendicular to B or C, which would require
|t| = z or 1/z². Hence the chains for different axes give at
least eighteen distinct leaves. Together with three axes, six
blockers and at least three body diagonals this uses at least
thirty rays.

No body diagonal can occur in a basis on these rays. Indeed take
it positive by reflections. Its only possible neighbours are
leaves. The bound on |t| excludes 1/(1−z), so perpendicularity
requires |t| = 1/(1+z). All possible neighbours are therefore
cyclic shifts of

    (1,−z/(1+z),−1/(1+z)),

no two of which are perpendicular. Each body diagonal needs
another neighbour in a basis by criticality. At most one further
ray is available, and no single ray can be perpendicular to three
different body diagonals since they span. This contradiction
finishes the proof.
