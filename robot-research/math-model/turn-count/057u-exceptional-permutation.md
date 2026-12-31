# A sharp ratio test for turns supplied by a pair of bases

**Theorem.** For a pair of real orthonormal bases in dimension
three let R be the orthogonal transition matrix. At a nonzero entry
write s for its modulus, t for the ratio of smaller to larger
modulus of the *other* two entries in its row, u for the analogous
column ratio and

    Y = s/(tu).

Take Y = ∞ if an entry in the same row or column is zero.
The following statements concern nonzero entries only.

1. If any Y < 1 then R has no zero. All entries with Y < 1
   lie on the **same permutation** of the rows and columns.
2. If Y = y < 1 then every other entry satisfies

       Y′ ≥ F(y),        F(y) = (1−y)²/(1+y).

   For any 0 < y ≤ 1/3 there are matrices attaining equality at
   both other entries of the permutation.
3. At most **one entry** has Y < 1/3.

This strengthens the zero-matrix-entry test in
[040c](040c-tangent-turns.md). Its use for Kochen–Specker
systems is a count of **all** turns with given end angles, even
when several turns use the same incidence. As an example, if
both end tangents are at least 1/√2, at most one turn with
0 < s < 1/6 can be supplied by a given pair of bases. Sections
3–4 give weighted formulas. The argument works with any number
of bases and arbitrary multiplicities.

## 1. The exceptional term in the determinant

At the chosen entry with Y < 1, use permutations and sign changes
to put it in position (0,0), make the first row and first column
positive, and put the larger of the other entries of each first.
Set r = √(1−s²), a = √(1+t²), b = √(1+u²). For ε = ±1
the two possible matrices are

    R = (   s             r/a              rt/a       )
        (  r/b      (εtu−s)/(ab)     (−st−εu)/(ab)   )
        ( ru/b     (−su−εt)/(ab)     (ε−stu)/(ab)    ).

Indeed in the last two coordinates use the orthonormal frames
((1,t),(−t,1))/a and ((1,u),(−u,1))/b in the domain and codomain.
In these frames the first two coordinates of the resulting 3 by 3
matrix give the block ((s,r),(r,−s)), and the last sign is ε.
Thus det R = −ε. Since s < tu ≤ 1 all nine entries are nonzero.

The signs in the lower block for ε = 1 are

    + −
    − +

and for ε = −1 all four signs reverse. For each sign pattern the
six terms in the determinant expansion have exactly one term
opposite in sign to det R. For ε = 1 this is the diagonal product.
For ε = −1 it is the term on (0,0),(1,2),(2,1). The claim follows
also by expanding the determinant of the sign matrix, which is
−4ε. The exceptional term contains the chosen entry in both cases.
Changing signs and permuting rows or columns preserves which term
has sign opposite to the determinant, tracking the entries through
the permutation. Applying this argument at every Y < 1 proves
part 1.

## 2. Two other entries

It remains to consider the other two positions of the exceptional
term. In forming Y′ we may replace either larger-to-smaller ratio
by its reciprocal to get a lower bound. For ε = 1 take in both
ratios the entry in the first column or first row as numerator.
Using s = ytu gives

    Y₁₁ ≥ |R₁₁ R₁₀ R₀₁ / (R₁₂ R₂₁)|
         = (1−y)(1−s²) / ((1+yt²)(1+yu²)),
    Y₂₂ ≥ |R₂₂ R₂₀ R₀₂ / (R₂₁ R₁₂)|
         = (1−stu)(1−s²) / ((1+yt²)(1+yu²)).

For ε = −1 we likewise obtain

    Y₁₂ ≥ |R₁₂ R₁₀ R₀₂ / (R₁₁ R₂₂)|
         = (1−yt²)(1−s²) / ((1+y)(1+stu)),
    Y₂₁ ≥ |R₂₁ R₂₀ R₀₁ / (R₂₂ R₁₁)|
         = (1−yu²)(1−s²) / ((1+y)(1+stu)).

In all four cases use s ≤ y and t,u ≤ 1 to get at least
(1−y)(1−y²)/(1+y)² = F(y). With t = u = 1, s = y and ε = 1,
the ratios in the first two inequalities are exact when
√(1−y²)/√2 ≥ (1+y)/2, equivalent to y ≤ 1/3. This proves part 2.
Part 3 follows immediately since F is strictly decreasing on
[0,1] and F(1/3) = 1/3. At the endpoint the three exceptional
entries can all have Y = 1/3.

## 3. Sharp weights and a geometric count

Let g be a nonnegative nonincreasing function, zero at Y ≥ 1.
Then the following conditions are **necessary and sufficient** for
the sum of g(Y) over the nonzero entries of *every* R to be ≤ 1.

    g(1/3) ≤ 1/3,
    g(y) + 2g(F(y)) ≤ 1        for 0 < y < 1/3.                (1)

Necessity uses the matrices with t = u = 1 from §2. For sufficiency
there are at most three contributing entries. Use either the first
condition or the second applied at the smallest Y, according as
the smallest is ≥ 1/3 or < 1/3.

The indicator of Y < 1/3 and the functions (1−2Y)₊ and (1−Y)₊/2
all work. For the latter two substitute y + 2F(y) ≥ 1 for
0 ≤ y ≤ 1/3. To attain equality throughout (1) choose any
0 ≤ θ < 1/3 and use

    g(y) = 1−2(y−θ)₊/(1−3θ)               for y ≤ 1/3,
           (ψ(y)−θ)₊/(1−3θ)               for 1/3 ≤ y ≤ 1,
           0                               for y ≥ 1,

where ψ(y) = 1 + y/2 − √(y²+8y)/2 is the inverse of F on [0,1].

Take T distinct listed bases of real rays in dimension three.
Call a pair of bases missing if the two bases are disjoint and no
ray of one is perpendicular to a ray of the other. Write U for
the number of missing pairs. Count paths y–x–z of three distinct
rays with x perpendicular to both ends, y and z nonorthogonal, and
a listed base at each end avoiding x. Each path is counted once up
to reversal. These are turns in the sense of
[040](040-turns-between-bases.md) with the end bases specified
below. No condition on the bases at x is needed.

At y choose a listed base B through y avoiding x so that the angle
from x to the nearer mate of y in B is maximised. At z likewise
choose C. These bases are distinct. Put u and t equal to the
tangents of the corresponding maximal angles at y and z. Both
are in (0,1]. For s = |y·z|,

    Σ_turns g(s/(tu)) ≤ U.                                    (2)

Indeed put B on the rows and C on the columns. The projections of
x and z on the mate plane at y are perpendicular, so they have
identical ratios of smaller to larger absolute component in
that plane. This gives exactly the column ratio u at the entry
y·z. The other end gives the row ratio t. Thus each contributing
turn is supplied by a missing pair. Distinct turns supplied by the
same pair use distinct entries since y and z determine their common
normal x. Applying (1) per pair proves (2). We may also choose
arbitrary supplying bases, since the argument uses only the actual
ratios for those bases. Maximisation gives the largest left side
of (2).

## 4. Including the harmonic cost

For example use J(R) = (35 Σ Rᵢⱼ⁴−63)/8 and D = J(I) = 21/4.
More generally take a nonnegative linear combination of
Σᵢⱼ Pₗ(Rᵢⱼ) for even Legendre degrees l. Then J ≤ D and the sum
of J over all ordered pairs, including the diagonal, is nonnegative
by the addition formula as in
[036](../frame-average/036-ten-bases-always-colour.md). For each turn
with s < tu use the two matrices R₊,R₋ of §1 at its s,t,u to
define J* = max(J(R₊),J(R₋)). For any Z ≥ D,

    Σ_turns g(Y)(Z−J*) ≤ ZU + TD/2 + Σ_other pairs J.            (3)

Here the sum on the right includes each unordered pair of distinct
bases that share a ray or have a contact. For the left side use
only turns with Y < 1. In fact J* is at least J of the supplying
pair, so the charge to any missing pair is at most Z−J. Sum this
inequality and use the nonnegative ordered sum to obtain (3).

There is also a version that uses all three moduli on the
exceptional term directly. Assign nonnegative weights wᵢⱼ(R)
supported on entries with Y < 1, using any rule invariant under
sign changes and equivariant under row and column permutations
and transposition. Divide each weight by the sum of the nine,
using zero if all weights vanish. Denote the results by pᵢⱼ.
In (3) one may replace the entire summand by

    min over ε = ±1 of p₀₀(Rε) (Z−J(Rε)).                        (4)

The actual supplying pair gives one of these two values when its
supply entry is moved to (0,0). Its total charge is again at most
Z−J. For example take w = (1−2s)₊ on Y < 1. Only two possible
competitors in either matrix need to be evaluated, as specified
in §1. Unlike (1), this permits comparing s directly with the
other two moduli in its matrix.
