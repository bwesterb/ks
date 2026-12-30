# A sharp inequality for turns through a ray

Take any family of distinct real rays in dimension three, with a
specified list of orthonormal bases among them. Two bases count
towards U if they are disjoint and there is **no** perpendicular
pair between them. The theorem below bounds a sum over **rays**
by U. It requires neither uncolourability nor a degree bound.

Consider a path y–x–z of two orthogonalities. Require that y and
z are distinct and nonorthogonal. Choose a base B containing y
and avoiding x, and similarly C for z. Their transition matrix
has an entry a = |y·z|. Its other two entries in that row have
squared values summing to 1−a². Write d for the absolute difference
of those squares divided by their sum. Define e in the same way
for the column. Then d and e are the absolute cosines of twice
the angles of x from the nearest mates in C and B respectively.

**Theorem.** For each such path, counted without orientation, choose
one pair of supplying bases B,C as above. Sum over any subset of
these paths. Then

    Σ (1/3 − 2a² − c(d²+e²))₊  ≤  U/3,               c = 209/400.

Here r₊ = max(0,r). The two constants 1/3 can be used together
with the slightly smaller optimal matrix coefficient

    c* = max_{0≤x≤1/√12} (1/12−x²)(1+x)²/(1−3x)²
       ≈ 0.522414.

The proof below works at c*. The simple rational choice 209/400
is within 0.0001 of this value. This differs from counting pairs
with one direct orthogonality as in
[036](../frame-average/036-ten-bases-always-colour.md). A turn
whose three angles are all ideal uses up the entire allowance of
one pair **without** a direct orthogonality.

## Matrix inequality

Let R be any real orthogonal 3 by 3 matrix and A its entrywise
square. At entry ij put a = |Rᵢⱼ|. Define d,e by the row and
column imbalances just given. For a = 1 set both to zero.
Call an entry active if

    L = 2a² + c(d²+e²) < 1/3.

We prove the following two facts.

1. The sum of (1/3−L)₊ over all nine entries is at most 1/3.
2. If R has a zero entry, only zero entries can be active.

It suffices to take c = c*. We have 1/2 ≤ c ≤ 209/400.
The lower bound follows by substituting x = 1/4. For the upper
bound put h = x−1/4. At c = 209/400,

    12c(1−3x)² − (1+x)²(1−12x²)
       = 1/800 − (131/200)h + (8993/100)h² + 36h³ + 12h⁴.

For h ≥ 0 the quadratic part is positive by its discriminant.
For −1/4 ≤ h ≤ 0 combine the square and cube terms.

### Active entries occupy different rows and columns

Every active entry has a < 1/√6 < 41/100. If two active entries
share a row, take the larger a. Then

    d ≥ 1 − 2a²/(1−a²) ≥ 1 − (12/5)a².

Hence L ≥ 2a² + d²/2 ≥ 1/2−(2/5)a² > 1/3.
Transposition handles columns. An active nonzero entry also cannot
share its row or column with a zero, since an imbalance would be one.

### Looking across the opposite two by two block

At an active entry put t = √((d²+e²)/2). Thus a² + c t² < 1/6.
The absolute value b of **any** entry outside its row and column
satisfies

    2b ≥ √((1−d)(1−e)) − a √((1+d)(1+e)).             (1)

Indeed take unit vectors u,v along the other two components of
the column and row respectively. The opposite block sends v to
±a u and the normal to v to a unit normal to u. Its entries are
therefore sums of the two corresponding signed products. The
absolute components of u are √((1±e)/2), and those of v are
√((1±d)/2). The reverse triangle inequality gives (1).

The second square root is at most 1+t. For the first put s=d+e.
Then (1−d)(1−e) = 1−s+s²/2−t², with s ≤ 2t. When t ≤ 1/2
its square root is at least 1−t. Thus

    1 ≤ 2b + a + (1+a)t       if t ≤ 1/2.            (2)

If b = 0, this is impossible by Cauchy–Schwarz, since

    (a+(1+a)t)² ≤ (a²+c t²)(1+(1+a)²/c) < 1.

When t > 1/2 we have t² < 1/3 and a² < 1/24. The first square
root in (1) is at least √(1/2−t²) > 1/√6, whereas a times the
second is less than 2/√24. This proves fact 2.

### Two active entries

Write a,b for their absolute values and t,u for the associated
imbalance parameters. Suppose their two L values sum to less
than 1/3. Then

    a²+b² + c(t²+u²) < 1/6.

If t ≥ 1/2, then a²+b²+c u² < 1/24. In particular u < 1/2, so
(2) at the second entry gives

    1 ≤ 2a + b + (1+b)u
      ≤ √((a²+b²+c u²)(5+(1+b)²/c)) < 1.

Hence t,u < 1/2. Apply (2) in both directions. Put
x = √((a²+b²)/2) and y = √((t²+u²)/2). Adding and applying
Cauchy–Schwarz gives

    1 ≤ 3x + y + xy,      x² + c y² < 1/12.

These contradict the definition of c*. Thus the sum of L is at
least 1/3, as needed for two active entries.

### Three active entries

Permute them onto the diagonal and choose row signs so the diagonal
entries a,b,r are nonnegative. Put s=a+b+r. It suffices to show
the sum of L is at least 2/3. This follows at once if s ≥ 1 by
Cauchy–Schwarz, so assume s < 1.

Write w = A₁₂−A₂₁. The three cyclic differences of opposite
entries are equal to w by the row and column sums. At a diagonal
entry the **signed** row and column imbalances differ in absolute
value by 2|w| divided by one minus the squared diagonal entry.
Consequently d²+e² ≥ 2w² there. It suffices to show

    w² ≥ 2(1−s²)/9,

since the three L values then sum to at least 2s²/3+3w².

Let σ = det R. By row and column sums A₁₂+A₂₁ = 1−a²−b²+r².
The cofactor identity gives R₁₂ R₂₁ = ab−σr. Thus

    w² = (1−a²−b²+r²)² − 4(ab−σr)²
       = (1+σs) ∏_{v=a,b,r} (1−σs+2σv).

For σ = −1 the product is at least ∏(1−v) ≥ 1−s. If s ≤ 3/5
this is at least 2(1+s)/9. Otherwise each factor is greater than
1+3/5−82/100, whose cube exceeds 4/9.

For σ = 1 the product is at least (1−s)²(1+s), by expansion.
This is enough for s ≤ 17/20. Otherwise each factor is at least
1+s−4·41/100 > 1/5, and their sum is 3−s > 2. Hence the product
is at least (1/5)²(2−2/5), by expanding about 1/5, which exceeds
2(1−s)/9. This finishes the proof of fact 1.

### Sharpness

The matrix with diagonal −1/3 and off-diagonal entries 2/3 gives
equality from the three diagonal entries. It also shows that the
common constant 1/3 in the summands and the bound cannot increase
when the coefficient of a² stays two.

For any 0 ≤ x ≤ 1/√12, take R = I−2vvᵀ with

    v = (√((1−x)/2), √((1−x)/2), √x).

The first two diagonal entries equal x and have d=e=(1−3x)/(1+x).
Their contributions alone require c ≥ c*. The maximum defining c*
is attained at the unique root of 1−3x−6x²+9x³ = 0 in the indicated
interval, by differentiation. Sharpness here concerns the matrix
inequality, without imposing any further conditions from a KS system.

## From matrices to rays

For the path y–x–z, the two supplying bases cannot share a ray.
If one of y,z were their common ray it would be perpendicular to
the other. Any different common ray would have to be x by uniqueness
of the common normal. Both possibilities were excluded.

In the plane perpendicular to y, the normalised projection of z
onto that plane is perpendicular to x. Thus the two squared
components of x on the mates of y are the two off-diagonal
column squares divided by 1−a², in reversed order. Their absolute
difference is e. The argument for d is the same.

If B,C have a contact, fact 2 gives zero for the chosen entry,
since y and z are nonorthogonal. Otherwise the pair counts towards
U. Distinct paths assigned to it use distinct entries since y,z
determine x. Fact 1 proves the theorem.

## A sum with one term per ray

Here is a useful way to combine the bound with winner estimates.
Use neighbours y of x for which some base containing y avoids x.
For each directed incidence y,x of this kind define

    D(y,x) = min_B (1−2|x·u|²)²,

where B runs over bases through y avoiding x, and u is either mate
of y in B. Choose that supplying base in the path theorem.
At each x take any matching of its eligible neighbours, using
only nonorthogonal pairs y,z. Let M(x) be the largest possible sum
of (1/3−2|y·z|²)₊ on such a matching. Empty matchings are allowed.
Then

    Σ_x [ M(x) − c Σ_{v} D(x,v) ] ≤ U/3.                      (3)

Here the inner sum uses just the directed incidences where x is
an eligible neighbour of v. Indeed at v we can use each neighbour
x at most once in the matching, so the endpoint penalty D(x,v)
is charged at most once. The bracket in (3) depends only on the
angles and incidences at x. This permits optimisation separately at
each ray, including those in several bases.

For example, suppose every orthogonal triple is counted. Call a
private ray low if it has at most two extra neighbours, meaning
neighbours outside its unique base. Let L count the low rays x
with two extra neighbours y,z both low. Let S count those among
these L rays with y,z in the same quarter between mate lines.
Then

    (1+c) Σ_{low u} Σ_{extra v at u} D(u,v) + S ≥ (L−U)/3.

Indeed use just the L paths y–x–z. When the blockers y,z lie in
different quarters at x, their two D terms there sum to at least
min(1,2|y·z|²) by [031d](../flat-continuation/031d-contact-triangles.md).
A unit for each of the S exceptional rays covers this quantity
otherwise. Each end occurs at most once centrally and at most
once with coefficient c as an endpoint.

At ordinary weights, if N counts all extra ends at low private
rays, their total charge in the winner estimate of 031d is at most

    155534 N − 57500 (L−U)/(3(1+c))

in units of 10⁻⁷. For a common-quarter pair the saving of at least
129284 covers both D terms, each at most one. For one of the S
exceptional rays use the stronger accounting obtained by **dropping
its central D terms** in the preceding sum. Only its endpoint
contribution c times the two D terms and its central unit remain.
Their sum is at most 2c+1 < 2(1+c), so the same saving suffices.
This turns local angular losses into a count without having to
locate individual pentagons.
