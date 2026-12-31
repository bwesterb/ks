# Two more rigid seven-base patterns exclude twenty contacts

Consider an uncolourable list of **eleven** required orthonormal
bases of real rays in dimension three. Require at most one 1 per
perpendicular pair. Let seven of the bases be pairwise disjoint
and have no orthogonal triple assembled across three of them.

**Theorem, computer-assisted.** These seven have at most **nineteen**
contacts, where a contact is a perpendicular pair between bases.

Together with [057g](057g-four-more-bases.md) this gives a uniform
statement for any seven having no such transverse triple. Join
two of them if they share a ray or lack a contact. There must be
at least **two** edges.

The proof yields an independent geometric result. Each of the two
twenty-contact patterns of [057f](057f-almost-all-contacts.md) has
exactly one realisation up to orthogonal transformation. The two
fields of squared cosines have degrees **four and three** respectively.

## 1. From log relations to rigid angles

Use the indices and signs of 057f. Number bases from zero, list
pairs of bases in lexicographic order and use the four variables
at a contact in the order of §2 there, starting at index zero.
The exceptional column comes before the exceptional row.

Write wᵢ for the **square** of the absolute entry corresponding
to variable i. Thus log wᵢ is −2 times that cost. We have

    w₂ⱼ + w₂ⱼ₊₁ = 1,         0 ≤ j < 40.

Let Qᵢ be row i of the quotient returned by
[orders.py](orders.py) after propagation with decreasing column
order. It expresses log wᵢ as a linear form in free coordinates,
up to the same scaling for all rows. In particular any row relation
gives a multiplicative relation among the wᵢ.

This gives an effective rigidity test. Once some wᵢ are known, if
Q₂ⱼ−Q₂ⱼ₊₁ belongs to the span of their rows then the ratio of
the corresponding w values is fixed. Their sum is one, determining
both uniquely. Enlarge the span and continue. All the row relations
and span tests used below are verified with integer operations by
[near_exact.py](near_exact.py).

### First pattern

Take the pattern ending in row `01110.-`. Put a = w₈ and x = w₀.
The rows give

    w₉ = a⁴,       xw₂ = a⁴,       w₁₈ = (w₁/x)²,       w₁₉ = a²/x.

Hence a is the unique positive root of a⁴+a = 1. Also

    (1−x)² + a² x = x²,      x = 1/(2−a²).

Thus w₀,w₁,w₂,w₃,w₈ are fixed.

### Second pattern

Take the pattern ending in row `01120.-`. Put a = w₄₅.
The rows give

    w₆₀ = a²,        w₆₁ = a³,
    w₁ = w₀² w₂ w₃ a⁵,        w₆₄ = w₀ w₂,        w₆₅ = a⁶ w₆₄.

Now a is the unique positive root of a³+a² = 1. Putting
p = w₀ w₂ and r = w₀ w₃ gives

    p = 1/(1+a⁶),      w₀ = p+r,      w₁ = a⁵ p r.

Consequently r = (1−p)/(1+a⁵p). This fixes w₀,w₁,w₂,w₃,w₄₅.

### Completing either pattern

Starting with the five fixed entries in the relevant case, the
span test succeeds on the first twelve complementary pairs in
order. This fixes all magnitudes in the six frame changes from
frame zero, since the nonzero complementary minors give the
remaining entries as products. By 057f the signs are fixed up
to choosing representatives. Hence placing frame zero determines
the whole configuration.

## 2. Exact realisations

Use the diagonal metric (S,T,1), meaning that coordinates (u,v,w)
denote the physical vector (√S u, √T v, w). In each case use its
own root a from §1. The table gives compact exact parameters.

| Parameter | First pattern | Second pattern |
|---|---|---|
| S | −1+a+a²+2a³ | (31+43a+18a²)/11 |
| T | 1−a² | (−9+a+15a²)/11 |
| c | −1−a²−a³ | (−3+4a+5a²)/11 |
| d | 1−a³ | (7−2a+3a²)/11 |
| e | a−2a² | (−8−15a−5a²)/11 |
| f | a−a²−a³ | (1−5a+2a²)/11 |
| g | −a+2a² | 13+17a+10a² |

Take the coordinate axes as frame zero. Begin frame one with

    b₀ = (0,1,T),       b₁ = (1,−1,1),

and complete by the common normal b₂. In order, the first slots
of frames two through six are

    (0,1,c),      (1,0,d),      (1,0,e),      (0,1,f),      (1,g,0).

For the second slot take the common normal of that first slot
with b₁,b₁,b₂,b₂,b₂ respectively. Complete each frame.

The checker verifies distinctness of the twenty-one rays, all
contacts and that there are exactly seven geometric bases on
these rays. Thus all squared cosines belong to ℚ(a), and the
entries w₈ or w₄₅ above give equality. The quartic is irreducible
modulo two since it has neither a linear factor nor the irreducible
quadratic factor. The cubic has no rational root.

## 3. Four arbitrary further bases

Use the clash events of 057g for uniform directions. Without
a clash a colouring exists. Call the seven frames of §2 old.

The finite checks give the following bounds for a clash among
old frames and for a clash between one new frame and old frames
**with no old clash**. The second bound in the table applies to
new frames with at least four contacts to old frames.

| Pattern | Old | One new against old | Frames with four contacts | With five |
|---|---:|---:|---:|---:|
| First | 0.4093414556 | 0.0962977965 | 39 | 1 |
| Second | 0.3899790058 | 0.0993601932 | 49 | 3 |

Indeed, a new frame making at least four contacts has a slot
contacting two distinct old rays since the old frames are disjoint.
There are 104 common normals to pairs of old rays in each case.
Every one contacts at most three old frames outside frames
containing it. Thus the finite enumeration of 057g §3 applies,
with no other counts above three. For at most three contacts
the cost is at most 3·0.03112 by 057g §2. Hence **0.1** suffices
for any new frame.

Summing over the four new frames and the six new pairs now gives

    0.41 + 4·0.1 + 6·0.03112 = 0.99672 < 1.

This proves the theorem by the classification of 057f.

## Verification

First run 057f to produce `/tmp/ks-near`. From this directory,
with assertions enabled, run

    set -o pipefail
    g++ -std=c++17 -O3 seven_area.cpp -o /tmp/ks-seven-area
    python3 -B near_exact.py 1 < /tmp/ks-near | /tmp/ks-seven-area
    python3 -B near_exact.py 2 < /tmp/ks-near | /tmp/ks-seven-area

The Python calculation uses polynomials reduced modulo the
corresponding monic polynomial in §1. Inversion is checked by
multiplication. The sign of a nonzero polynomial is certified
by evaluating between dyadic bounds on the root, refined if needed.
The normalized vector truncation and the integer integration in
[seven_area.cpp](seven_area.cpp) are exactly as in 057g.
