# Orders of vanishing when two slopes are small

Keep the three pairs of marked normals of
[100c](100c-two-algebraic-relations.md),

    X = (0,1,x),   X′ = (0,−x,1),
    Y = (y,0,1),   Y′ = (1,0,−y),
    Z = (1,z,0),   Z′ = (−z,1,0).

Suppose all required bases except possibly the coordinate
frame meet the six rays. Impose all perpendicularities.
The rays are real, with x,y,z finite and nonzero. We use
a valuation v of residue characteristic zero on the slope
field, extended to the field of the coordinates as in 100c.
A bar denotes residue.

**Theorem, by hand.** Suppose uncolourability. At a place
with two small slopes write

    a = v(x) > 0,    b = v(y) ≥ a,    c = v(1+z²).

By 100c §1 we have v(z) = 0 and c ≥ 2a. In particular
z̄² = −1, so these points need not be real. We obtain the
following restrictions, including at the boundary points
not covered by [100d](100d-no-real-boundary.md).

1. If a < b then **c is either 2a or 2b**. When c = 2b
   the residue of (1+z²)/y² is a root of unity.
2. If a < b and c = 2a, then K, the residue of (1+z²)/x²,
   is an algebraic integer. Every complex conjugate k satisfies

       1 ≤ |k|,          |k| + |Re k| ≤ 2.                         (1)

   Thus a real conjugate forces K = ±1. If any conjugate has
   modulus one then K is a root of unity.
3. If a = b and c > 2a, put h equal to the residue of zy/x.
   Then h ≠ 1 and **1/(1−h) is an imaginary quadratic integer**
   with trace 0, 1 or 2.
4. If a = b and h = 1, then c = 2a and K is a root of unity.

There is also a test in §3 for the general equal-order case.
These are local necessary conditions. They do not exclude
every possible one-parameter family from 100c.

## 1. Leaving two stars for the end

Add the frame and the three bases containing the marked pairs
as in [100b](100b-three-rational-slopes.md). Choose e₁,Y′,Z.
At X choose leaves (r,−x,1) of v(r) ≤ 0. Each pair permits
this since rr′ = −(1+x²). At Z′ choose

    Z_s = (1,z,s)     with     2v(s) ≥ c,

possible since ss′ = −(1+z²). Sometimes we specify which
member to choose in a tie. Include s = 0 for the retained Z.
These choices are independent by reduction, except that
pairs in the same plane and the real dot product of Z with
Z_s use the direct checks of 100b §5. In particular r−xz+s
is nonzero, and Z·Z_s = 1+z².

Only the planes normal to U = X′ and V = Y remain. Let P,Q
be orthogonal projection to these planes. By
[064zh](../island-skeleton/064zh-exact-extension-by-projection.md)
we have a colouring if every nonempty projection word gives
nonzero inner product between the two prescribed endpoints
after projection of the first. Both projections reduce to
the first-two-coordinate projection, and every prescription,
scaled to first coordinate one, is integral. Apart from
the Z_s each has second coordinate zero in reduction.
Consequently the only possible zeros are

    Z_t · (alternating word in P,Q) Z_s = 0.

The endpoints may coincide. Repeated adjacent projections
have been combined.

## 2. Exact word formulas

Write

    λ = 1+z²,     L = 1+x²,     M = 1+y²,
    S_j = Σ_{0 ≤ k < j} (LM)^(−k),
    g_s = V·P Z_s = y+s−(s−xz)/L,
    f_s = U·Q Z_s = s−xz−(y+s)/M,
    A = Z_t·P Z_s = (λ+x²+xz(s+t)+x²st)/L,
    B = Z_t·Q Z_s = (λ+y²z²−y(s+t)+y²st)/M.

For j ≥ 0 the possible products, up to reversing the word and
exchanging the endpoints, are

| First and last projections | Length | Product |
|---|---:|---|
| P,P | 2j+1 | A − S_j g_s g_t / M |
| Q,Q | 2j+1 | B − S_j f_s f_t / L |
| P,Q | 2j+2 | A − g_s (y+t) / M + S_j g_s f_t / (LM) |

Indeed PQP = P − (PV)(PV)ᵀ/M. On the plane of P the
vector PV is its eigenvector of eigenvalue 1/(LM), since
U·V = 1. Thus adding j round trips subtracts S_j times
the indicated rank-one term. For the last line use also
QPV = −QU/L. Each S_j reduces to j.

## 3. First residues

Put

    h = residue of zy/x,      K = residue of λ/x²,
    w_s = residue of s/(zx).

Thus h = 0 for b > a, and K = 0 for c > 2a. Let W be the
set of chosen w_s including zero. A choice at Z′ has w_s = 0
unless tied at valuation a. In a tie at a the two possible
values have product K, since −1/z² reduces to one.

Divide the three rows of §2 by x² and reduce, writing w,u
for w_s,w_t. With D = (1−h)² the results are

    K + 1          + jD − w − u,
    K + h²         + jD − h(w+u),
    K + 1 − h + h² + jD − w − hu.                                 (2)

For example g_s/x and f_s/x reduce to z̄(1−h) and its negative.
If all three expressions are nonzero for all ordered pairs
from W and all j ≥ 0, we have a colouring.

We will use this elementary choice rule. For T nonzero in
a field of characteristic zero, suppose finitely many pairs
of nonzero elements have product T. Unless T is a root of
unity one can select one per pair so that the resulting set,
**including 0**, has no two entries summing to 1+T, even if
the same entry is used twice.

Indeed choose 1 at pairs {1,T}. Else put R(w) = (w−1)/(w−T).
Then

    R(w) R(T/w) = 1/T,       R(1+T−w) = 1/R(w).

On the finitely generated multiplicative group generated by
T and the R values in use, take a homomorphism to ℤ positive
on T. This exists by the structure theorem for finitely
generated abelian groups since T has infinite order. Choose
an entry with negative value on its R. Zero also has negative
value, and reflection in the sum 1+T switches the sign.
The exceptional choice 1 would only conflict with T, which
was never chosen.

If h = 1 then (2) reduces to K+1−w−u in every row. At K = 0
all choices are zero, so this is impossible in an uncolourable
system. Otherwise the choice rule proves assertion 4.

If a = b and c > 2a, the entries of W are all zero. Set
q = 1/(1−h). Here h is nonzero and h ≠ 1 by the preceding
paragraph. Divide (2) by D. A zero requires

    q²+j = 0,      (q−1)²+j = 0,      or      q²−q+1+j = 0.

The first two require j > 0 since q is neither zero nor one.
These are exactly the restrictions claimed in assertion 3.

## 4. Unequal orders with c > 2a

Now h = K = 0. The residues (2) are 1+j, j and 1+j. Thus
only a **single Q** can still fail. In B, if c ≠ 2b the terms
λ and y²z² have distinct valuations and all others have
valuation strictly above the smaller. Indeed 2v(s),2v(t) ≥ c.

It follows that c = 2b. Put T equal to the residue of −λ/y²,
and take the residues of −s/y as the new choices. Again they
are zero or come from ties with product T. Then B/y² reduces
to the sum of the two new entries minus 1+T. By §3, T must
be a root of unity. This proves assertion 1, since negating
a root of unity preserves that property.

## 5. Unequal orders with c = 2a

Now h = 0 and K ≠ 0. By (2) the requirements for a colouring
are met if

    K+j ≠ 0,       w+u ≠ 1+K+j      for w,u in W and j ≥ 0.       (3)

Here the possible nonzero entries of W are chosen from pairs
of product K. Interchanging Z and Z′ by replacing z with −1/z
negates K, without changing a,b,c. Thus either sign can be used
in testing (3). The pairs to choose from need not be the same
after this exchange.

**Integrality.** If K is not an algebraic integer, then K⁻¹
is a nonunit of ℤ[K⁻¹]. An inverse would give a monic integer
polynomial for K by clearing denominators. In the residue field
take a further valuation u dominating the localization at a
maximal ideal containing K⁻¹. Thus u(K) < 0. From each pair
select an entry w with 2u(w) ≥ u(K). Any sum of two chosen
entries has valuation strictly greater than u(K), whereas
1+K+j and K+j have valuation u(K). This gives (3) and proves
integrality.

For any complex conjugate k of K, embed the field of the
finitely many entries under consideration into ℂ sending K
to k. One can first choose independent images for a
transcendence basis and then extend to the algebraic part.
The following complex tests certify nonvanishing in the
residue field.

**Lower bound.** Suppose |k| < 1 and identify K with k.
We can select

    |w−1| > |w−k|,

including w = 0. This follows from the ratio product 1/k
of §3, taking k at the exceptional pair {1,k}. Equivalently

    2 Re((1−conjugate(k))w) < 1−|k|².

Adding two such inequalities excludes 1+k+j since
Re(1−k) > 0. Also k+j cannot vanish. This proves |k| ≥ 1.

**Upper bound.** Suppose |k|+|Re k| > 2. Use the sign with
Re k ≥ 0 and write k = (p+iq)² with p > 0 and p,q real.
Then p > 1, so the first inequality of (3) holds.

* If q = 0 choose entries of modulus at most p. Their sums
  have modulus at most 2p < 1+p².
* If q ≠ 0 choose entries with sign(q) Im w ≤ |q|. For a
  pair w,w′ of product k this is possible since

      Im w Im w′ = (Re(w conjugate(w′))−Re k)/2
                  ≤ (|k|−Re k)/2 = q².

  But sign(q) Im(1+k+j) = 2p|q| > 2|q|.

In both cases zero is allowed. This proves (1).

Finally if a conjugate has modulus one, its reciprocal is
also a conjugate. Hence the set of conjugates is invariant
under inversion, by irreducibility over the rationals. The
lower bound forces every modulus to be one. The monic
integer minimal polynomials of all positive powers then
have bounded degree and bounded coefficients by the
elementary symmetric functions. Only finitely many powers
are possible, proving assertion 2.
