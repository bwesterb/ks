# The sharp angles and volume at five bases

Consider five pairwise disjoint real orthogonal bases in
dimension three. Require one selection per base and forbid
selecting perpendicular rays together. Mark one ray in each
of three bases, with unit representatives X₀,X₁,X₂. Let

    t = (√5−1)/2.

**Theorem, hand proof.** If the three marked rays cannot
all receive zero, then

    |Xᵢ·Xⱼ| ≤ t² = 0.381966…             for i ≠ j,
    |det(X₀,X₁,X₂)| ≥ 1−t⁵ = 0.909830… .

These bounds are attained together. Equality in either
bound determines **one configuration** up to orthogonal
transformation and relabelling. The smallest possible angle
between marks is thus about 67.54°.

This applies to the disjoint case in
[056bt](056bt-three-zeros.md). That note counts rays, bases
and contacts. Here we determine the pattern of the nine
necessary contacts and obtain sharp metric restrictions.
In particular, for five listed bases forbidding three
pairwise nonorthogonal marks at zero, even a single pair
of marks closer than this angle forces the **fourteen-ray**
case of 056bt, with one mark occurring twice.

## 1. Choosing among two or three slots in each base

There is a useful stronger combinatorial statement. Take
any five distinct bases, allowing shared rays. Every base
offers at least two slots, and at least two bases offer
three. Choose independently at each occurrence, forbidding
perpendicular choices in disjoint original bases, called
contacts. If no such choice exists, then **all five bases
are disjoint**, there are exactly two full bases, and the
pattern below is forced.

Use the four-base lemma of [041d §1](../matching/041d-five-loose-bases.md).
Whenever at least two slots remain in each of at most four
bases there is an independent choice. Its proof works here
since each pair of bases has at most one contact. In the
only case requiring absence of squares, every pair has a
contact and hence the bases are disjoint.

Call a base offering two slots binary. Fix any offered
slot in one base. It must hit some offered slot in a
**different binary base**. Otherwise its choice leaves two
or more in each remaining base, and the four-base lemma
applies. Each of the three slots in a full base therefore
hits a different binary base, so there are three binary
bases and exactly two full ones, called F and G.

Each of the six binary slots needs a contact to another
binary base. The three pairs of binary bases allow just
three contacts. Label their offered slots aᵢ,bᵢ so that the
contacts are

    aᵢ ⟂ bᵢ₊₁,           i modulo three.

The independent choices on these three bases are precisely
all a's or all b's. In F the three contacts must hit one
of these choices. Otherwise two of the slots in F hit two
perpendicular rays, forming a square. Similarly for G.
The two full bases must hit opposite choices, since otherwise
the other binary choice leaves both full bases free. Thus
after renaming slots we have

    fᵢ ⟂ aᵢ,       gᵢ ⟂ bᵢ,       fᵢ in F,  gᵢ in G.

These nine contacts also suffice to prevent a selection.

The only bases that might still intersect are F,G. If
fᵢ = gⱼ this ray lies in the plane spanned by aⱼ₋₁,aⱼ,
since bⱼ is normal to both. Choose k among j−1,j different
from i. Then fₖ is normal to this common ray and aₖ.
Those are distinct, so fₖ = bⱼ, impossible. This proves
disjointness. At most one further contact is possible.
If fᵢ ⟂ gⱼ then i = j+1, since otherwise fᵢ would again
equal bⱼ by being perpendicular to gⱼ and aᵢ.

This proves the combinatorial statement, including the
claim that **at least three full bases always suffice**
when all five offer two or more slots.

## 2. A zero diagonal and the angle bound

Use unit vectors on all the offered rays. The matrix of
the aᵢ in the basis F has zero diagonal. Write D for its
squared determinant, and T for the product of the three
pairwise inner products among its columns. In a zero-diagonal
matrix each column pair shares just one coordinate in
taking its inner product. Thus if P₁,P₂ are the two
products in its determinant expansion,

    D = (P₁+P₂)²,       T = P₁P₂,       D ≥ 4T.

Also |T| ≤ 1/8 by bounding the product of two coordinates
of each unit column by 1/2. The same conclusions hold for
the bᵢ and G, with invariants D′,T′. Both determinants are
nonzero. For example, coplanarity of the three aᵢ would
identify their three pair normals bᵢ.

Study the marked pair in bases 0 and 1. Use a₀,b₁ as
coordinate axes, choosing signs so

    a₁ = (x,0,s),       b₀ = (0,y,r),
    s² = 1−x²,          r² = 1−y²,      x,y,r,s > 0.

Indeed the two rays a₁,b₀ are perpendicular to b₁,a₀
respectively. No other contact between these bases is
possible. The marks are along the normals of the pairs
a₀,b₀ and a₁,b₁, giving |X₀·X₁| = xy.

Now a₂ is perpendicular to b₀ and b₂ to a₁, so they have
representatives

    (p,−r,y),        (−s,q,x).

The scalings are possible since a₂ is distinct from a₀ and
b₂ from b₁. Their perpendicularity says sp+rq = xy. Applying
D ≥ 4T and D′ ≥ 4T′ gives

    s²r² ≥ 4xp(xp+sy),      r²s² ≥ 4yq(yq+rx),

by multiplying out and cancelling the common normalisation
in each inequality. Thus |2xp+sy| ≤ s and |2yq+rx| ≤ r.
Consequently

    2x²y² = 2xy(sp+rq)
           ≤ (1−x)(1−y)(x+y+2xy).

Write w = √(xy). Subtracting the left side from the right
gives

    (x+y)(1−x−y) + w²(2−x−y).

If w > 1/4 this is decreasing in x+y ≥ 2w. Substituting
2w gives the necessary inequality 2w(1−w−w²) ≥ 0.
Hence w ≤ t. The case w ≤ 1/4 is immediate.

At equality x = y = t and both upper bounds on p,q are
equalities. This determines all six offered binary slots,
and D = 4T, D′ = 4T′.

## 3. The volume

Write dᵢ = aᵢ₋₁·aᵢ and orient bᵢ along aᵢ₋₁ × aᵢ.
Each mark is along aᵢ₋₁−dᵢaᵢ. Put

    S = d₀²+d₁²+d₂²,     T = d₀d₁d₂,     P = ∏ (1−dᵢ²).

Then D = 1−S+2T. Taking determinants gives

    det(X₀,X₁,X₂)² = D(1−T)²/P,            D′ = D²/P.

For the first identity expand the columns aᵢ₋₁−dᵢaᵢ.
For the second use the three cross products as the columns
of the cofactor matrix up to cyclic order. Put
d′ᵢ = bᵢ₋₁·bᵢ₊₁. Then

    d′ᵢ = (dᵢ₋₁dᵢ₊₁−dᵢ)/√((1−dᵢ₋₁²)(1−dᵢ₊₁²)),
    1−d′ᵢ² = D(1−dᵢ²)/P,
    1−T′ = D(1−T)/P.

The last line follows by expanding the product T′ of the
three d′ᵢ. In particular

    det(X₀,X₁,X₂)² = (1−T)(1−T′).                              (1)

If either T or T′ is nonpositive then (1) is at least
7/8, stronger than needed.

### Balancing the two products

Take T,T′ positive. Let u ≥ v be the two numbers T/(1−T)
and T′/(1−T′), in either order. Put

    H = D/(1−T) = D′/(1−T′),      w = √((1+u)(1+v)) − 1.

We have H ≥ 4u. The desired bound by (1) is

    w ≤ t⁵/(1−t⁵) = 2/(9+5√5).

For any i put

    z = (dᵢ²−T)/(1−T) = (d′ᵢ²−T′)/(1−T′).

Choose i with z > 0, possible since the largest dᵢ² is
at least T^(2/3) > T. The formula for d′ᵢ gives
dᵢ² d′ᵢ² = (dᵢ²−T)²(1−dᵢ²)/P. Substituting yields

    z²(1−z) = H(z+u)(z+v) ≥ 4u(z+u)(z+v).                       (2)

We may take w > 1/16. Then z > 4u² by (2), and
u−z < u−4u² ≤ 1/16 < w. By arithmetic and geometric means
w−v ≤ u−w, so z > w−v. It follows that

    u(z+v) − w(z+w) = (u−w)(z+v) − w(w−v) ≥ 0.

Since z+u ≥ z+w, equation (2) implies

    z²(1−z) ≥ 4w(z+w)².

Set a = w/z. We obtain

    1 ≥ w(4(1+a)² + 1/a).

For positive a the expression in parentheses has minimum
(9+5√5)/2 at a = t/2, by differentiation. This proves
the volume bound.

### Equality

Equality forces u = v = w, H = 4w and T = T′ = t⁵.
Each positive z above has a = t/2 and hence dᵢ² = t².
At least two of the dᵢ² exceed T, since otherwise

    1−2T = S ≤ t²+2T,

which fails at T = t⁵. The squared d′ᵢ have the same
values as the squared dᵢ since T′ = T. Thus some pair of
indices has both the a and b absolute inner products equal
to t. This gives equality in the angle bound of §2 on the
associated marks.

In that equality case the binary rays are already determined.
To check uniqueness of F choose signs on the aᵢ making
their pairwise inner products positive, possible since T > 0.
Then f₀ in the plane a₀⊥ must satisfy

    (f₀·a₁)(f₀·a₂) = a₁·a₂

because f₁ and f₂ are normal to f₀ and to a₁ and a₂
respectively. The maximum of the left side over unit f₀ is

    (a₁·a₂ − (a₀·a₁)(a₀·a₂) + √((1−(a₀·a₁)²)(1−(a₀·a₂)²)))/2.

Indeed take the bisector of the normalised projections of
a₁ and a₂, which is the unique maximising line. The two
projections are nonzero and independent. This maximum
equals the required value by D = 4T, on squaring the
positive quantities. Thus f₀ and its two mates are
determined. The same argument applies to G.

## 4. A simultaneous equality example

Put h = √(t/2), so 4h⁴+2h² = 1. Use the coordinate basis
as F, starting with the first axis as f₀. Take

    a₀ = (0,1,h),       a₁ = (1,0,h),       a₂ = (1,1,0),
    bᵢ = aᵢ₋₁ × aᵢ,    Xᵢ = aᵢ × bᵢ.

Use the following three directions for G.

    g₀ = (1+h², −h², −h(1+2h²)),
    g₁ = (1/2+h², 1/2+h², h(1+2h²)),
    g₂ = (1/2−h², −1/2−h², h).

Direct multiplication gives orthogonality within G and
the indicated contacts. After normalising the binary rays
the cyclic inner products have magnitudes t,t³,t in
both lists d,d′, and both products are positive. Thus
the volume bound is sharp, and so is the angle bound.

Run `python3 -B five_volume.py` in this directory for an
[exact check](five_volume.py) of the coordinates, including
the absence of other perpendicularities. The five bases
and nine contacts in §1 are all the constraints.
