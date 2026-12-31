# The unsquared Gram matrix and its largest denominators

Let X be a finite set of real rays in dimension three. Choose one
unit representative vₓ on each ray. Write

    Gₓᵧ = vₓ·vᵧ,    cₓᵧ = Gₓᵧ²,    F = ℚ(cₓᵧ),    E = ℚ(Gₓᵧ).

Changing a sign changes the corresponding row and column of G.
In a KS system the full table of c determines G up to those
changes by [049b §2](../fields/049b-the-field-of-squared-cosines.md).

The new use of the unsquared matrix starts in §3. Choose a
valuation of F for which some c has a denominator. The pairs
with the largest denominator **form a complete multipartite graph
on their endpoints**. At a place above two with residue field
𝔽₂ there are two or three parts. The induced perpendicularity graph
on those endpoints splits into bipartite components, each with a
pairwise nonorthogonal boundary. Section 5 eliminates all the
components from the colouring problem.

## 1. Cauchy–Schwarz over the ring of entries

Write R = ℤ[Gₓᵧ]. If X contains a basis B, put V = G[:,B]. Then

    G = V Vᵀ,        V[B,:] = I,        G[:,B] G[B,:] = G.

The R-module R^X/ker G, where R^X here means the free module on
the labels of X, is free of rank three. The isometry to R³ is
given by Vᵀ. Its inverse takes the standard basis vectors to the
classes of the three coordinate labels. For vectors s,t on the
labels, write a = Vᵀs and b = Vᵀt. Then

    (sᵀGs)(tᵀGt) − (sᵀGt)² = ∑_{i<j} (aᵢbⱼ−aⱼbᵢ)².

Thus the Cauchy–Schwarz difference has a certificate by three
squares **in the ring itself**. These identities persist after
every base change. The inequality has its usual meaning at real
specializations, including the ones obtained from the smaller
ring ℤ[cₓᵧ] in [069c](../valuations/069c-real-specializations.md).
At a prime one can instead use the factorization and rank
identities. Reduction can destroy positivity.

If rₓ is the number of occurrences in a list of T bases, summing
the basis identities gives

    G diag(r) G = T G.

Over ℝ the matrix with entries √(rₓrᵧ)Gₓᵧ/T is an orthogonal
projection of rank three for T > 0. Over a ring we can retain
the identity for each single basis even when T becomes zero.

## 2. Exactly which square roots does the signed table use?

For this section assume X is uncolourable. By 049b choose
representatives wₓ in F³ in a positive diagonal metric D over F.
In the group of nonzero elements of F modulo squares put

    dₓ = class of det(D) (wₓᵀ D wₓ).

Rescaling any representative or the whole metric does not
change these labels. A change of basis over F changes the
determinant by a square. We have

    class of cₓᵧ = dₓ dᵧ      when cₓᵧ ≠ 0,
    dₓ dᵧ d_z = 1             on each orthogonal triple.

The first follows by squaring the numerator of the normalised
product. The second follows by taking the determinant of the
three mutually orthogonal representatives in D.

The graph of **nonzero** products is connected. Otherwise the
components span mutually orthogonal spaces, one of dimension
one. Selecting its single ray colours X. For the connected
graph, the products dₓdᵧ along edges generate all pair products
by multiplication along paths. They generate each individual
dₓ too, by using a triple and then paths. Therefore

    E = F(√dₓ for all x),       [E:F] = 2^dim⟨dₓ⟩.

Use any positive representatives of the classes. The degree
formula follows by the sign-change argument of
[049l §1](../fields/049l-signs-on-an-independent-set.md).
In particular the exponent is at most |X| minus the rank over
𝔽₂ of the basis incidence matrix. The extra roots in E
should be distinguished from the at most two needed for
**projective** coordinates in a prescribed frame. Their signs
are governed by the homogeneous parity equations on all bases.

## 3. The entries of largest denominator

This part needs no KS assumption. Take a valuation ν on F, in
additive notation, and suppose

    D₀ = maxₓᵧ (−ν(cₓᵧ)) > 0.

A pole of order D₀ will be called maximal. Extend the valuation
to E, take a maximal pair a,b and reduce

    H = G / Gₐᵦ       modulo the maximal ideal.

The division applies to the whole matrix. Every entry is
integral before reduction. H is symmetric with zero diagonal,
Hₐᵦ = 1 and rank at most three. Its nonzero entries are precisely
the maximal pairs.

Call U the set of nonzero rows and Z the remaining labels.
Factor the symmetric bilinear form with matrix H by its radical.
The images of the coordinate vectors in this nondegenerate
space have square length zero. Two distinct isotropic lines in
dimension at most three cannot be perpendicular. Their span
would have dimension two and lie in its own orthogonal
complement. Thus the isotropic lines partition U, and there is
a maximal pair **exactly across different parts**.

Above two the matrix H is alternating, hence has rank two.
Indeed the coordinates a,b give a nonsingular plane and the
remaining orthogonal part has dimension at most one with
zero diagonal. Explicitly,

    Hₓᵧ = Hₓₐ Hᵧᵦ + Hₓᵦ Hᵧₐ.

The parts are just the nonzero projective labels (Hₓₐ,Hₓᵦ).
If the residue field of F is finite of size q in characteristic
two, the entries of H lie there too. Their squares are residues
of cₓᵧ/cₐᵦ, and the square root is unique. There are at most
q+1 parts.

All U members of a basis B belong to the same part since they
are mutually perpendicular. If one occurs then at least two
occur. Choose y from a different part. Divide the equation
∑_{x∈B} cₓᵧ = 1 by cₐᵦ and reduce. A single nonzero summand
is impossible. **For q = 2 exactly two occur** since every
nonzero summand is then 1.

## 4. The boundary of one piece

Suppose now the residue field of F is 𝔽₂, or initially 𝔽₄.
We may extend the valuation further to ℝ as in
[069](../valuations/069-monsky-at-the-angles.md).

**Each x in U is nonexceptional for the corresponding field.**
Take y with xy maximal and project vᵧ orthogonally to x,
normalising to a unit vector w. For every unit neighbour v of x,

    (v·w)² = (v·vᵧ)² / (1−cₓᵧ).

This is integral with residue in the given field. The square of
the other component in x's perpendicular plane is one minus
this one. Thus both components themselves are integral with
residue in the field. The same holds for all products of
neighbours. In particular at a binary place every uncolourable
system through 31 has |Z| ≥ 6 by [069b](../valuations/069b-six-pivots.md).

Assume **binary** residue for the rest of the note. For each
connected component W of the perpendicularity graph induced on
U let ∂W consist of its neighbours in Z. Then

1. W is bipartite.
2. Every pair z,z′ in ∂W has c(z,z′) integral with residue 1.
   In particular ∂W contains no perpendicular pair.
3. No basis can meet two different components. Each basis
   meeting W has two rays there, one on each side.

To prove this, complete each edge incident to W to an
orthonormal frame. An isolated vertex with no incident edges
needs no argument. Consecutive frames sharing a member of W
have integral transition matrix reducing to a permutation.
Indeed nonexceptionality gives the two squared entries in
the perpendicular plane, and binary orthogonal matrices of
order three are permutations by [069 §2](../valuations/069-monsky-at-the-angles.md).
Every one of our frames is reached in this way, so all
endpoints have consistent labels among three axes.

Fix x in W and a maximal partner y. Every member of W is in
the same part of §3 as x, hence has maximal product with y.
In the initial frame at x the coordinates of vᵧ divided by
Gₐᵦ are integral with binary residues. For the added third
axis this follows by subtracting the first two squared
entries from 1/Gₐᵦ². Their squared sum reduces to zero and
one entry is nonzero, giving two ones and one zero. The
pattern is preserved by the transition permutations. The
members of W therefore use only the two labels with ones.
Adjacent vertices have different labels. All boundary rays
use the label with zero, proving the second claim as well.
The last claim follows from §3.

If X is uncolourable, Z contains a perpendicular pair,
since otherwise selecting all of Z would colour every basis
and respect every edge. Also, some basis lies entirely in Z.
Otherwise selecting one side of each bipartite component
and nothing else works.

## 5. Exact elimination

Take the actual perpendicularity graph and its triples. Start
with a colouring of the induced system on Z. For each W write
L,R for the sides of a bipartition. Give each vertex a Boolean
variable b whose meaning is "selected" on L and "unselected"
on R. Use the following directed graph on W.

* For every edge l r with l in L and r in R put the arc l → r.
* If the edge completes a basis with an **unselected** z in Z,
  add r → l too.
* An already selected boundary neighbour forces b = 0 on L
  and b = 1 on R.

**The colouring extends exactly when no forced 1 reaches a
forced 0, in any component.** An arc s → t says b(s) ≤ b(t).
The first arc forbids two selected endpoints and the second
forbids two unselected endpoints. A selected third ray already
forces both off. Reachability is necessary and sufficient,
since one can put ones precisely on vertices reachable from a
forced one. Different components do not interact after Z
has been fixed.

Equivalently one can precompute clauses on Z. For each simple
path from r in R to l in L allow any edge forward from L to R,
and only a basis edge backwards. If a neighbour z of r and
a neighbour z′ of l in Z are both selected, **at least one**
of the Z rays completing a backwards step must be selected.
The two initial neighbours may agree. Tautologies, repetitions
and clauses containing a stronger clause may be discarded.
This describes all obstructions, including those from pairs
that do not belong to a basis. Local elimination need not
reduce the number of clauses.

## 6. Examples

Run `python3 -B reduce_gram.py` here. The
[checker](reduce_gram.py) uses the same exact coordinates and
valuations as [069 §5](../valuations/069-monsky-at-the-angles.md).
It compares the path clauses with direct extension over **every**
assignment of each boundary. No floating-point angles are used.
The respective uniformizers are 2, √2, ∛2.

| Example | D₀ | Size of Z | Bases in Z | Part sizes of U | Connected pieces in U |
|---|---:|---:|---:|---|---|
| Conway–Kochen 31 | 2 | 17 | 6 | 4,4,6 | 4,4,6 |
| Peres 33 | 8 | 21 | 10 | 4,4,4 | Six pairs |
| Cubic 39 | 6 | 33 | 13 | 2,2,2 | Three pairs |

In the first two systems Z equals the set of exceptional
pivots. In the cubic system only 21 of its 33 members are
exceptional.

| Example | Boundary sizes | Clauses per piece | Colourings of Z | Blocked by exactly one piece |
|---|---|---|---:|---:|
| Conway–Kochen 31 | 8,8,9 | 14,14,28 | 512 | 113 |
| Peres 33 | 5 each | 4 each | 192 | 96 |
| Cubic 39 | 5 each | 4 each | 246 | 198 |

Clauses have been reduced by containment within each piece.
Every colouring counted in the fourth column is blocked.
On a two-ray piece with one completing ray t, these clauses
simply say that selecting one other neighbour at each end
forces t. In the larger pieces longer paths matter.

Finally, **Z generates the entire configuration** by common
perpendiculars if X is ray-critical, by
[070a](070a-hitting-odd-cycles.md). This requires no bound
on the number of rays. All statements about binary residue
in this note are conditional on that residue field. An
arbitrary real KS placement need not have such a place.
