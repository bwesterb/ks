# A dyadic obstruction in every real KS placement

Let X be a finite uncolourable system of real rays in dimension
three. All right angles and bases may be imposed. For two unit
representatives put c(x,y) = (x·y)². Take **any** extension of the
2-adic valuation to ℝ. Write O for its valuation ring and a bar for
reduction modulo the maximal ideal. In particular 2 reduces to zero.
Write k for the residue field. It can be much larger than 𝔽₂.

For q = 2 or 4 call a pivot v **exceptional for q** if some two
distinct rays x,y of X perpendicular to v have

    c(x,y) ∉ O    or    c(x,y) ∈ O and c̄(x,y)^q ≠ c̄(x,y).             (1)

Here and below the bar on c is reduction of the entire squared
cosine. Equivalently, (1) says that c(x,y) has a denominator at
this place or that its residue lies outside 𝔽_q. Such a pair
cannot be perpendicular. It determines its pivot uniquely.

**Theorem.** For every choice of the valuation, independently,

* at least **three** pivots are exceptional for 4,
* at least **four** pivots are exceptional for 2,
* through 31 rays, at least **six** pivots are exceptional for 2.
  This last improvement uses [069b](069b-six-pivots.md).

Also in **every** orthonormal frame, including an external one,
some squared coordinate of some unit ray in X fails the test
for q = 4. In a frame containing a perpendicular pair of X this
is a statement purely about the intrinsic field of squared cosines,
since the third entry is one minus the other two.

For example, if the intrinsic field is ℚ or ℚ(√2), the only
possibility in (1) is a denominator at 2. Thus in either case a
KS system through 31 needs at least **six different perpendicular
planes in the system with a dyadic denominator in a local angle**.
A quadratic extension with 2 inert still gives three such planes.
Section 4 gives a version involving no choice of valuation at all.

## 1. Why use a valuation on all the reals?

This is the extension step in [Monsky's argument for a dissected
square](https://mattbaker.blog/wp-content/uploads/2016/03/monskys-theorem.pdf#page=3).
A valuation ring of ℝ dominating ℤ localized at (2) exists by
[Stacks, Lemma 10.50.2](https://stacks.math.columbia.edu/tag/00IA).
It restricts to that local ring on ℚ. One can start instead with
any specified valuation ring over 2 on a subfield. We never need
a discrete value group or an algebraic placement.

In the older [arithmetic approach](../../writeup/arithmetic.md),
reducing primitive representatives can make several rays of an
orthogonal triple agree at an isotropic point. Here we reduce
**unit** vectors, using them only when their coordinates are in
O. One arbitrary global choice of frame might have many vectors
outside O³. Each edge of the graph will supply its own frame.
The transitions between these frames are what (1) measures.

## 2. A colouring over four elements

Suppose first that in some orthonormal frame all the squared
coordinates are integral at this place and reduce into 𝔽₄.
So do the coordinates themselves. Indeed t² ∈ O gives t ∈ O,
and in characteristic two the square root is unique when it exists.
For the same reason the choice of sign of a representative does
not matter.

Every reduced vector r has r₁+r₂+r₃ = 1. Write

    r = (1,1,1) + (a,b,a+b),      z = (a,b) ∈ 𝔽₄².

Then r·s = 1 + det(z,w), with w the corresponding point for s.
An orthogonal pair gives det(z,w) = 1, and its third frame point
is z+w. This follows by solving the two determinant equations.
The point z = 0 belongs to no such pair.

Choose ω in 𝔽₄ with ω²+ω+1 = 0. Take the quadratic form

    Q(a,b) = a² + ab + ω b².

It vanishes only at the origin since t²+t takes just the values
0 and 1 in 𝔽₄. Select precisely Q = 1. For a frame the three
values are A,B,A+B+1 and all are nonzero. Any repeated value
forces the third value to be 1. All distinct is impossible,
since the sum of the three nonzero field elements is 0.
Two ones would give three ones. But on the basis z,w the form
would then be s²+st+t², which vanishes at (ω,1). This proves
exactly one selection per frame, and at most one on **every**
perpendicular pair by completing it in the residue plane.

We can make each point z ≠ 0 selected with probability 1/3 by
precomposing Q with a uniformly random determinant-one matrix.
These matrices act transitively on the nonzero points and preserve
the frames. A fixed frame gives the probability. In particular
**any two points can simultaneously be left unselected**.

The unrestricted global reduction would therefore colour X,
proving the assertion for every frame in the theorem. Over 𝔽₂
there is an even simpler proper three-colouring of the points in
frames. The three nonzero z give three different coordinate axes
r. The other vector (1,1,1) has no perpendicular unit vector
over this field.

## 3. Patching the local colourings

Complete each edge of X to an orthonormal frame. Keep an edge
index even when different edges specify the same frame.
For q = 2,4 put two frames in one class if their transition
matrix has entries in O reducing into 𝔽_q. This is an equivalence
relation by multiplication and transposition. Changes of signs
and order are harmless.

When the frames share an axis v, the transition in the remaining
plane has squared entries c and 1−c, where c = c(x,y) for the
neighbours defining the edges. Therefore a pivot is exceptional
exactly when it occurs as an **edge endpoint** in two or more
classes. We count a vertex in a class only as an edge endpoint.
Every geometric triangle belongs to a single class.

In a class choose any one of its frames as reference. Section 2
colours all endpoints of that class at once. If there are at most
two exceptional pivots, each class can leave both of them off.
These selections agree on their overlaps and hence colour X.
This proves the bound for q = 4.

For q = 2 each class has a proper three-colouring, unique for
this construction up to permuting the colours, by the reduced
coordinate axes. Two different classes can share vertices of
**only one colour** in each. Indeed, suppose unit rays x,y
occur in both and have distinct colours in the first. Their
reduced dot product is zero, so they have distinct colours in
the second as well. The matrix with columns x,y,x×y expressed
in either frame is integral with permutation reduction. Its
determinant 1−c(x,y) is a unit. Comparing the two matrices puts
the frames in the same class, a contradiction.

If no class sees all three colours on its exceptional vertices,
choose a missing colour in each. This selects none of the
exceptional vertices, hence gives a colouring. If some class
sees all three and contains every exceptional vertex, select one
of its colours. Every other class sees at most one colour on its
shared vertices, with all their prescribed bits equal, so can
agree. Thus there must be at least four exceptional vertices.

The argument so far is by hand and independent of criticality.
It also shows that for each q no component after deleting the
exceptional vertices can dominate X. All edges incident to that
component lie in one class and a dominating component would
allow one reduction for the entire system.

## 4. A ring condition, and what one more square root can change

Delete from consideration the angles at any set D of pivots.
Keep the rays themselves. Form the ring

    A = ℤ[c(x,y) : x,y have a common neighbour in X outside D].

Let U be this list of local squared cosines. Then

    1 ∈ (2, u^q − u for u ∈ U) in A                             (2)

for q = 4 if |D| ≤ 2, for q = 2 if |D| ≤ 3, and for q = 2
if |D| ≤ 5 through order 31. Otherwise take a maximal ideal
containing the displayed ideal. A valuation ring of ℝ dominating
the localization of A there would contradict §3 or 069b.
Equivalently **no ring map A → 𝔽_q exists**. Indeed in the
residue field of such a maximal ideal all generators would lie
in the field with at most q elements defined by t^q = t.

Suppose that at every place above 2 of the intrinsic field
F = ℚ(c(x,y) : x,y ∈ X) the residue field is contained in 𝔽_q.
Then the same proof starting just with a maximal ideal over 2
gives the stronger conclusion

    1/2 ∈ A.                                                      (3)

The denominator is intrinsic. Even after discarding all the
measurements at D, an **integer polynomial** in the remaining
local squared cosines equals one half. This does not require
one of the actual angles to be 45 degrees.

Here are two ways to obtain the q = 4 hypothesis.

* In a ray-critical system through 31 delete a vertex of least
  basis multiplicity and use any colouring. If the squared
  cosines among the 1s are rational, [064i](../island-skeleton/064i-one-square-root.md)
  gives [F:ℚ] ≤ 2. More generally if their field L has a place
  with residue field 𝔽₂, **every** place above that one in F
  has residue degree at most two. This follows by lifting
  residue-linearly independent elements and dividing a proposed
  L-relation by a coefficient of smallest valuation. The
  three-denominator conclusion applies at all these places.
* Even **one rational row** c(v,−) suffices when deleting v
  leaves the graph connected, by [049e](../fields/049e-one-row.md).
  In that case F/ℚ is multiquadratic. At a prime P above 2 the
  residue field has degree at most two, regardless of the total
  degree. To see it, lift any nonzero residue a to an algebraic
  integer b vanishing at all other primes above 2 by the Chinese
  remainder theorem. The polynomial with roots σb over all
  automorphisms σ has integer coefficients. Its reduction has
  a² as a root, so some σb reduces to a². Necessarily σ fixes P,
  since otherwise σb reduces to zero. On residues σ² is the
  identity and hence a⁴ = a.

In particular for a real quadratic F = ℚ(√d), d squarefree, the
possible loss from six to three in the denominator count occurs
only for d ≡ 5 modulo 8, where 2 is inert. Indeed the ring of
integers modulo 2 has generators satisfying t² = d when d ≡ 2,3
modulo 4, and t²−t+(1−d)/4 = 0 when d ≡ 1 modulo 4. Only the
last polynomial with odd constant is irreducible modulo 2.
In the **ramified √2 case** the residue field stays 𝔽₂ even
though the value group changes.

## 5. Examples

Run `python3 -B pivots.py`. The [check](pivots.py) uses the
rings ℤ[t] with t^d = 2 for d = 1,2,3. Valuations normalized
to give t value 1 evaluate a polynomial of degree less than d
by its least term, since nonzero terms have distinct values
modulo d. The last column counts rays having at least one
nonintegral squared coordinate in a basis, over the actual
bases of the example.

| Example | Bases | Edges | Frame classes | Exceptional pivots | Rays with a denominator |
|---|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | 17 | 71 | 4 | 17 | 14–19 |
| Peres 33 | 16 | 72 | 10 | 21 | 18–26 |
| Cubic 39 | 16 | 87 | 7 | 21 | 9–30 |

These counts leave room to strengthen the theorem. Neither
(2) nor (3) forces rationality or gives a lower bound of 31.
For a placement with a large residue field, angles reducing
outside 𝔽₄ can witness (1) with no denominator.
