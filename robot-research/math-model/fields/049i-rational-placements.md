# Which real KS graphs admit rational rays?

We work in real dimension three. A **rational ray** has a nonzero
representative in ℚ³, equivalently a primitive integer representative.
Its unit vector may have irrational coordinates. A placement of a
graph here preserves distinctness and the full set of right angles.

**Open here.** Does every minimum real KS graph on at most 31 rays
admit some rational placement? The known 31-ray example does.
We have neither forced rationality for every such graph nor found
a counterexample through 31. The 33-ray Peres graph shows how close
one can come to the proposed cutoff while needing irrationality in
**every** placement.

This note separates a rotation of one placement from a change of
placement, and gives a number-field descent criterion in §3.
For one intrinsic number field F it may improve the two square
roots of [049b](049b-the-field-of-squared-cosines.md) to one or
none. We do not have a bound of two on the degree of F over ℚ.

## 1. The exact rationality question

For a placement X put

    c(x,y) = (x·y)² / ((x·x)(y·y)),      F = ℚ(c(x,y) for x,y ∈ X).

The following are equivalent for a **finite real KS graph**, with
the same quantifier on placements throughout.

1. Some placement has rational projective rays.
2. Some placement has F = ℚ.
3. Some placement has rational projective cross ratios, including
   the pencils of lines in [049d §4](049d-real-embeddings-and-one-generator.md).
4. Some placement has rational determinants of the frame transition
   tables of squared cosines in [067b](../frame-cubics/067b-the-field-from-determinants.md),
   provided every ray belongs to a basis and has at least three
   neighbours. Those two conditions hold for ray-critical graphs.

In fact the equivalences hold for a **fixed** placement if item 1
allows a rotation. Rational coordinates imply rational squared
cosines by the displayed formula. For the converse 049b §2 puts
all closed-walk projector traces in F. These are precisely the
invariants required by the existing
[`Fields.rational_system`](../../lean-structure/Fields/Main.lean)
theorem. It gives simultaneous integer representatives after
rotation. Items 3 and 4 follow from the field equalities in
049d and 067b. For item 4, seven complete rows suffice. By
[067i](../frame-cubics/067i-seven-listed-bases.md) the reference
rows can be actual required bases. The columns may include
completions of extra pairs. A single seven by seven block does
not suffice, as [067c](../frame-cubics/067c-a-square-class-and-peres.md)
shows.

Even for Conway–Kochen 31 the coordinate ratios in a prescribed
basis can generate a field of degree four. That basis has been
required to become the standard unit axes. If the rotation can be
chosen freely the minimum degree for Conway–Kochen is one.

## 2. What always exists

All finite real perpendicularity graphs have **some algebraic
placement** by real closed field transfer, as in 049b §5. One
can insist on every originally nonzero inner product remaining
nonzero. Thus, for the existence problem, one can work with a
number field F. Its degree can depend on the graph.

For every real embedding of F, the conjugate angle table is
again realised by a placement of the very same labelled graph.
This is [049d §1](049d-real-embeddings-and-one-generator.md).
Thus an irrational element in an intrinsic field of one placement
can produce several alternatives. This by itself does not exclude
a different component of the real solution set with rational
coordinates.

If all placements are congruent with labels fixed, F has odd
degree and exactly one real embedding. If it is also totally
real it is rational. These are two separate hypotheses.
Neither uniqueness nor total reality is presently established
for all minimum systems.

## 3. Free choice of rotation over a number field

**Proposition.** Suppose a given real KS placement has a number
field F of squared cosines. It can be rotated to have projective
coordinates over **F or one quadratic extension of F**. If F has
just one prime over 2 then F itself suffices. The exact criterion
below also decides the case of several such primes.

Choose any actual orthonormal basis b₁,b₂,b₃ and unit interior
u in X. In the scaled frame uᵢ bᵢ all rays are defined over F
with metric

    D = diag(c(u,b₁), c(u,b₂), c(u,b₃)).

This is 049b. Write I for the standard three-square form.
At each finite place v of F above 2 compare D and I for
**isotropy**, meaning whether the quadratic form has a nonzero
zero over the completion Fᵥ. Let J be the set of places above
2 where the two answers differ. Then

* |J| is even,
* **a rotation over which every ray is defined over F exists
  exactly when J is empty**,
* if J is nonempty, every finite real coordinate field K of
  this placement has even degree over F. A quadratic K works
  precisely when none of the places in J splits in K.

Here a coordinate field K is a subfield of ℝ containing the
homogeneous coordinate ratios in some frame. It contains F.

### Reduction to quadratic forms

Over K containing F we need exactly that D be **similar** to I,
that is, that some invertible matrix A over K have AᵀA = λD
for a scalar λ. It is necessarily positive in the given embedding.
Such an A gives the required isometry upon rescaling, with an
overall minus sign if necessary to get a rotation. Conversely
consider the images of the three scaled frame vectors under a
successful rotation. Each is a real multiple of a K-vector.
Their sum also represents a K-ray, since their sum is the image
of u. Expressing it in this basis of three K-vectors shows that
the three multipliers have pairwise ratios in K. Dropping one
common multiplier gives A.

### Local comparison and descent

We use the classification of ternary forms up to similarity
by quaternion algebras and the isotropy criterion in
[Voight, Chapter 5, Theorems 5.2.5 and 5.4.4](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_5).
The associated algebra is split exactly where the form is
isotropic. By the
[global classification, Theorem 14.6.1](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_14),
a ternary form over a number field is determined up to similarity
by its finite set of anisotropic places, which has even size.
Under extension an anisotropic place stays anisotropic precisely
at the places above it of odd local degree, by
[Proposition 13.4.4](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_13).

At all real places D is positive definite by 049d, just like I.
Both are isotropic at complex places. At every odd finite place
D is isotropic by the repository's
[odd-prime colouring theorem](../../lean-structure/Fields/Main.lean)
applied over F. An anisotropic place there would colour even
the whole space of F-rays. The standard form I also has no
such place, for instance by the same theorem applied to
Conway–Kochen 31 over F. Thus the symmetric difference of
the anisotropic sets is exactly J. The classification gives
its even size and the equivalence over F. For computation,
I is anisotropic at a place above 2 exactly when the local
degree over ℚ₂ is odd, by the local result and the three-square
form over ℚ₂.

Over a finite extension K the two sets agree exactly when **all**
local degrees over members of J are even. For any one such place
the local degrees sum to [K:F]. For quadratic K the condition
means precisely nonsplitting. To see existence when J is nonempty,
use the Chinese remainder theorem in the ring of integers of F to
choose d having valuation one at every member of J. Prescribe
a nonzero class of each prime ideal modulo its square. Adding
a sufficiently large positive rational integer divisible by
all those squares makes d positive at every real embedding.
Then K = F(√d) is quadratic and has local degree two over
each member of J. This proves the proposition.

This proof uses the standard global classification. The rational
case in §1 is already available in Lean independently. No example
requiring an extra quadratic step **with free rotation** is asserted.

## 4. Where the small-order results enter

These conclusions concern any particular placement through 31.
For a rational graph certificate they can reduce the data one
needs to force by the graph.

* [049j](049j-two-forced-halves.md) finds a path of length three
  where the graph forces the two distance-two squared cosines to
  be halves. If its four vertices generate by common perpendiculars
  then **the graph has a unique integer placement up to isometry**,
  assuming it is realisable. If the closure meets every basis,
  n−13 vertices suffice by [051s](../connectivity/051s-at-most-one-zero.md).
  A smaller such closure puts all coordinates in a rational or
  quadratic field at minimum order. This last result needs
  minimum cardinality.
* [064i](../island-skeleton/064i-one-square-root.md) takes any
  ray in the fewest bases of a ray-critical graph. Delete it and
  use any colouring. The field of squared cosines on the
  **selected rays alone** gives F up to one square root.
  In particular for a labelled-rigid graph, rationality on one
  such selection suffices. Through 30 rays and fourteen geometric
  bases, [064f](../island-skeleton/064f-generating-islands.md)
  supplies generating islands needing no further test.
* [049e](049e-one-row.md) gives F from the squared cosines to
  **any one ray** up to a multiquadratic extension, by connectivity
  after deletion. In odd degree any such row suffices exactly.
  The one-square-root bound above is for a deletion selection,
  and need not be assumed for this single-row method.
* Several conditions force Conway–Kochen 31 itself. These include
  [at most fourteen interior rays in some frame](../interior/047f-fourteen-interiors.md),
  [three bases at a ray with just four untouched](../single-centre/024c-conway-kochen-rigidity.md),
  [equal smaller coordinate products](../powers/050-powers-of-two.md)
  at all perpendicular interior pairs in some frame, and
  [one orbit](../frame-skeleton/061b-the-markov-orbit.md) for all
  interiors. These are sufficient conditions. A hypothetical
  irrational minimum through 31 must avoid all of them.

For the distinction between placements and graphs, compare two
controls. [049k](049k-deleting-two.md) proves that Conway–Kochen
31 remains rigid even after any one vertex or edge deletion.
[049j §3](049j-two-forced-halves.md) proves from the graph that
Peres 33 has two labelled real placements, both with F = ℚ(√2).
Consequently **there is no rational placement of that graph**.
In contrast [049c](049c-arbitrary-fields-and-a-motion.md)
and [049d §2](049d-real-embeddings-and-one-generator.md) give
a fixed ray-critical graph on 50 rays admitting rational
placements and also placements with any prescribed real number
field. Finding an irrational table on a new graph would leave
the existence question to be checked.
