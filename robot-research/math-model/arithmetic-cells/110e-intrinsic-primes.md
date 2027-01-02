# Which primes are really needed?

The single-prime theorem [110d](110d-any-single-prime.md) is
stated using a common coordinate system. Here is an intrinsic
version and a reduction to a few rows of the Gram matrix. We
then apply them to the mixed pentagons of [081f](../turn-fields/081f-three-pentagon-shapes.md).

## 1. Clearing a prime simultaneously

Take finitely many rational vectors x of positive squarefree
squared lengths dₓ in the ordinary three-dimensional metric.
Only the lines and the specified lengths matter. Write c(x,y)
for the squared cosine, so that

    dₓ dᵧ c(x,y) = (x·y)².

**Proposition, by hand.** For any set of primes S, a common
rational orthogonal transformation puts all these vectors in
ℤ[S⁻¹]³ exactly when all the numbers on the left lie in
ℤ[S⁻¹]. In fact every prime with integral Gram matrix can
be cleared without introducing any other prime.

At 2 all the vectors are already integral locally. A primitive
integer triple has squared length of order zero or one at two,
by reduction modulo four. At an odd prime q define the level
of x to be the least a ≥ 0 for which qᵃx is q-integral.
If x has positive level a, the reduction of qᵃx is a nonzero
isotropic vector. When all dot products are q-integral, all
positive-level vectors give the **same isotropic line** ℓ,
since their leading vectors are mutually perpendicular modulo
q. Every level-zero vector reduces into its perpendicular plane.

Change to orthonormal coordinates in the neighbour lattice for
ℓ from [110c §1](110c-large-primes.md). The lattice argument
there works for every odd q. The matrix and inverse are
integral away from q. All positive levels fall by one and all
zero levels stay zero. Indeed every qᵃx with a > 0 has norm
squared divisible by q² and gives a lift of ℓ, so qᵃ⁻¹x belongs
to the new lattice locally. The reverse level change is at
most one. Iteration clears q, and we need to process only
finitely many primes. Necessity follows by taking dot products.

In particular define

    bad(X) = {q prime : v_q(c(x,y)) < −v_q(dₓ dᵧ)
                        for some x,y}.

These are precisely the unavoidable primes. A denominator of
c by itself can just come from the two lengths. If the test
fails, the deficit is at least two by the square identity.

For a real KS family with rational squared cosines one can
rotate to rational directions by
[049i](../fields/049i-rational-placements.md). For a ray-critical
family the squarefree labels dₓ are intrinsic by
[081](../turn-fields/081-five-norm-classes.md). If these are
1,2,3,5,6 and |bad(X)| ≤ 1, [110d](110d-any-single-prime.md)
gives **at least 31 rays, equality only Conway–Kochen**.
This conclusion uses the finite checks in that series.

## 2. A row and its consequences

For odd q call a length d **nonsplit** if q does not divide d
and −d is a nonsquare modulo q, and **singular** if q divides d.
The remaining case is called split. Three observations will be
useful.

* A nonsplit vector x can first be moved to level zero, even
  without any hypothesis on the other rays. In these coordinates
  y has level zero **exactly** when x·y is q-integral. Indeed
  the perpendicular plane of the reduction of x contains no
  isotropic line. In an orthogonal basis its determinant is d
  up to squares and the binary form is isotropic just when
  minus that determinant is a square. Thus for positive level
  b of y the dot product x·(qᵇy) is a unit.
* If x is singular and at level zero, all perpendicular y
  are at level zero. Otherwise z = qᵇy for positive level b
  would reduce to a multiple of x, so z = kx+qu with k a unit.
  From z·x = 0 we get z·z ≡ −k²dₓ modulo q², impossible by
  squarefreeness.
* If x has largest level in a family, descending to level
  zero for x puts **all its perpendicular neighbours** at
  level zero too. While x is positive, positive neighbours
  descend with it and level-zero ones stay at zero, by the
  same argument as §1 applied separately to each pair.

Thus in the presence of a nonsplit label, one fixed row suffices
for the test at q. For each of its entries, the test also
recovers the exact level of the other ray in the coordinates
normalised at this row.

## 3. Two primes, two component tests

Now take a ray-critical uncolourable family with representatives
in ℤ[1/15]³ of squared lengths A = 1, B = 5, C = 2, D = 6,
W = 3. Use all geometric pairs and bases. The tests below use
only this arithmetic assumption and criticality. All five
labels occur by 081. By [081c](../turn-fields/081c-equality-at-five-classes.md)
the basis types are AAA, ABB, ACC, WCD. In particular every
B occurs in ABB, every D and W in WCD, and the only possible
neighbours of A are A, B and C.

| q | nonsplit | singular | split |
|---|---|---|---|
| 3 | A | D,W | B,C |
| 5 | C,W | B | A,D |

Here a component on a list of labels means a component of the
**induced perpendicularity graph**, counting isolates. Normalise
at one nonsplit row for the prime as in §2. Use only a rational
rotation integral away from that prime.

**At 3** it is enough to test one vector in every A component
and one in every D,W component for level zero. Indeed §2
propagates level zero through those components and then to
every B and C by their bases.

One may omit a D,W component if one W in it has two C neighbours
already known to be at level zero. For these lengths and coordinates
the two C neighbours have dot product ±1, as shown below. Their
cross product has squared length three and gives the W vector
up to sign, so it too has level zero.

**At 5** test just one vector per B component and one per C,W
component. Level zero propagates to all B,C,W, then to D by WCD.
If any positive levels remain, choose a ray x of largest level.
It is an A and every neighbour is an A, since neighbours of
level-zero B and C have level zero.

Descend at 5 for x. Now x and all its neighbours are rational
unit vectors over ℤ[1/3], by the third observation of §2.
Descend for x at 3. Since its length is nonsplit there,
its neighbours are then all integral too. In integer unit
vectors only two distinct lines can be perpendicular to x.
This contradicts minimum degree three. Thus the test at 5
really does suffice, even for A components with no direct
contact with the tested vectors.

For the assertion about the two C neighbours, W is singular at
3 and nonsplit at 5. Descending for W at each prime therefore
makes its whole star integral. Two distinct C neighbours cannot
be perpendicular, since WCC is not a basis type. Their integer
dot product is ±1, as required.

In fact every D,W component has some W with two C neighbours.
Otherwise delete that component and colour the rest. Set every
deleted D to zero and every deleted W to the complement of its
unique C neighbour. There is such a neighbour by WCD, and only
C or D can be perpendicular to W. This extends the colouring.

**Consequence.** In any counterexample through 31 other than
Conway–Kochen both of the following must hold, for **every**
choice of the tested representatives.

* For any fixed A ray, its row of squared cosines sees a
  denominator divisible by 9 at a tested A or by 27 at a
  tested D or W.
* For any fixed C or W ray, the row sees a denominator divisible
  by 25 at a tested C or W or by 125 at a tested B.

This follows from §§1–2 and 110d. In particular at 3 a connected
A graph with all C's touching A suffices to rule out a
counterexample. The two rows need not belong to the same basis.

## 4. Turn rank in the two-prime family

In the setting of §3, **turn rank four is automatic**. Indeed
consider two neighbours y,z at a pivot x, in distinct frames.
The rational trace

    T = 4c(y,z)−2

has no prime denominator outside 3 and 5, since 4 clears the
possible factors of two in dᵧ d_z. At a nonsplit or singular
prime for x the trace is integral too. To see this first put
x and its neighbours at level zero by §2. For nonsplit x
neither neighbour can have singular length. For singular x,
if one neighbour has singular length, it reduces to a multiple
of x. Thus y·z is divisible by q, enough even if both lengths
are singular.

So each trace has at most one possible prime denominator,
5 for A,D and 3 for B,C. At W the trace is integral. By
[081b §4](../turn-fields/081b-four-independent-angles.md)
the phase z = exp(2iθ) belongs to ℚ(√−dₓ), has norm one
and satisfies z+1/z = T. At a fixed label these phases
therefore have rank at most one modulo roots of unity.
For any product of phases and inverses at that label,
the trace is again rational by conjugation, and integral
at all other primes since each factor and inverse is integral
there by the trace identity. Choose one valuation over the
possible bad prime q, with v(q) = 1. Its value on any product
with nonzero value is an integer since its negative absolute
value is the valuation of the trace. In the kernel the trace
is integral at q too. An integer trace in [−2,2] gives a
root of unity.
At W all phases are torsion. This proves the upper bound
four and 081b gives equality.

## 5. The mixed pentagon test works in both directions

Suppose a ray-critical family with rational squared cosines
contains a mixed pentagon W C A B D as in
[081f](../turn-fields/081f-three-pentagon-shapes.md).
All comparisons refer to this fixed arrangement, allowing a
common isometry. The following are equivalent.

1. The turn rank is four and the squared cosine X at its
   C position is 1/3.
2. It can be rotated to simultaneous representatives with squared
   lengths 1,2,3,5,6 in ℤ[1/15]³ as in §3.

For 1 ⇒ 2, the squared cosine at A is X/(3+X) = 1/10.
Its square class is 2a for the squarefree B label a, so
a = 5. In 081f §2 the two trace denominators V,N are 3,5.
Every turn at a fixed label has either integral trace or
one whose denominator is supported on that same prime,
by the rank assumption. At W the trace is integral.

Fix any prime q > 5. Every transition between frames
sharing a ray therefore has integral squared entries at q.
The frames are connected by such transitions since the ray
graph is connected. Multiplying transitions, using an
extension of the valuation for the unit representatives,
shows all squared cosines integral at q. Section 1 gives
the desired simultaneous placement.

Conversely §4 gives rank four. Compare the phases at A and
C in this mixed pentagon with those in the known 31-ray
example. The combined groups still have rank at most one
per label, by exactly the proof of §4, since both systems
use the same primes and lengths. Therefore the comparison
in 081f §3 applies to the two pentagons. It uses only these
rank-one relations and the formulas for the two pentagons.
It gives equal X, proving 2 ⇒ 1.

The two-prime family in §3 itself need not be assumed to have
a mixed pentagon. The test reduces the remaining small-order
problem there to genuinely simultaneous denominators at 3 and
5. It does not settle that remaining case.
