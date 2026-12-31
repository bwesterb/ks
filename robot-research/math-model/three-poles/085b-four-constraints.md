# Four tests suffice for fitting a frame, sharply at 45°

Here is a way to use the frame from [085](085-three-perpendicular-poles.md)
without working in a nonlinear search space. It also gives a sharp
Helly theorem for certain open subsets of the rotation group.

Take a finite list of unit **vectors** xⱼ in real dimension three,
each with a label iⱼ ∈ {1,2,3}. Put c = 1/√2. Each test is

    fⱼ(R) = xⱼ · R eᵢⱼ > tⱼ,             c ≤ tⱼ < 1.               (1)

Here the eᵢ are the three coordinate vectors. A frame is a rotation
R in SO(3). All inequalities are strict.

**Theorem.** The following conditions are equivalent.

1. One frame passes all the tests.
2. An average of frames, with arbitrary nonnegative weights summing
   to one, passes all the tests.
3. Every sublist of at most **four** tests admits a frame.

If at least two labels occur, the space of passing frames is empty
or contractible. The number four is best possible, even for two
labels. For **every** common threshold between 0 and c, both
implications back to 1 can fail, even together, on five tests.

These results apply after choosing signs. Section 5 explains why
in the application to KS there is just one sign choice to test,
up to symmetries. The four tests in the conclusion retain those
signs. In particular we cannot drop the signs and reverse them
independently in each small sublist.

## 1. An exposed face of the convex hull

Write K = conv SO(3). Every W in K is a contraction. Use the
matrix inner product ⟨S,W⟩ = tr(SᵀW).

**Lemma.** Take a positive weighted sum of the tests' linear forms

    ⟨S,W⟩ = Σⱼ pⱼ fⱼ(W),       pⱼ > 0,       Σⱼ pⱼ = 1.

Suppose it is maximised over K at W and every fⱼ(W) > c. If at
least two labels occur then W is the unique maximiser and is a
rotation.

To prove this, use a singular value decomposition with both
orthogonal factors proper. The diagonal is (a,b,d) with
a ≥ b ≥ |d|. On rotating coordinates the objective on a rotation
with unit quaternion (x,y,z,w), scalar last, is

    a+b+d − 2[(b+d)x² + (a+d)y² + (a+b)z²].

Thus the maximum is a+b+d. When b+d > 0 the only maximising
rotation has x = y = z = 0, giving the conclusion also on K.

Suppose now d = −b. The maximum a exceeds c. Write sᵢ = S eᵢ,
and let mᵢ be the total weight of label i. We have

    ‖sᵢ‖ ≤ mᵢ,        sᵢ · W eᵢ ≥ c ‖sᵢ‖,                         (2)

with strict inequality in the latter for every used label.
If a = b then Σᵢ ‖sᵢ‖ = 3a > 1, impossible. So a > b.
Let v and u be leading right and left singular vectors with
Sv = a u. All maximising rotations take v to u by the quaternion
formula, so Wv = u and Wᵀu = v. Set lᵢ = (v·eᵢ)². Then

    ‖sᵢ‖ = √(a²lᵢ + b²(1−lᵢ)),
    sᵢ · W eᵢ ≥ a lᵢ − b(1−lᵢ).                                  (3)

For the second inequality split eᵢ along v and v⊥. Its component
in v⊥ has length √(1−lᵢ), and S on v⊥ has norm b.

If every lᵢ ≤ 1/2, summing (2) gives

    a > c Σᵢ ‖sᵢ‖ ≥ c a Σᵢ √lᵢ ≥ a,

since √lᵢ ≥ √2 lᵢ. Thus relabel so l₁ > 1/2. Write
p = l₂+l₃ < 1/2. Subtract the estimate (3) at 1 from the maximum
a and use (2) on the other two labels. At least one of them is
used. We obtain

    (a+b)p ≥ Σᵢ₌₂,₃ sᵢ · W eᵢ
           > c (‖s₂‖ + ‖s₃‖)
           ≥ c (a√p + b)
           ≥ (a+b)p.

The penultimate step follows by concavity in (l₂,l₃), taking
the minimum at (p,0) or (0,p). This proves the lemma.

## 2. Passing from an average to a single frame

Assume 2. For one label, normalise the corresponding column of
the average and complete it to a rotation. With at least two
labels, maximise

    Σⱼ log(fⱼ(W)−tⱼ)

over W in K satisfying (1). The maximum exists by compactness
and divergence to −∞ at a zero margin. At a maximiser the
derivative toward any other point of K is nonpositive, since a
short initial segment is feasible. Thus this W maximises the
linear form given by the derivative. Its weights are proportional
to 1/(fⱼ(W)−tⱼ). The lemma proves W is a rotation. It is also
the unique maximiser of the log sum by the supporting tangent
inequality for a concave function. This works unchanged with
arbitrary positive coefficients on the logarithms.

There is a small convex test for 2. Let Aᵢ(q) be the ith column of
the quaternion rotation multiplied by ‖q‖². Form the symmetric
4-by-4 matrices Hⱼ by

    qᵀ Hⱼ q = xⱼ · Aᵢⱼ(q) − tⱼ ‖q‖².

Condition 2 is equivalent to existence of a positive semidefinite
matrix Z of trace one with tr(Hⱼ Z) > 0 for each j. Indeed,
decompose Z into a mixture of unit q qᵀ. This description of
the convex hull is standard, see
[Saunderson, Parrilo and Willsky](https://arxiv.org/abs/1403.4914).
The argument above supplies exactness for tests (1).

Equivalently, **a failure has a certificate** of the form

    pⱼ ≥ 0,         Σ pⱼ = 1,         Σ pⱼ Hⱼ ⪯ 0.                (4)

Separate the compact convex set of attainable vectors of traces
from the strictly positive orthant. The separating functional
must be nonnegative and have supremum at most zero on the
attainable vectors. Evaluate it on rank-one Z to obtain (4).
The matrix can be singular. Section 4 will show one may always
take at most four nonzero weights.

## 3. Contracting the space of frames

Assume at least two labels are used, with nonempty solution set
F in SO(3). Fix R₀ in F. For R in F, 0 ≤ s ≤ 1, set

    V = (1−s)R + sR₀,         yᵢ = V eᵢ / ‖V eᵢ‖

for every used label i. These columns have norm above c before
normalisation because some test on each of them passes at V.

For 0 < s < 1 define the contraction by taking the unique
maximiser in K of

    Σᵢ log(yᵢ · W eᵢ − c) + s(1−s) Σⱼ log(fⱼ(W)−tⱼ),            (5)

on its domain of positive margins. V witnesses feasibility.
Section 2 applied to this enlarged list shows the maximiser is
a frame in F. It varies continuously. Indeed for converging data
in the interior, compactness gives subsequential limits. Comparing
to a fixed strictly feasible competitor at the limit excludes zero
margins. Comparing to every such competitor then gives optimality
and uniqueness at the limit.

At s = 0 use R and at s = 1 use R₀. Continuity here follows by
comparing (5) with R or R₀ respectively as s tends to the endpoint.
Each term of the first sum is bounded above by log(1−c). The
competitor tends to this upper bound in every term, with the
weighted second sum tending to zero. The second sum is always
nonpositive. Thus the maximising frame must match every used
column at the endpoint in the limit. Two columns suffice. This
also handles variation of R while s tends to an endpoint in F.

## 4. A Helly theorem despite the circle fibres

Use ordinary homology with rational coefficients. We use the
[nerve theorem](https://arxiv.org/abs/2203.03571) for finite good
open covers and for covers of finite simplicial complexes by
subcomplexes with contractible nonempty intersections. We also
use Mayer–Vietoris and the vanishing of top homology for connected
noncompact manifolds, as in
[Hatcher, chapters 2 and 3](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html).

Suppose a minimal infeasible list has k ≥ 5 tests. Let Oⱼ be the
open set of rotations passing test j. All proper sublists are
feasible. If there is only one label, intersect the open half
spaces on its column with the closed unit ball. Normalisation
preserves the tests. Ordinary Helly in dimension three gives
a contradiction.

Partition the indices into two nonempty groups A and B by taking
all tests of one label in A, and the rest in B. Put

    U = ⋃_{i∈A} Oᵢ,        V = ⋃_{j∈B} Oⱼ.

Both U and V have zero homology in degrees ≥ 2. To see it for
one label, its caps on the sphere share a point p, and their
union contracts to p along shortest arcs in the caps. It avoids
−p, so the circle bundle of rotations over it is trivial. Use
the shortest rotation taking p to each point to give a section.
The union for this label is homotopy equivalent to a circle.
If V has two labels, split it into two such unions. Their
intersection has a good open cover by all pairwise intersections
with one test of each label, by §3. They have a common point,
so the nerve is a simplex. Mayer–Vietoris gives the assertion.

On the other hand U ∩ V has a good open cover by Oᵢ ∩ Oⱼ with
(i,j) in A × B. Indeed every nonempty intersection uses at least
two labels, so §3 applies. Its nerve consists of the subsets of
A × B which miss at least one row or column. This follows exactly
from minimal infeasibility.

This nerve has the homotopy type of the sphere of dimension k−3.
For group sizes a,b ≥ 2, cover it by the full simplices missing
one specified row or one specified column. All their nonempty
intersections are simplices. The new nerve consists of choices
omitting at least one row index and at least one column index.
It is the join of the two simplex boundaries of dimensions
a−2 and b−2, a sphere of dimension a+b−3. For a = 1 or b = 1
the original nerve is already the boundary of the simplex on
the larger group.

Since k−3 ≥ 2, Mayer–Vietoris gives

    H_{k−2}(U ∪ V) ≅ H_{k−3}(U ∩ V) ≅ ℚ.

This is impossible for k ≥ 6 by dimension. For k = 5, the union
is a proper open subset of SO(3). A single test has Haar measure
(1−tⱼ)/2 and 5(1−c)/2 < 1. No component is compact, since it
would be open and closed in SO(3). Its third homology is zero,
also a contradiction. This proves 3 implies 1.

## 5. Using unoriented rays in KS

Suppose we want one common orthonormal frame for three disjoint
classes of rays, with label i requiring absolute projection above
c on column i. Assume there is a basis with one ray per label,
as happens with at least nine bases in [085](085-three-perpendicular-poles.md).

* Within each class orient towards its proposed pole. The mutual
  inner products must all be positive by the strict angular bound.
  Thus, up to reversing a whole class, the signs are forced by
  making every ray agree with the first. Check every pair.
* Require the determinant of the labelled basis in label order
  to be positive, reversing one class if necessary. Any solution
  by signed columns then has positive determinant. Indeed, relative
  to that basis the trace exceeds 3c while an improper orthogonal
  matrix has trace at most one.
* Apply the theorem to those oriented classes. Conversely an
  unoriented solution can be signed to have all these positive
  projections by reversing entire poles. The trace argument
  makes the resulting map a rotation.

For three one-failure selections in an uncolourable family, hitting
all the selected rays suffices. No pole can also hit the missing
basis since its selected rays are independent.

There is a useful scalar test for any three oriented unit vectors
a,b,d taken one per label in that order. Write

    L = (a·b)² + (b·d)² + (d·a)²,         Δ = det[a b d].

A necessary condition at 45° is

    4L − 12√2 Δ < 39/4.                                          (6)

Indeed for S = [a b d] the maximum of ⟨S,R⟩ must exceed 3c.
Use signed singular values α ≥ β ≥ |γ| as in §1. The four
quaternion eigenvalues are α+β+γ and its variants with two
signs flipped. Each of the latter is at most α ≤ √3 < 3c.
Their characteristic polynomial, by expansion, is

    (λ²−3)² − 4(3−L) − 8λΔ.

Here α²+β²+γ² = 3 and the sum of their pairwise squared
products is the sum of squared cross product lengths, 3−L.
The polynomial must be negative at 3c, giving (6). A small
positive determinant can fail the test as well as a negative one.
[085c](085c-which-triples-fit.md) gives exact examples of both.

## 6. Sharpness

**Four constraints can be necessary.** Fix any c ≤ t < 1.
Set h = √((1−t²)/2) and use the four unit vectors

    label 1       t e₁ + h e₂ ± h e₃,
    label 2       t e₂ + h e₁ ± h e₃.

At the identity all scores are t. Their sum cannot increase
since its matrix S is positive semidefinite, with eigenvalues
2(t+h), 2(t−h), 0. Every three can be made strict by an arbitrarily
small rotation. The four derivatives in rotation-vector coordinates
are eᵢ × xⱼ, namely (0,∓h,h) and (±h,0,−h). Any three are
independent, so choose a velocity with those three derivatives
equal to one.

**Below c, both conclusions fail.** Fix 0 < t < c. Choose
0 < δ < 1/√6 with

    u = √(1−5δ²),          t = (u−δ)/√2,          η = 2δ.

The expression decreases continuously from c to 0. Put
w = (e₁+e₂)/√2, v = (e₁−e₂)/√2 and z = e₃. Use five tests

    label 1       u w − δ v ± η z,
    label 2       u w + δ v ± η z,
    label 3       z.

All vectors are unit. For t < r < 1 the average W fixing w and
multiplying w⊥ by r passes every test. Use equal rotations about
w through angles ±acos r. Its first four scores are (u−δr)/√2
and its last is r.

No rotation R works. Let a = z·Rz > t. Taking the worse of each
± pair, the mean of the two worse scores equals

    (u w·Rw − δ v·Rv)/√2 − (η/2)(|z·Re₁| + |z·Re₂|).

For a rotation v·Rv ≥ w·Rw + a − 1 by the diagonal quaternion
formula in these axes. Thus the mean is at most

    (u−δa)/√2 − (η/2) √(1−a²) ≤ (u−δ)/√2 = t,

since 0 < a ≤ 1 and η = 2δ. Deleting the last test permits a
half turn about w. Deleting any other test permits a small
rotation from the identity. The first four scores start at t
and their derivatives are (0,∓η,(u+δ)/√2) and
(±η,0,−(u+δ)/√2), any three independent. The last score starts
at one. Thus all four-test sublists pass.
