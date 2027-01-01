# Three endpoint contacts on a shortest obstructing arc

**Hand lemma.** Let F be a finite set of real rays in dimension
three. Seek a closed projective arc of width less than π/2 meeting
every plane n⊥ for n in F. The projective line is also free to
vary. Suppose such an arc exists and F spans three dimensions.
Then on **every shortest arc** with unit endpoints A,B oriented
so p = A·B > 0, after exchanging the endpoints if necessary,

* A is the common normal of two different members of F.
* B is perpendicular to a third member outside their span.
* Either B is the common normal of two members of F, or B is the
  normalised projection of A onto the third member's plane.

In particular at least three distinct contacts can be made by
the endpoints alone. With just three endpoint contacts and any
number of others in the interior, the projection alternative
always holds, even if both endpoints are common normals.

This gives a finite exact procedure for the shortest arc, including
an infeasibility test. It applies to omitted slots of required
bases with any number of prescribed rays, as in
[101za](101za-the-five-base-arc-bound.md).

## 1. Varying both endpoints

For each n in F the condition is

    (n·A)(n·B) ≤ 0.                                          (1)

Indeed the arc consists of the rays of nonnegative combinations
of A,B. If F does not span three dimensions a singleton arc works.
Otherwise maximise A·B on unit pairs satisfying (1). Compactness
and the hypothesis give an optimum with 0 < p < 1.

Call n active when (1) is tight. Suppose a nonzero vector v is
perpendicular to every active n. We can replace A by A+tv and
renormalise, for small t of either sign. Every active contact
persists and every other inequality has slack. The analogous
variation of B is also possible. Differentiating gives

    B·v = p(A·v),         A·v = p(B·v).

Thus v is perpendicular to both endpoints. Now moving both by
the same tv and renormalising increases their overlap to

    (p+t²|v|²)/(1+t²|v|²),

a contradiction. The active normals span three dimensions.
They lie in the union of A⊥ and B⊥, so at least two lie in one
of those planes. Take it to be A⊥. Another active normal is
outside that plane, proving the first two claims.

## 2. Computing the second endpoint

Fix any candidate A obtained from a pair of members of F.
In A⊥ form the convex hull of

    uₙ = A − n/(n·A)        for n in F with n·A ≠ 0.

Write B in the direction A+T with T perpendicular to A. The
remaining conditions (1) are precisely

    uₙ·T ≥ 1.

If the hull contains zero there is no such B with positive
overlap. Otherwise take the point x of the hull nearest zero.
Its existence and uniqueness follow by compactness and strict
convexity of squared distance. By differentiating along segments
starting at x we have uₙ·x ≥ |x|² for every n. Consequently

    T = x/|x|²

works. It is the unique shortest T since any feasible T has
x·T ≥ 1. Hence it gives the unique closest B to the fixed A.

The supporting line u·x = |x|² contains x. If two different
uₙ lie on this line then B is perpendicular to their two normals.
Otherwise x equals the sole uₙ on that line. In this case
A+T is in the span of A,n and is perpendicular to n, proving
the projection claim. The projection is nonzero since n parallel
to A would put zero in the hull. With only three active normals,
at most one was retained for this hull on its supporting line.

Thus for k = |F| one need examine at most k(k−1)/2 initial
rays A. Discard infeasible hulls and take the largest of the
remaining overlaps |x|/√(1+|x|²). If every hull is infeasible
then no arc of width less than π/2 exists.

## 3. Application to selection obstructions

Suppose a finite prescribed set on an arc of width less than
π/2 cannot be extended to an independent selection meeting a
given list of real orthogonal triples. Take F to be the distinct
slots perpendicular to at least one prescribed ray. Replace the
prescription by a finite choice of blocking rays on a shortest
arc for F, using its endpoints whenever possible.

This still fails. Otherwise keep just a selected ray from each
listed triple. These kept rays are independent and none belongs
to F. Thus they also work with the original prescription.

In particular if k ≤ 3 the endpoints alone suffice on some
arc no wider than the original. For larger k one needs at
most k−3 further rays besides the endpoints, with the singleton
case understood separately. The replacement can change the
projective line and may block additional slots.

For example, consider six required bases and a prescribed arc
of width strictly below the sharp two-ray angle of
[088j](../selection-diameter/088j-sharp-six-base-overlap.md),
approximately 42.435°. A failure would need at least four
different blocked slots. If there are exactly four then one may
take two endpoint prescriptions and one more in the interior,
with the second endpoint the projection described above.
These are necessary conditions only.
