# Sharp two-terminal bounds for three and four bases

**Theorem.** Fix two distinct real rays x,y in dimension three. Put
p = |x·y| using unit representatives. Require both rays to be 1,
at most one 1 in every orthogonal pair and exactly one 1 in each of
at most m specified orthogonal triples. If this is impossible, the
following bounds hold and are **sharp**.

| m | Maximum p | Minimum angle, approximately |
|---:|---:|---:|
| 0,1 | 0 | 90° |
| 2 | 1/3 | 70.53° |
| 3 | 1/√5 | 63.43° |
| 4 | p₄ | 56.09° |

Here 0.557875 < p₄ < 0.557876. It is the unique p in this interval
for which the minimum on 0 ≤ t ≤ 1 of

    Hₚ(t) = p³/(1−p²) + 4(1−p)(t⁴−t³) + 3pt² − 2pt

is zero. The first three rows have hand proofs. The fourth uses a
small calculation on forced selections. Run `python3 -B terminals.py`
with assertions enabled for that proof.

In an uncolourable family use m equal to the number of required
triples containing neither x nor y. The bounds apply since the
other triples would be met automatically. This improves the
corresponding two-ray consequences of
[027e](027e-propagating-margins.md). The sharp examples concern
forcing **with the two given 1s**, leaving open whether the same
angles can occur at these degrees in a minimal KS system.

## From choices to a short list of causes

Assume p > 0 and orient x,y so x·y = p. Select both. As in 027e,
each selection removes all triples it meets and makes all perpendicular
rays unavailable. Select a singleton whenever it occurs. If fewer
than five triples remain, each with at least two available rays, the
hand lemma in 027e finishes the selection. Thus a counterexample
with m ≤ 4 must encounter a triple with no available ray.

Number the two initial selections 0,1 and the forced ones 2,3,…
in order. Record the two earlier selections that ruled out the
other options of each forcing triple. Record three causes for the
blocked triple. They must be distinct within each row, since a
ray perpendicular to two members of a triple belongs to it. Drop
selections unused in the final derivation, tracing causes backwards.
For example,

    01-02-123

forces z from x,y, then w from x,z, then blocks all three slots of
a triple with y,z,w. Extra perpendicularities or repetitions of rays
across triples do not affect any of the deductions.

Write F(a,b;c) for a triple where a,b rule out two different
slots and c occupies the third. Expansion through that triple gives

    (a·b) = (a·c)(b·c).                                      (1)

Conversely, when a,b differ from c and satisfy (1), the projections
of a,b onto the perpendicular plane of c are nonzero and perpendicular
to one another. Together with c they give the required triple. In
a blocked triple with causes a,b,d we may use the slot forbidden
by d as an output c from a,b, giving F(a,b;c) and c perpendicular
to d.

The first blockage needs at least one forced ray. With just one
the list is `01-012`. Hence two perpendicular outputs c,d exist from
x,y. This implies p ≤ 1/3 by the
[Clifton argument](../yu-oh/016-virtual-cliques.md). Indeed the
symmetric matrix (xyᵀ+yxᵀ)/2 takes quadratic value p on c and d.
On their common unit normal it takes value −p by its trace, while
its least eigenvalue is (p−1)/2.

## The three-base proof

For two forced rays call them z and w. Up to exchanging x and y,
the second pair of causes is either 01 or 02. The terminal row
contains 3 and must use 2 if the second pair is 01. This gives
three cases.

* `01-01-023`. With x as pole, represent nonperpendicular rays as
  x+U with U in the perpendicular plane. If y has planar vector Y,
  the planar vectors Z,W of z,w are orthogonal projections of Y
  onto lines, by (1). In particular they lie on the circle with
  diameter from 0 to Y. A blocked triple from x,z,w requires a
  unit planar e with (Z·e)(W·e) = −1. Indeed the slot blocked by
  x is horizontal, leaving the other two in the plane of x,e.
  Expanding z·w in that plane proves the claim. Consequently
  |Y| ≥ |Z−W| ≥ 2, giving p ≤ 1/√5.
* `01-02-013` reduces to the preceding case. In the last triple
  x,y would force a ray z′ perpendicular to w. Now the triple
  that forced w is blocked by x,z,z′. For `01-02-023` apply the
  Clifton bound to x,z to get p ≤ |x·z| ≤ 1/3.
* `01-02-123`. Take z as pole. Then X·Y = 0 by (1) and W is a
  projection of X onto a line. As in the first case, blockage
  requires (Y·e)(W·e) = −1 for some unit e. The least possible
  product is (Y·W−|Y||W|)/2 by diagonalising the symmetric product.
  Also |Y·W| ≤ |X||Y|/2 by the projection and X·Y = 0. Hence

      2 ≤ |Y||W|−Y·W ≤ 3|X||Y|/2 ≤ 3(1/p−1)/2,

  using 1/p = √((1+|X|²)(1+|Y|²)). Thus p ≤ 3/7.

For sharpness take x vertical and y represented by x+R e₁ in a
frame e₁,e₂,x. Force z,w by projecting R e₁ onto the lines at
angles ±α from e₁. For R = √8 and α = 60° the outputs are
perpendicular, giving the two-base bound. For R = 2 and α = 45°
their planar vectors are e₁±e₂. The triple of rays e₁,x+e₂,x−e₂
is now blocked by x,w,z, giving the three-base bound.

## Four bases. Reduction to two cases

There are 73 lists using three forced selections and no unused one.
The [checker](terminals.py) generates them from the cause rule
above. For each triple it labels its slots by the neighbours that
use the slot in the derivation. A forbidden slot has just the
number of the earlier triple supplying the cause or the number 0
or 1 for an initial selection. The forced slot has the numbers
of the later triples using it. Each pair of triples is joined at
most once, so these labels completely specify the required
perpendicularities. Take the least code under permutations of slots,
permutations of triples and interchange of the two initial rays.

This leaves 16 classes. Fourteen satisfy the stronger p < 11/20.
The [certificates](terminals.txt) prove this by the vector argument
of 027e. Here are the details to reproduce this step.

Let v be the unit bisector of x and y. Set b₀,b₁ to the projections
of v onto their respective perpendicular planes. Thus

    ‖b₀‖² = ‖b₁‖² = (1−p)/2.

For each unavailable occurrence let bᵢ be the projection of v onto
it, numbered from 2 in list order. Let V be the sum of bᵢ in the
last row, equal to v. For causes j = 0,1 put Aⱼ = bⱼ, and for j ≥ 2
let Aⱼ be the sum of bᵢ in the row that forced ray j. In all cases
Aⱼ is the projection onto the plane perpendicular to that cause.

Each certificate gives a representative list and signed coefficients
in units of 10⁻⁸. The first coefficient T gives the starting form

    T (‖b₀‖² + ‖b₁‖²) − 2 Σ_{last row} ‖bᵢ‖².

Add the remaining coefficients times the following expressions,
all zero, in this order.

1. ‖bᵢ‖² − bᵢ·Aⱼ for cause j at occurrence i.
2. bᵢ·bₗ within each row for i > l, ordered by i then l.
3. ‖bᵢ‖² − bᵢ·V in order for occurrences before the last row,
   then for i = 0,1.
4. ‖b₀‖² − ‖b₁‖².

The checker verifies positive definiteness by integer elimination,
and 0 < T < 40/9. Thus 0 ≤ T(1−p)−2 as required. Discovery used
semidefinite optimisation. Verification uses only integers for
these tests.

### Two successive projections

It remains to consider `01-02-13-134` and `01-01-02-134`.
Assume p ≥ 11/20. Put q = √(1−p²), R = q/p, e = (y−p x)/q.
In the plane with pole x the initial vector of y is R e. After
forcing z by x,y and then w by x,z, the planar vector of w has
the form R l n with n unit and

    0 ≤ l ≤ (1+e·n)/2.

Indeed, projection through an intermediate line with unit vector
m gives l = (e·m)(m·n), whose maximum is (1+e·n)/2. Zero
displacement can be treated separately. The bound is attained by
m parallel to e+n when this sum is nonzero.

For `01-02-13-134` the last two triples give a Clifton obstruction
for y,w. But writing s = R² < 9/4 gives

    y·w ≥ (1+s l(2l−1)) / √((1+s)(1+s l²)) > 1/3

for the unit w pointing towards x. For 0 ≤ l ≤ 2/5 the numerator
is at least 23/32 and the squared denominator at most
(13/4)(1+9/25). From 2/5 to 1/2 use 41/50 and (13/4)(1+9/16).
From 1/2 to 2/3 use 1 and 13/2. Above 2/3 the numerator is at
least 1+s l²/2 and hence at least √(1+s l²). This excludes the case.

### Opposite chains give the optimum

In `01-01-02-134`, x,y force z,w, and x,z force r. The last triple
makes an output from y,w perpendicular to r. Thus there are two
perpendicular rays represented by vectors

    x + R l n,     y + R l′ n′,

each from two successive projections at its own pole. Write
e′ = (x−p y)/q, u = n·e, u′ = n′·e′. The first projection bound
gives 0 ≤ l ≤ (1+u)/2 and the other gives its primed version.
Since e·e′ = −p and the common normal to x,y is perpendicular to
both e and e′,

    n·n′ ≥ −p u u′ − √(1−u²) √(1−u′²).

Using 2ab ≤ a²+b² on the two products after multiplying by l l′,
the scalar product of the displayed vectors is at least the mean
of the two corresponding values of

    fₚ(l,u) = p + 2 q R l u − R² l² (1−(1−p)u²).

For fixed u this is concave in l. At zero its value is p. At the
other endpoint t = (1+u)/2 its value is R² Hₚ(t). Therefore
perpendicularity requires min Hₚ ≤ 0.

The function Hₚ is strictly convex in t since its second derivative
is at least 9p−3. Its minimum increases strictly with p, since its
p derivative is at least p²(3−p²)/(1−p²)²−1/3 > 0. The checker
verifies the lower bracket on p₄ by testing t = 0.4634 and the
upper bracket by the tangent at t = 0.4633991. Both endpoints
t = 0,1 give positive values in this range. Hence p ≤ p₄.

At p = p₄ let t minimise Hₚ and set u = 2t−1. For a common unit
normal g to x,y choose

    n = u e + √(1−u²) g,     n′ = u e′ − √(1−u²) g.

Use the intermediate lines parallel to e+n and e′+n′. Both
projection lengths attain l = l′ = t and all scalar product bounds
are equalities. Thus the outputs are perpendicular. Completing
the four triples by (1) gives the sharp example. The proof awaits
formalisation.
