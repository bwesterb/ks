# Odd walks with exact projection steps

Combine [003](../odd-walks/003-two-choices.md) with the projection chains of
[006](../forcing/006-one-untouched.md). This gives a stronger bound
when several bases have zero minimum squared cosine to the axis.

Let T specified bases missing a ray v force v to zero. For each B
write z_B for the least squared cosine of its rays with v. There are
U untouched bases (those with z_B > 0). Put M = Σ z_B. Use
f(x) = asin √x with angles in radians.

**Theorem.** For T ≥ 2, one has U > 0 and

    π/2 ≤ Σ_B f(z_B) + T f(M/T) ≤ U f(M/U) + T f(M/T).

For example nine bases of which four are untouched must have
M > 0.098155, vs 0.069107… from 003. This is a geometric condition,
not a new universal lower bound on T.

**Further reduction.** In both inequalities T may be replaced by

    N = min(T, U(1+d)),

where d counts vertices on a longest directed path in the following
graph. Each touched base gives two vertices, its nonhorizontal options
after v is set to 1. Draw x → y if x is perpendicular to the mate of y
and x ≠ y. The graph is acyclic by the projection argument below.
Use d = 0 if empty. In particular with independent touched pairs N ≤ 2U.
This parameter also works with a partial list of orthogonality constraints
if all edges of each base are included and the omitted ray has known
zero overlap on every touched base.

## Half-turn cost

Choose unit representatives and set X_i = (v·i)². Map a ray i to
the image of v under the half-turn around i,

    h_i = 2(v·i)i − v.

For an orthogonal edge ij put e = 1−X_i−X_j. The unit vectors h_i
and −h_j have Euclidean distance 2√e by Pythagoras. Their spherical
distance is 2f(e). Hence on an odd closed walk Σ f(e) ≥ π/2,
since alternating signs gives a path from h_i to its antipode.

Omit a minimiser in each base and use the binary formula from 003.
On a positive step from B the cost is f(z_B). Touched positive steps
have **zero** cost. On any closed implication walk the sums of e on
positive and negative steps agree because the signs alternate.

If M ≥ 1/2 the claimed lower bound is automatic. Indeed N ≥ U and
f(x) ≥ √x, so the two terms sum to at least (1+√N)√M. When U = 1
the presence of another base gives d ≥ 1 and N ≥ 2. U = 0 is
impossible by selecting all highs as in 006.

Assume M < 1/2. If the binary formula is satisfiable a forcing
family gives a path v → ¬v, implying M ≥ 1/2 by the literal-potential
argument of 003. Thus take a shortest closed contradictory walk W.
Every positive clause occurs at most twice by the multiplicity
lemma there. Splitting at complementary literals gives two odd walks,
so Σ f(e) ≥ π over W.

## Counting the steps that can turn

Remove closed two-step excursions with a touched positive step, until none
remain. Such a return uses a positive and a negative clause on
the same two rays. For a touched base its cost vanishes. For an
untouched base the cost need not vanish, so retain excursions
whose positive step is untouched. This preserves total cost
and both sums of e, even if the remaining walk no longer contains
a complementary pair.

Between consecutive touched positive steps there is one negative
step. Write the first positive endpoint x, the negative endpoint
¬b and the next positive endpoint y. Here b is the mate of y.
Equality x = y would give a removable excursion. Otherwise the
projection of the planar vector of x onto the line of y equals y,
so X_y > X_x by 006. Therefore each cyclic run of touched positive
steps has at most d such steps. There must be an untouched positive
step since an all-touched walk has zero total e. At most 2U untouched
positive steps remain. The number of negative steps is thus ≤ 2N.

## Averaging the negative steps

Pad their e values with zeros to length 2N. Their sum is ≤ 2M < 1.
For nonnegative a,b with a+b ≤ 1 one has

    f(a) + f(b) ≤ 2 f((a+b)/2).

Indeed f'(a) ≥ f'(b) for a ≤ b and a+b ≤ 1. Repeated averaging
of the largest and smallest entries gives the same inequality for
any list with total ≤ 1, by convergence to its mean. Consequently

    π ≤ Σ_W f(e) ≤ 2 Σ_B f(z_B) + 2N f(M/N).

For the upper inequality in the theorem, average the U positive z_B
in the case M ≤ 1. If M > 1, use z_B ≤ 1/3 and ordinary concavity
on [0,1/2]. The same averaging argument with extra zeros recovers
the weaker displayed version using T.

## Numerical lower bounds for M

Entries are strict lower bounds in millionths. Run
[check.py](check.py) with Python 3 for rational comparisons.
The table is indexed by N, or use T if d is unknown.

| N | U=1 | U=2 | U=3 | U=4 | U=5 | U=6 |
|---|---:|---:|---:|---:|---:|---:|
| 7 | 181186 | 147690 | 127540 | 113499 | 102929 | 94577 |
| 8 | 164918 | 135506 | 117679 | 105175 | 95711 | 88198 |
| 9 | 151501 | 125363 | 109410 | 98155 | 89595 | 82773 |
| 10 | 140229 | 116768 | 102357 | 92136 | 84330 | 78086 |
| 11 | 130612 | 109377 | 96257 | 86907 | 79738 | 73986 |
| 12 | 122302 | 102945 | 90920 | 82313 | 75690 | 70361 |

The tangent to f at 1/(1+q²), q ≥ 1, is

    ((q+1/q)/2) x + atan(1/q) − 1/(2q).

On [0,1/2] this is an upper bound. The checker uses rational q and
an alternating-series upper bound for atan. The same tangents,
one per untouched positive step if desired, give linear inequalities
in the squared cosines. Since M/N ≤ 1/3, this use of tangents does
not need an extra assumption on M.

For linear separation the minimisers need not be known in advance.
Every tangent used here has positive slope. In the linear upper bound
replace any z_B for an untouched base by the squared overlap of any
chosen ray in that base. This only increases the right hand side.
For a rational LP solution choose its current minimisers to get a
violated cut if the inequality fails with a sufficient margin.
