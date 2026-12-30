# Seven bases forcing zero need at least three untouched bases

**Theorem.** A family of seven required orthogonal triples missing a
real ray v in dimension three can force v to zero only if at least
**three** of the triples are untouched by v. A touched triple contains
a ray perpendicular to v. No family of six triples can force v to zero.

Both statements hold under the weaker hypothesis that the gaps of the
triples cover the 45° cap around v. Bases may share rays. The proof
uses a one-variable inequality verified in integers. In particular it
does not need the computational 20-ray bound from
[round 32](../../notebook/32-forcing-a-zero.md).

This gives a new restriction on seven, alongside the special
[one untouched base theorem](../forcing/006-one-untouched.md).
It does not settle seven with three or more untouched bases.

## Upper bounds for one gap

Write x for the squared cosine of any ray with v. For an orthogonal
triple the three values add to one. Choose a direction u randomly
from one of finitely many circles of latitude around v, with a
uniform azimuth. Write H(x) for the probability of

    |u · b| > 1/√2

where b is a unit representative of the ray. This is a function of
x alone. The following two laws on circles, specified as integer tables
in [affine.py](affine.py), each give a lower bound for all 0 ≤ x < 1.

| Law | Circles | Lower bound for 100000 H(x) |
|---|---:|---:|
| GENERAL | 18 | 84800 x − 115 |
| TOUCHED | 20 | 103315 x − 7675 |

For a triple B, the three events are disjoint by Pythagoras. Its gap
is the event that **none** of the three holds. Summing the affine
lower bound and subtracting from one gives these upper bounds on
the gap probability, in units of 1/100000.

| Law | Any triple | Touched triple |
|---|---:|---:|
| GENERAL | 15545 | 15430 |
| TOUCHED | 19710 | 12035 |

For a zero coordinate we have used H(0)=0, saving the intercept.
The gap probabilities must add to at least one for a cap cover.
To see that forcing implies this covering, assign 1 to all rays
in the open cap around u, and 0 to all others. No two ones can be
orthogonal. If u is within 45° of v and every required triple
gets a one, this colours the family with v equal to one. Thus
the closed gaps cover the open cap around v, hence its closure as
there are only finitely many gaps. The use of a circle on the
boundary in GENERAL is therefore valid.

Six gaps have total at most 6 · 15545 = 93270 under GENERAL.
Under TOUCHED, seven gaps of which five or more are touched have
total at most 5 · 12035 + 2 · 19710 = 99595. Both are below 100000.

The calculation also gives a quantitative version. For any family of
T bases whose gaps cover the cap we have, summing over its 3T ray
occurrences,

    19710 T − Σ max(0, 7675 − 103315 x) ≥ 100000.

In particular for T=7 even the five smallest x values together
must add up to at least 405/103315, and the fifth smallest is
strictly greater than 1/1280. This counts occurrences with multiplicity.

## Verification of the two lower bounds

Let ρ = 1/√2. For a circle of polar radius r, with 0 < r ≤ π/4,
take the sign of b with b·v = c = √x. In coordinates starting at the
horizontal projection of b, the scalar product is

    c cos r + √(1−x) sin r cos θ.

This is never below −ρ. The fraction contributing to H on this circle
is one over π times arccos of the following expression clipped to
[−1,1].

    (ρ − c cos r) / (sin r √(1−c²))

The derivative with respect to c has the sign of ρc − cos r, always
nonpositive. Thus H is nondecreasing. To prove H(x) ≥ ax−b on a grid
cell it suffices to lower-bound H at the **left** endpoint and compare
with ax−b at the **right** endpoint.

Use M = 32768. In each table (j,w) means a circle of radius jπ/M with
probability proportional to w. At a grid point a contribution of k/M
is assured if at azimuth kπ/M the scalar product is at least ρ.
The strictness of the original event changes no azimuthal length,
since x < 1 and r > 0. For k=0 use the trivial bound zero in all
cases. The checker uses bisection on a monotone table to find a
sufficient k. A smaller k also works.

The only transcendental constants needed are cosines of dyadic angles.
Use cos(π−t) = −cos t and the positive half-angle square root for
0 ≤ t ≤ π/2. All enclosures use an integer grid of denominator 10²⁰,
with square roots rounded outwards by integer square root.
Run `python3 -B affine.py` here with assertions enabled. It checks
1024 cells for GENERAL and 8192 for TOUCHED, plus the final integer
inequalities. The table search used linear programming. Verification
uses only the Python standard library.

The idea of weighting circles and using monotonicity comes from the
earlier cap calculation of round 32. The extra step is an affine
support valid for each ray separately, making the zero coordinates
worth an explicit correction.
