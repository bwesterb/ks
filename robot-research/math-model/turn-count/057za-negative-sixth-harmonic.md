# A negative sixth harmonic forces 39 contacts

**Theorem, computer-assisted.** An uncolourable family of real
rays in dimension three with exactly eleven geometric bases needs
**at least 39 contacts**. A contact means a pair of disjoint bases
having perpendicular rays across them. Impose every perpendicular
pair and all eleven bases. There is no minimality assumption.

We prove the disjoint case here. For sharing this already follows
from [057y](057y-thirty-nine-with-sharing.md) including its §4
and [056p](../base-types/056p-eleven-bases-through-twenty-eight.md).
Uncovered rays can be discarded. This strengthens the lens bound
of [057z](057z-thirty-eight-contacts.md) by a different method.

Usually one can only put **positive** coefficients on spherical
harmonics in an averaging bound. Here uncolourability forces a
cover almost without overlap, which gives an **upper bound** on
the squared norm of the degree-six sum. This allows a negative
coefficient. With a particular choice the price of a missing
pair simplifies to a sum of products of squared entries in
its transition matrix.

## 1. An inequality at every size

Let Y(p) be the unit evaluation vector for real spherical
harmonics of degree six. Thus Y(p)·Y(q) = P₆(p·q) for the
Legendre polynomial P₆. For a base A put

    U(A) = (Σₓ∈A Y(x))/√(9/8),        E = ‖Σ_A U(A)‖².

The vectors U(A) have norm one since P₆(0) = −5/16. Suppose
there are T distinct listed bases. Arbitrary sharing and unlisted
geometric bases are allowed in this section. Impose at most one
selection per perpendicular pair and exactly one per listed
base. At each occurrence of x in A mark the opposite ray y of
every contact at x. Let L be the total number of marks **after
removing duplicates at each occurrence**, so L ≤ 2N where N
counts contacts.

**Moment bound.** Uncolourability implies

    42150 √E ≤ 6T·16365 + 2250 (L−6T) − 10⁶.                     (1)

Take strengths |p·x| for a uniform pole p and ignore ties. If x
wins A, count an error whenever some mark is stronger than x.
There is at least one error by
[044](../winner-contact/044-simultaneous-winners.md). In fact
044 gives perpendicular simultaneous winners in disjoint bases,
so their weaker end is counted.

Split the error event at x by the quarter of the projective
mate circle containing the projection of p. Only marks in that
quarter can beat x. Indeed the components of any other mark
have opposite signs in the coordinates making the projected pole
positive, so its strength is at most the larger mate strength.
There are 6T quarters in all. For each one let W be the error
event there, and let W₀ be the analogous event with just the
bisector as mark. For any event S write V(S) = ∫ₛ Y(p) dp using
normalised spherical measure.

Two local estimates proved in §4 give the result.

* In one quarter with k marks,

      10⁶ (Pr(W) + ‖V(W)−V(W₀)‖) ≤ 16365 + 2250(k−1).            (2)

* Within any one base,

      Σ_six quarters V(W₀) = c U(A),        c ≥ 42150·10⁻⁶.      (3)

Indeed Σ 1_W − 1 is nonnegative pointwise almost everywhere.
Integrating it against Y and using ∫Y = 0 gives

    ‖Σ V(W)‖ ≤ Σ Pr(W) − 1.

Apply the triangle inequality to replace each V(W) by V(W₀).
Summing (2) and (3) proves (1).

## 2. A product identity between frames

For two bases with transition matrix R let Jₗ(R) = Σᵢⱼ Pₗ(Rᵢⱼ).
Use

    J = J₄ − (20/9) J₆,        D = J(I) = 11/4.

Then

    D−J(R) = (385/4) Σᵢ Rᵢ₁² Rᵢ₂² Rᵢ₃².                        (4)

To check it, for each row with squared entries a,b,c use

    a³+b³+c³ = (3/2)(a²+b²+c²)−1/2+3abc.

Substitution into the Legendre polynomials gives (4). In
particular J ≤ D with equality for a sharing pair. For a contact
let α be the angle from the opposite mark to the nearer mate at
one end, β the analogous angle at the other. Write X = cos²(2α)
and Y = cos²(2β), reserving Y(p) for the harmonic vector. The
contact transition matrix has a zero and gives

    J = (176−385(1−X)(1−Y))/64.

By positivity of the fourth harmonic and the definition of E,
the sum over ordered pairs including the diagonal satisfies

    Σ_{A,B} J(A,B) ≥ −(20/9)(9/8)E = −5E/2.

Consequently any uncolourable list satisfies

    Σ_{A<B} (D−J(A,B)) ≤ D T²/2 + 5E/4.                         (5)

Both (4) and (5) permit sharing. For T = 11 and L ≤ 76, (1)
gives E ≤ 6. This is the upper bound allowing the negative
coefficient above.

## 3. Application to eleven disjoint bases

Assume no further geometric triple on the covered rays.
At each ray x with m marks let Wₓ be the event that it wins its
base but some stronger mark wins the opposite base. Here we do
require the opposite win, in contrast to the larger error events
of §1. We still have Σ Pr(Wₓ) ≥ 1.

Repeat the turn estimate of 057z §§3 and 5, with the following
prices. Put μ = 565. At one end of a contact use

    M(X,Y) = μ (176−385(1−X)(1−Y))/128
                + Σ_{i>j} aᵢⱼ (Xⁱ Yʲ−Yⁱ Xʲ)

with coefficients as follows.

| i | j = 0 | j = 1 | j = 2 | j = 3 |
|---:|---:|---:|---:|---:|
| 1 | 1358 | | | |
| 2 | 8412 | −2011 | | |
| 3 | −16774 | −3359 | 98750 | |
| 4 | 11098 | 8040 | −100000 | 90890 |

The two prices sum to μJ. At a turn y–x–z between distinct
marks use the reward B of [057x §1](057x-thirty-seven-without-sharing.md)
with weight w(s) = (10−19s)₊ and with D−J given by (4).
Explicitly take s = |y·z| and let t,u be the tangents of the
opposite angles at z,y. Take zero for s ≥ tu or w(s) = 0.
Otherwise use the two possible matrices of
[057u §1](057u-exceptional-permutation.md) and take the smaller
value of

    (D−J(R)) w(s)/(w(s)+w(b)+w(c)),

where b,c are the two other moduli on the exceptional permutation.
Marks at x are nonorthogonal by the full-triple assumption. By
057u, rewards assigned to any pair of supplying bases sum to
at most D−J on that pair and only missing pairs supply positive
rewards. Thus (5) gives

    10⁶ ≤ Σₓ Sₓ + μ (D(T²/2−N) + 5E/4),
    Sₓ = 10⁶ Pr(Wₓ) + Σ M − μ Σ B.                              (6)

The local check in §5 proves

    Sₓ ≤ 27085 + 6535(m−2).                                     (7)

If N ≤ 38 then L ≤ 76 and E ≤ 6. Summing with Σ m = 2N gives

    10⁶ ≤ 998351.875 + 11516.25 (N−38),

a contradiction. This proves the theorem.

## 4. Checking the sixth moment

Use [six.py](six.py), which takes no input in this mode.

```sh
python3 -B six.py
```

### Vector formula on a quarter

Use x as polar axis. Write t = |p·x| and θ for the projective
azimuth of p in the mate plane. The measure is dt dθ / π
averaged over the two signs of p·x after orienting the projection.
Take our quarter as [0,q] with q = π/2. For t fixed, the average
of Y(p) over those signs has just the even azimuthal modes
j = 0,2,4,6. The spherical harmonic addition formula gives the
following orthonormal coordinates,

    bⱼ(t) exp(ijθ),
    bⱼ(t) = √((2−[j=0])(6−j)!/(6+j)!) (1−t²)^(j/2) P₆⁽ʲ⁾(t).

Here the superscript means the derivative. Each positive mode
is stored as two real coordinates, and the zero mode as one.

Set

    l(u) = cos u / √(1+cos²u),     a = 1/√2,
    Aⱼ(u) = ∫ₐ^l(u) bⱼ(t) dt.

The event W at azimuth θ has lower t endpoint l(distance to
the nearer mate) and upper endpoint l(distance to the nearest
mark or mate). These are the polar comparisons of x with a
mate or mark. A zero interval means no error. Therefore for
each gap [d,e] between consecutive positions in the quarter,
including the boundary mates, form the vector with entries

    exp(ij(d+e)/2) Gⱼ(e−d),
    Gⱼ(v) = (2/π) ∫₀^{v/2} Aⱼ(u) cos(j(v/2−u)) du.

This is obtained by combining the two halves of the gap.
Sum over the gaps and subtract the vector for [0,q] alone to get
V(W). Using the constant function 1 in place of the zero mode
gives Pr(W) by the same subtraction. With no marks both results
vanish. Taking the gap sum to be zero gives the upper event
having t endpoint a everywhere.

The sum of V(W₀) over the six quarters is invariant under the
signed permutations of A. The invariant subspace of the sixth
harmonic is one-dimensional. Indeed an invariant homogeneous
polynomial of degree six is a symmetric cubic in the squares,
a space of dimension three. The Laplacian has rank at least two
on this space, as seen on |p|⁶ and |p|² Σ pᵢ⁴. The nonzero U(A)
is invariant, so the sum equals c U(A). All six quarters give
the same dot product with U(A). Only modes 0 and 4 enter this
dot product, since the mates have azimuths 0 and q. With vⱼ
the components of V(W₀),

    c = 6 ((3/8) v₀ + 2 b₄(0) Re v₄) / √(9/8).

This proves (3) with the numerical lower bound below.

### Integration and grid error

Use a grid of 1024 intervals per quarter. Evaluate G by composite
midpoints on [0,π/4] at step h = π/(4·4096), stopping at half
the gap length. The code keeps the cosine and sine partial sums
and combines them at each endpoint.

Here are bounds for the integration and interpolation errors.
They also cover the constant function used for mass. On
0 ≤ u ≤ π/4, one has |l′| ≤ 1/2 and |l″| ≤ 2 by differentiation.
In fact l′ = −sin u / (1+cos²u)^(3/2). At t ≤ a in the integration
range the derivative norm of Y(p) in t is at most √42. This
follows by differentiating the kernel in both arguments along a
unit speed great circle, giving squared speed P₆′(1) = 21,
and using |d(arccos t)/dt| ≤ √2. The same bound holds after
averaging signs. Thus A, regarded as the full vector in a fixed
azimuth, satisfies

    ‖A‖ ≤ a−1/√3 < 0.13,      ‖A′‖ ≤ 1/2,
    ‖A″‖ ≤ 2+√42/4 < 4.

Each integrand for G has second derivative of modulus at most
4+2·6/2+36·0.13 < 32. The midpoint error including 2/π is
at most 32 h²/48. The script uses the directed intervals in
[enclosures.py](../enclosures.py) and certifies integer samples
of G within 27 units of 10⁻⁹ including that error. Each rotation
factor has at most one unit error per component. After multiplying
and rounding, 30 units per component per gap suffice.

Compute Pr(W) + ‖V(W)−V(W₀)‖ for zero, one or two marks and
for the upper event. In the last case this bounds every larger
number of marks by monotonicity under event inclusion. Indeed
the change in vector norm is at most the added probability.
The mass formula uses at most four signed gap terms, and each
of seven vector components uses at most five after cancellation.
Thus 530 units cover the errors before rounding the norm upward,
since 30(4+5√7) < 530. The script gets the following upper
bounds on the grid, still in units of 10⁻⁹.

| Marks | Upper bound |
|---:|---:|
| 0 | 7906228 |
| 1 | 16337801 |
| 2 | 18521917 |
| 3 or more | 20831339 |

To interpolate, round the one or two marks to adjacent positions
preserving means and order by a common uniform variable. For
clarity consider a gap [d,e] with midpoint z. In integral form
its contribution is

    (1/π)( ∫_d^z A(θ−d,θ) dθ + ∫_z^e A(e−θ,θ) dθ ),

where the second argument sets the azimuth. When differentiating
once, the two midpoint terms cancel and the endpoint terms
vanish. In the second derivatives A′(0) = 0 at the endpoints.
The sum of norms of the four second partials is bounded by

    (2 sup ‖A′‖ + (e−d) sup ‖A″‖)/π.

Indeed each mixed or pure derivative has one midpoint term with
factor 1/2, and the two pure derivatives integrate A″ on the
two halves. Sum over at most three gaps for both the mass and the
vector. The total is at most 2(3+4q)/π < 8, including limits at
ties. For grid pitch p each rounding has variance at most p²/4,
so the expected absolute product of two rounding errors is also
at most p²/4. The Taylor remainders cost at most 8p²/8 = p²
in total. Apply convexity of the norm to the mean rounded vector.
Adding 5000 units more than covers this correction. These bounds
prove (2). For c, the bisector is on the grid, and the lower
bound from the same three-gap arithmetic is 42210661 units.

## 5. Checking the local scores

Run with assertions enabled in this directory.

```sh
g++ -std=c++17 -O3 negative.cpp -o /tmp/ks-negative
python3 -B six.py --grid | /tmp/ks-negative
```

[negative.cpp](negative.cpp) uses the local check of 057z §5
at the same pitch π/(4·2048) in units of 1/2²⁷. Here the cap
terms are absent. As there, for m = 2 or 3 with both quarters
occupied, use the triangular subtractions of
[057x §3](057x-thirty-seven-without-sharing.md) at every mark
and take the turns joining the two quarters. Otherwise use the
gap bound with no turns or triangular subtractions.

The new pure second derivative bound for M is

    8 (4μ + Σ (i+j)|aᵢⱼ|),

by the same argument as 057z with 385/128 < 4. All other
interpolation bounds are unchanged. In the reward calculation
`price2` first checks s < tu and w(s) > 0 on the whole box.
For each sign in the matrix of 057u §1 it bounds the three row
products in (4) below using lower bounds on entry moduli.
For instance the first product is

    s²(1−s²)² cos² γ sin² γ,     tan γ = t.

It uses the upper bound on s in the weight of the entry and
lower bounds on the competitor moduli for their two weights.
This gives a lower bound on the share of the reward.

The two-mark and three-mark cases visit 43099183 and 176699
angular boxes respectively, with 10475862 opposite-angle
intervals for three marks. The smallest box widths are two and
sixteen pitches. The following are the remaining upper bounds
for m = 0 through 10 in order, excluding those two cases.

    1, 14635, 20005, 25115, 40009, 45119, 50230, 55168,
    60106, 65044, 69982.
