# A single 45° cap meets seventeen of any eighteen bases

**Theorem, computer-assisted constants.** Take any list of
**eighteen** orthonormal triples on at most thirty distinct
real rays in dimension three. Repetitions are allowed. There
is a unit pole p such that

    S(p) = {x : |p·x| > 1/√2}

meets at least seventeen entries, in unit representatives. If
every cap misses at least one entry, the area of poles missing
**exactly one** is greater than 1/10000 in uniform spherical
probability.

In particular for T ≤ 18 distinct triples one may **protect any
18−T of them** and require a cap to miss at most one, outside
the protected list. Double the protected triples and pad by
repetitions as necessary. If every cap misses at least one,
at least **19−T distinct triples** can occur as the only miss.
This applies in particular to uncolourable lists because each
cap selects pairwise nonorthogonal rays. It guarantees a
single-miss selection at eighteen without deciding whether it
generates the system.

We use the short motion of [039i](039i-moving-the-pole.md).
The two additions are to keep the correlation between the two
ends of the motion, and to test the cap count on seven narrow
bands around every ray. All constants are checked using
[eighteen_caps.py](eighteen_caps.py).

## 1. Truncation with a correlation term

Assume every cap misses at least one entry. Use c = 1/√2,
ρ = 1−c, multiplicities rₓ and D = Σ rₓ², so Σ rₓ = 54.
Put m(p) equal to the number missed. Under uniform probability
write

    e = E(m−2) = 18(3c−2)−2,
    A = Pr(m=1),           Z = max(0,m−2),          E Z = e+A,
    Δ = E[Z(Z+1)] = Var(m)+e(1+e).

Suppose A ≤ 1/10000. We have **m ≤ 13** almost everywhere.
Use 039i §1 with the even degrees through twelve. The
coefficients of K in the script are in units of 10⁻⁷, with
0.001 added to k₀. We check 0 ≤ K ≤ 1.002. The corresponding
sum of s on a triple is at least 0.02090 for a miss and at
least −0.03142 for a hit. Thus fourteen or more misses give

    1.002 A ≥ −k₀ e + c(14 · 0.02090 − 4 · 0.03142) > 0.0001002,

a contradiction.

As in 039i move from p to q in a uniform random direction
through θ = arctan(1/50). Set

    k = 10/3,        P = 11,        β = k/P²,
    R = E min(k, max(0, m(q)−m(p))),
    J = E[(m(p)−2)(m(q)−2)].

By symmetry of the endpoints,

    R + Δ/P + βJ ≤ (1+(k+1)/P)(e+A) + (1+β)A.                  (1)

Indeed replacing m by Z in the difference loses at most A
from the upper bound, since only m(p) = 1 can decrease its
positive part. In the product, J ≤ E[Z(p)Z(q)] + A since
both factors must be negative to increase it. For x,y in
[0,P], put s = |x−y|. Then

    min(k,s) ≤ (1+k/P)s − s²/P
             ≤ (1+k/P)(x+y) − (x²+y²)/P − 2βxy.

The second inequality uses min(x,y) ≥ xy/P. Integrate with
x = Z(p), y = Z(q) and divide by two to obtain (1).

## 2. Crossing costs

Let h be the probability that a given ray leaves the cap.
For distinct x,y let B(t) be the probability that x leaves
and y enters, and S(t) the probability both leave, where
t = |x·y|. Here S with a scalar argument denotes a probability.
Set C(t) = B(t)+S(t)/2 as in 039i. Write Σ′ for ordered sums
over distinct rays and n for the number of rays with rₓ = 1.

We have

    R ≥ h Σ min(k,rₓ) − (1/2) Σ′ rₓrᵧ [B(t)+S(t)/k]
                       − 0.000370 n(n−1)/2.                  (2)

The proof of 039i §2 works for this k. For weights going out,
the sum clipped at k is at least the sum of individually
clipped weights minus rₓrᵧ/k per unordered pair. This is the
two-term inclusion-exclusion bound on a union of independent
events with probabilities min(1,rₓ/k), multiplied by k.
The cost for opposite crossings is unchanged and we use
B(t) ≤ 0.000370 on pairs of singles.

Expanding the square of m(q)−m(p) gives

    J = Var(m) + e² − Dh − Σ′ rₓrᵧ [S(t)−B(t)].

Consequently the kernel to subtract with factor 1/2 from
the ordered sum in a lower bound for R + βJ is

    L(t) = b C(t) + (a−b) B(t),
    a = 1−2β,       b = 2/k+4β,       a > b > 0.              (3)

## 3. Seven bands

For u from the list 0.79, 0.81, 0.83, 0.85, 0.87, 0.89, 0.91
take poles satisfying u−δ ≤ |p·x| ≤ u with δ = 0.001. At fixed
|p·x| = v in this band the chance of selecting y is

    Fᵥ(t) = acos((c−vt)/√((1−v²)(1−t²)))/π,

clipping the argument to [−1,1], with Fᵥ(1) = 1. Indeed
after choosing the signs of p,x,y so that p·x = v and x·y = t
the opposite cap of y is out of reach since v > c. Write

    Gᵤ(t) = min(Fᵤ(t), F_{u−δ}(t)).

This bounds the probability below throughout the band. The
derivative of the argument of acos with respect to v has sign
cv−t, so its maximum is at an endpoint. Also Gᵤ increases
weakly in t since ct−v < 0.

Use nonnegative coefficients ηᵤ given by RINGS in the script
in units of 10⁻¹⁰. Write η = Σ ηᵤ and η* = max ηᵤ. Then

    Σ′ rₓrᵧ Σᵤ ηᵤ Gᵤ(t) ≤ η(54 · 16−D) + 17 η* A/δ.           (4)

Indeed the weighted cap count is at most 16 plus the indicator
of a single miss. Average it on each band and sum with weights
rₓηᵤ. On a single miss the rays x whose bands contain the
pole are selected and have total weight at most 17. The bands
are disjoint for fixed x, each of area δ. This gives the error
term. The diagonal contributes ηD.

## 4. The comparison

Use the joint cap probability H of [039](039-harmonic-overlap.md).
Set λ = 2/P+2β. With the new coefficients U,V,COEF of the
script in degree order DIM, the numerical certificate is

    L(t) ≤ λH(t) + Σᵤ ηᵤ Gᵤ(t) − Q(t),         0 ≤ t < 1,
    Q(t) = U + V t² + Σ aₗ Pₗ(t),             all aₗ positive.

As in 039i, H gives the variance with coefficient one in
the off-diagonal ordered sum, and Q gives the lower bound

    (54²−D)U + (972−D)V − D Σ aₗ.

Combining (1)–(4) cancels the variance. In detail let

    b₀ = (54² U + 972 V − λ(54ρ)² − 54 · 16 η)/2
          + e(1+e)/P + βe²,
    b₁ = (λρ + η − Q(1))/2 − βh,
    f(r) = b₁ r² + h min(r,k).

We need

    b₀ + Σ f(rₓ) − 0.000370 n(n−1)/2
       ≤ (1+(k+1)/P)(e+A) + (1+β)A + 17 η* A/(2δ).            (5)

Use 0.0045 < h < 0.004502 and round b₀ and b₁ down. The
resulting f using 0.0045 in the linear term is convex on the
integers 0 through 54. At fixed n singles the minimum is
therefore bounded below by distributing the other 54−n
occurrences as evenly as possible among

    min(30−n, floor((54−n)/2))

rays. Indeed splitting a weight of at least four into two
weights of at least two cannot increase cost since f(0) = 0.
If there is room to split and every weight is two or three,
two threes can be replaced by three twos by the same convexity.
There is always at least one nonsingle.

The smallest lower bound in (5) is **above 0.261342**, at
six singles. The right side is **below 0.260091**. This
contradiction proves the theorem.

## 5. Arithmetic check

Run `python3 -B eighteen_caps.py` here with assertions enabled.
The [script](eighteen_caps.py) uses the angular intervals of
[crossing.py](crossing.py) to bound both terms in (3). On
each interval evaluate the increasing Gᵤ at the left endpoint,
bounding the inverse cosines by bisection. Use the same
Bernstein and secant bounds for Q and H as in 039i §6.
The interval test includes the uniform bound on B for pairs
of singles. Only the directions and their multiplicities
enter. No graph enumeration is used.
