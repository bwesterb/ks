# Moving the cap forces more single failures at seventeen bases

List T = 17 orthonormal triples on at most thirty distinct real
rays in dimension three. Select a ray x at a unit pole p when
|p·x| > 1/√2, using unit representatives. Let m(p) count the
triples missed. Use the uniform probability on the sphere and
ignore ties, which occur on a null set.

**Theorem, computer-assisted constants.** Suppose m ≥ 1 almost
everywhere. Then

    Pr(m = 1) > 0.0419.

The previous bound in [039b](039b-more-bases.md) was 0.021975.
There are no incidence or criticality assumptions beyond those
above. The list may even have repetitions. For an uncolourable
system the hypothesis holds by independence of the selection.
It then takes **at least three different cap selections** to
supply this much area by [038](038-sharp-island-area.md).

The new ingredient is to move the pole just over one degree in
a uniformly random direction. Each ray has an exact probability
of leaving the cap. A cancellation costs a pair of boundary
crossings. We bound that cost as a function of the angle between
the two rays, treating a pair of tangent caps explicitly.
Truncating the change at two lets us charge the variance on
both sides of the comparison.

## 1. Set-up and two preliminary bounds

Put c = 1/√2, ρ = 1−c, A = Pr(m=1), and write

    e = E(m−2) = 17(3c−2)−2 = 0.06244584…,
    Z = max(0,m−2),        X = E Z = e+A,
    Δ = E[(m−1)(m−2)] = Var(m)+e(1+e).

Suppose A ≤ 0.0419. We first show m ≤ 11 almost everywhere.

For the even Legendre polynomials Pₗ with Pₗ(1) = 1 use

    K(t) = Σ kₗ Pₗ(t),        Jₗ = (1/c) ∫[c,1] Pₗ(t) dt,
    s(t) = Σ_{l>0} kₗ Jₗ Pₗ(t).

Take k₀ through k₂₄ of even index from K in
[crossing.py](crossing.py), divided by 10⁸, adding 0.001
to the constant coefficient. The following three polynomial
inequalities are checked in maximum().

* On [−1,1], 0 ≤ K ≤ 1.002.
* For a unit triple of coordinates u with max |uᵢ| ≤ c,
  the sum of s(uᵢ) is at least 0.01836.
* When max |uᵢ| ≥ c the sum is at least −0.02062.

By the zonal integral in [039d §2](039d-thirty-four-rays.md)
and 2−m ≤ 1 on the single failures and ≤ 0 elsewhere,

    1.002 A ≥ ∫ K(p·q)(2−m(q)) dσ(q)
            = −k₀ e + c Σₓ rₓ s(p·x),

where rₓ is the multiplicity in the triples. At any p with
m(p) ≥ 12 the right side is at least

    −k₀ e + c (12 · 0.01836 − 5 · 0.02062) > 1.002 · 0.0419.

This proves the maximum bound. In particular Δ ≤ 10X.

Let D = Σ rₓ², discarding unused rays, and let n count rays.
By (2) of [039](039-harmonic-overlap.md), with the actual D,
at D ≥ 101 the variance is at least 0.97787. Adding e(1+e)
would exceed 10X. Hence

    D = 93+2j,       j ∈ {0,1,2,3}.

Indeed 2j = 2(30−n)+Σ(rₓ−1)(rₓ−2). Consequently

    Σ min(2,rₓ) ≥ 51−j,          #{x with rₓ = 1} ≤ 9+j.       (1)

Use Σ max(0,rₓ−2) ≤ j and n ≤ 30.

## 2. A small motion

Take p uniform and move along a random unit tangent direction
through θ = arctan(1/50) to q. Put

    R = E min(2, max(0, m(q)−m(p))).

This change costs at most one unit for p with m = 1 and at
most min(2,Z(q)) beyond that. For m = 1 through 11,

    min(2,Z) ≤ 4Z/3 − (m−1)(m−2)/9.

Thus

    R + Δ/9 ≤ (4e+7A)/3 < 0.181028.                            (2)

Let Oₓ be the event that x goes out of the cap and Iₓ that
it comes in. Each outgoing probability is

    h = ρ−H(cos θ) > 0.0045,

using the joint selection probability H of 039 §2. This
also follows by fixing p,q and randomly rotating x.
For two distinct rays with t = |x·y| write

    B(t) = Pr(Oₓ and Iᵧ),
    C(t) = B(t) + Pr(Oₓ and Oᵧ)/2.

With ordered sums over distinct rays we have

    R ≥ h Σ min(2,rₓ) − (1/2) Σ rₓ rᵧ C(t)
                      − (1/2) Σ_{rₓ=rᵧ=1} B(t).                (3)

Here is a pointwise proof. First truncate the individual
outgoing weights at two. When they are combined and truncated
again, the loss is at most the sum of rₓrᵧ/2 on unordered
pairs going out. If any weight is at least two, its pairs alone
pay for every other truncated weight. With k singles only,
max(0,k−2) ≤ k(k−1)/4. Incoming weights can further decrease
the truncated answer by at most the sum of min(rₓ,rᵧ) over
pairs going in opposite directions, with the outgoing ray first.
Indeed this pays at least the minimum of the two untruncated
totals. The cost min(rₓ,rᵧ) is at most rₓrᵧ/2 except for two
singles, where another half suffices. This proves (3).

## 3. Two pair bounds suffice

The remaining estimates, proved below, are

    B(t) ≤ 0.000370,
    C(t) ≤ (2/9) H(t) − Q(t),                               (4)
    Q(t) = U + V t² + Σ aₗ Pₗ(t),        all aₗ positive.

Here U,V,aₗ are the rational coefficients in crossing.py in
degree order DIM. By the frame identity and addition theorem
in 039 §2, the off-diagonal ordered sum of rₓrᵧ Q(t) is at
least

    L = (2601−D) U + (867−D) V − D Σ aₗ.

The corresponding sum for H is exactly

    Var(m) + (51ρ)² − Dρ.

Substitution into (3) cancels the variance after adding Δ/9.
By (1) the result is

    R + Δ/9 ≥ (51−j) · 0.0045 + L/2
                − [(51ρ)² − Dρ − e(1+e)]/9
                − (9+j)(8+j) · 0.000370/2.

For j = 0,1,2,3 respectively this exceeds 0.202805, 0.197328,
0.191480, 0.185263. Each contradicts (2). This proves the
theorem subject to (4).

## 4. Counting two boundary crossings

Consider the random motion of §2 extended to a unit-speed
great circle. The mean number of outgoing crossings of x
per unit time is c/π. At a crossing choose the sign of x
so the crossing point p₀ satisfies p₀·x = c. Then p₀ is
uniform on that circle. Write u for the unit tangent towards
x and v for the velocity. The conditional angular density of
v is

    max(0,−u·v)/2

with respect to arc length on the unit tangent circle. For
incoming crossings reverse the sign. To see the formula,
the two boundary circles have total length 4πc on a sphere
of area 4π. The width swept in a short time is the time
times the positive part of the normal speed, to first order.
Averaging that speed over a uniform angle gives 1/π. Equivalently
integrate over the uniformly distributed oriented frames
(position, velocity) using crossing time and boundary arc
length, with Jacobian the absolute normal speed. Tangencies
and simultaneous crossings are null events for distinct rays.

Write K₀(d,b) for the probability of v·w ≥ b under density
max(0,u·v)/2, with u,w unit tangents and d = u·w. For
0 ≤ b ≤ 1 put l = √(1−b²). We have

    K₀(d,b) ≤ (1+d) l/2.                                    (5)

Indeed if d ≥ l the integral is d l, and if d ≤ −l it
vanishes. In the partial overlap case it is

    (1 + d l − b √(1−d²))/2,

by integrating cosine over the arc. Here √(1−d²) ≥ b, so
1−b√(1−d²) ≤ l² ≤ l. This proves (5). In particular the
sum for ±d is at most l. For −0.0103 ≤ b < 0 that sum
is at most 1.011 and each term is at most its value at
zero plus 0.011. The newly admitted arcs have total length
2 asin |b| and the sum of the densities is at most 1/2.

For a pair of required flips, charge the earlier crossing.
Over this short motion a change of membership crosses just
once, since consecutive visits to different antipodal caps
are separated by at least π/2 and each individual spherical
cap cuts a great circle in an interval. Let s be the time
remaining after the earlier crossing. Write x for the ray
crossed first, choosing its positive representative as above.
Use each of the two signs of the other ray y in turn. Put

    w = x·y ∈ {t,−t},         z = √2 p₀·y,
    m₀ = √(2−z²),             d = (2w−z)/m₀.

Here d is the dot product of the unit tangents towards x
and y. Use the sign of y in whose cap the inside endpoint
lies. Over the remaining arc y can change only with

    cos s−sin s ≤ z ≤ cos s+sin s.

At the first crossing the variable z for the indicated sign
of w is distributed as

    w + √(1−w²) cos φ,      φ uniform on [0,π].               (6)

It suffices to sum both sign choices, even at t = 0.

For B the outgoing crossing may be first or second. In
the first case y starts outside and has to end inside. In
the second case exchange the names so x is the incoming
ray, and y starts inside and must end outside. For the
two outgoing crossings there are two equal orders. The
half in C pays for just one. Thus for each sign in (6)
the conditional costs for C are bounded by

| Location of y | Cost | Threshold |
|---|---|---|
| Outside, z ≤ 1 | K₀(−d,b) | b = (sec s−z)/(m₀ tan s) |
| Inside, z ≥ 1 | K₀(−d,b) + K₀(d,b) | b = (z−sec s)/(m₀ tan s) |

For B alone omit the last K₀(d,b). These thresholds follow
by dotting p₀ cos s + v sin s with y. The bounds ignore any
further requirements on the initial point of the motion.
Multiply the costs by c/π and integrate over 0 ≤ s ≤ θ and
the distribution (6).

## 5. Integrating out time

Use τ = 1/50, λ = τ(1+τ), ε = τ²/2. For 0 ≤ a ≤ 1 put

    F(a) = √(1−a²) − a acos a,

and put F(a) = 0 above one. This is the integral from a to
one of √(1−a²/u²) in u. In the time integral set u = tan s/τ,
so ds ≤ τ du.

Outside, m₀ ≤ cos s+sin s ≤ 1+τ. Thus b ≥ (1−z)/(λu).
Also −d = (z−2w)/√(2−z²) increases with z for z ≤ 1
in the relevant range, so (1−d)/2 ≤ min(1,1−w). By (5)
the integrated cost divided by τ is at most

    min(1,1−w) F((1−z)/λ).

Inside, only w = t can contribute. We have m₀ ≤ 1 and
sec s ≤ 1+ε. If z ≥ 1+ε use b ≥ (z−1−ε)/(τu).
Otherwise the negative part of b is at most tan(s/2)/m₀,
less than 0.0103 since m₀ ≥ cos s−sin s > 0.978.
Consequently the integrated cost divided by τ for C is
at most

    F(max(0,z−1−ε)/τ) + 0.011 · 1_{z ≤ 1+ε}.

For B multiply the F term by min(1,1.023(1−t)). Indeed
(1−d)/2 ≤ (1−t)/m₀ since z+m₀ ≤ 2. Finally multiply
the averages of these bounds by cτ/π.

## 6. A one-dimensional certificate

Here are details for checking those averages with just integer
square roots and the inverse cosine bounds of 039. Bound F
above by a sum of 128 steps. At step r = j/128 for j from
one to 128 give the interval [0,r] weight

    F(r−1/128) − F(r).

This works by monotonicity. Write g = w+√(1−w²)−1 and
b₀ = 1−w+√(1−w²). In (6) the density of y = z−1 is

    1 / [π √(g−y) √(b₀+y)]        on [−b₀,g].

Use positive parts under square roots below. For w ≥ 0,

    (π/2) Pr(−λr ≤ y ≤ 0) ≤ [√(g+λr) − √g] / √(b₀−λ),
    (π/2) Pr(0 ≤ y ≤ v)   ≤ [√g − √(g−v)] / √b₀.

These follow by bounding the second square root of the
density below and integrating the first. Use v = ε+τr
or v = ε. Cap the first estimate at π/2 and the second
at π/4, using these caps also for nonpositive denominators.
The latter cap uses z ≥ 1 ≥ w. For w ≤ 0 there is just
the first estimate, with numerator √(g+λr) since g ≤ 0.

The function crossing() encloses these expressions on a dyadic
interval for t. The first difference decreases in nonnegative
g, the second is largest at g = v. The displayed scaling puts
a factor 2cτ/π² in front, less than 0.002866. All roundings
are outwards. For (4) certify the second inequality by comparing
Q plus the upper bound for C to 2H/9. As in 039 use Bernstein
coefficients and extrapolate the preceding secant of convex H
to bound it below. On the first interval use zero. Both
inequalities together take 234 final intervals.

Run `python3 -B crossing.py` here with assertions enabled.
The [script](crossing.py) also checks the two preliminary
bounds, the motion probability and the final comparisons
using [harmonic_overlap.py](harmonic_overlap.py). For the
univariate and simplex tests it uses rational Jₗ, obtained
by integrating from zero to c and negating for positive l.
