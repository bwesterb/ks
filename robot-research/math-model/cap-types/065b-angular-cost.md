# The exact angular cost of a zero prescription meeting every basis

Take T distinct required real orthogonal triples in dimension
three and impose every perpendicular pair. The marked rays A are
inside the open 45° cap about a unit pole p. Assume **every
required basis meets A**. It contains just one mark. Rays in
no required basis may be discarded, since we prescribe zero.
The same mark can occur in many bases.

Write θₛ for the angle of a mark s to p, and r(s) for the number
of required bases through s. All angle formulas use radians.

**Theorem, by hand.** If the marks cannot all receive zero then

    Σ_{s in A} r(s) asin(tan² θₛ) ≥ π.                            (1)

Equality is rigid. After dropping the bases with mark p itself,
there are exactly **two odd rings of the same size m**, one
turned 90° about p relative to the other, up to reflection and
relabelling. Here m = 3, 7, 11, 15, … . All 2m remaining marks
are distinct and have the same angle to p. The coordinates and
the meaning of the rings are in §1. Every such example attains
equality.

In particular for T ≥ 3 the common radius must be at least

    α(T) = atan √sin(π/T).                                        (2)

The lower endpoint is attained **exactly for T ≡ 6 modulo 8**.
It is about 35.26439° at T = 6, 25.25425° at T = 14 and
20.66880° at T = 22. In the first example the high rays
form two further geometric bases. The theorem counts required
bases and allows additional geometric ones. This is a result
about prescribed zeros, without any KS or criticality assumption.

## 1. The equality examples

Take the vertical direction p and use the horizontal unit
vector e(φ) = (cos φ, sin φ, 0). Put

    δ = π/(2m),        λ = π/2+δ,        a = sin δ,
    t = √(a/(1+a)),    u = √(1/(1+a)).

In each of two rings take m longitudes kλ, 0 ≤ k < m, using
an additional shift π/2 on the second ring. The required
basis at longitude φ has the three rays

    high     x(φ) = u e(φ) + t p,
    low      y(φ) = e(φ+π/2),
    marked   s(φ) = −t e(φ) + u p.

The angle of the mark to p is atan √a. All displayed rays are
distinct. In each ring λ is a step of order m modulo 2π since
(m+1)/4 is an integer coprime to m. The projected longitudes
modulo π have spacing π/m. As m is odd the sets of projected
lines of the two rings are disjoint.

Consecutive high rays in a ring have dot product zero, since
cos λ = −a. The two odd cycles thus allow at most m−1 high
selections in total. The low rays of one ring are paired
perpendicularly with the low rays of the other, allowing at
most m more selections. This cannot hit all 2m bases when the
marks are zero. The sum in (1) is 2mδ = π.

## 2. Turning around the pole

For a ray x outside the marks in a listed basis use a unit
representative. Write bₓ = (p·x)², so bₓ < 1/2, and define

    f(b) = asin(b/(1−b)),                0 ≤ b < 1/2.

Take a random horizontal line q, uniform modulo π, and select
every unmarked ray with |q·x| > 1/√2. This is independent and
has probability 1/2−f(bₓ)/π at x. Indeed the horizontal
projection has length √(1−bₓ), and the half-width of the
selection arc is π/4−f(bₓ)/2. This is the equatorial
calculation of [062b](../frame-cover/062b-spinning-a-frame.md).

For the two unmarked slots x,y in a basis at s we have

    bₓ+bᵧ = sin² θₛ,        f(bₓ)+f(bᵧ) ≤ f(sin² θₛ).

The last step uses strict convexity and f(0) = 0. Equality
requires one b to vanish. Since x and y cannot be selected
together, this bounds the missed angular length of the basis
by asin(tan² θₛ). The missed sets must cover the whole circle
of length π. This proves (1).

At equality every basis has a horizontal slot, and **the missed
sets tile the circle up to endpoints**. Bases through p give
zero missed length. In the other bases call the nonhorizontal
slot high and the horizontal slot low. All high rays are
distinct, since a high ray determines its unique perpendicular
horizontal ray and hence the basis.

## 3. Why the high rays must close up

Apply the cycle-cover argument of
[051n §1](../connectivity/051n-winding-number.md) to the graph
of all perpendicular pairs on unmarked slots, weighted by
their numbers of occurrences w(x). Place them on the circle
of **projected lines**, of length π. Adjacent projected lines
are distinct since bₓ+bᵧ < 1. The maximum independent weight
is at most T−1 by hypothesis. Thus there are directed cycles
covering every vertex at least w(x) times, with the sum of
their forward steps at most π(T−1). Here Σ w(x) = 2T.

For an edge xy a forward step is π/2 ± dₓᵧ where

    dₓᵧ = asin √(bₓ bᵧ / ((1−bₓ)(1−bᵧ)))
        ≤ (f(bₓ)+f(bᵧ))/2.

Indeed the two horizontal projections have dot product
−(p·x)(p·y). For the inequality use the geometric mean bound
by the arithmetic mean and convexity of asin on [0,1).
Equality requires bₓ = bᵧ.

Let v(x) denote actual visits in the cycles. Summing the
lower bound on steps gives

    π(T−1) ≥ Σₓ v(x)(π/2−f(bₓ))
           ≥ Σₓ w(x)(π/2−f(bₓ)) = π(T−1).

The last equality uses §2 and equality in (1). Every step
therefore uses equal heights and the shorter turn. No extra
visit is possible as the summands are strictly positive.
Each high ray is visited once and the high cycles have
constant positive height.

Orient high rays towards p. On one high cycle with d = f(b),
the actual longitude increment modulo 2π is −π/2−d. Indeed
its cosine is −sin d and its reduction modulo π is the
shorter step π/2−d. On a cycle of length l we get

    l(π/2+d) ∈ 2πℤ,       j = 2ld/π is a positive integer,
    l+j ≡ 0 modulo 4.

Summing gives Σ j = 2 by (1).

## 4. Why the two sizes agree

One cycle with j = 2 would have length l ≡ 2 modulo 4. Its
opposite vertices, l/2 steps apart, would have longitudes
differing by a multiple of π. Their two bases give identical
positive missed sets, contradicting tiling. Consequently
there are two cycles, each with j = 1 and length 3 modulo 4.

For such a cycle of size m, the longitudes modulo π have
spacing P = π/m and d = P/2. For a high longitude φ the
missed intervals on the horizontal circle are

    [φ−π/4, φ−π/4+d/2],    [φ+π/4−d/2, φ+π/4].

This follows by excluding the selection arcs of both the high
and the low ray. Reduce the union for one cycle modulo P,
starting at any one of its longitudes. Since m ≡ 3 modulo 4,
the two intervals meet to give **[P/4, 3P/4]**. Hence the
cycle covers m intervals of length P/2 separated by m gaps
of length P/2. The other cycle must cover exactly these gaps,
up to endpoints. Its size must be m too, and its projected
lines are shifted by P/2. On the full longitude circle the
shift modulo 2P is either P/2 or −P/2, equivalently a shift
by ±π/2 since m is odd. This proves the classification.

The bound (2) follows by replacing every angle in (1) by the
common radius and using monotonicity. At equality in (2) there
are no zero-cost bases, so T = 2m. Conversely §1 works for
every such m.
