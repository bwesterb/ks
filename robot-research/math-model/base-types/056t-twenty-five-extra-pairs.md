# Twenty-five extra pairs on 29 rays with twelve flat bases

**Theorem, computer-assisted.** Let twelve listed orthogonal bases
cover 29 distinct real rays in dimension three, each occurring once
or twice. Impose exactly one 1 per listed base and at most one per
perpendicular pair. If the system is ray-critical uncolourable,
there are **at least 25 perpendicular pairs outside the listed bases**,
hence at least **61 perpendicular pairs in all**.

[056r](056r-blocked-candidates.md) reduces this to excluding
E = 24 on just the first two lines of
[flat12](../flat-data/flat12.txt#L1). Both systems contain the
same pentagon of bases. We use its geometry twice.

* A forced choice propagates along a path of candidates and can
  save the price of a mark. We integrate these savings together
  with the prices for extra pairs and rotations of bases.
* The event that the whole pentagon consists of candidates has
  probability at most **0.00805**. The planar mixed-area argument
  in §4 is independent of ray criticality and base counts.

We use the same units of 10⁻⁷ as
[046f](../winner-backup/046f-both-mates-and-high-rays.md).

## 1. The pentagon and the available charges

Use indices modulo five. The five bases on the ring are

    Bᵢ = {xᵢ,xᵢ₊₁,fᵢ}.

Two of the fᵢ are shared, at indices 4,0 on line 1 and 0,2 on
line 2. Call each such fᵢ a leaf. It also occurs in a base with two
private rays. Five more bases are loose. There are seven centres
(shared rays) and 22 private rays. The centre codes of 046f, in
the order x₀,…,x₄, then the two leaves, are

    22 21 11 11 21 20 20,      21 21 21 21 11 20 20.

A code ij lists the counts of centre mates in the two bases in
decreasing order. A full base consists of three centres.

Let m count extra neighbours at a ray, z the number of centre mates.
Write M = Σ_centres m, d = 48−M, H = Σ_private (m−2)₊ and Z = Σ_centres z.
The number of deficits, private rays with m = 1, is δ = 44+H−d.
Let U,D,D′ be the centre prices and base savings of 046f §§2–3.
In the following bounds sum these over all centres or all bases,
respectively. The two residuals before our angular deductions are

    R₁ = 155524 d − 129284 H + Σ U − Σ D − 10⁷,
    R₂ = 25·145450 d − 63500 H + 17(Σ U − Σ D′)
         + 8(446582 M + 122963 Z + 80500) − 25·10⁷.

These come from 046f (1),(2), replacing the odd-cycle term by
8·80500 via §4 below. We will need

    R₁ ≥ W,                         R₂ ≥ 17 W + 8 L,                 (1)

where W is a deduction from raw winner prices and L includes both
candidate deductions and further winner deductions at exchange rate
17/8. We compute W and L below, starting from the original prices
above, without taking any of the deductions of 056r a second time.

### Raw winner deductions

At a centre x let αₓ be the angle between its two mate frames
folded into [0,π/4]. Use

    F(α) = cos²(2α),      G(α) = F(α) + F(α)²/3,     A = 155524.

For a prescribed base containing x, winning it but losing to a
specified perpendicular blocker at angle β to one mate costs at
most A−60000 G(β). This is
[046c §1](../winner-backup/046c-six-cycle-savings.md), keeping
the bound 0.024(π/4−β)² there for the folded angle and using

    4(π/4−β)² = (arcsin √F(β))² ≥ G(β).

The transfers to private replacements in 046f can consume some
of the improvement. Let qₓ count bases of x containing at least
one deficit. Put λₓ = 1−qₓ/2. If the raw price U at x decreases
by Δ, at least λₓΔ is available after transfers, in either
inequality before multiplying by 17. Indeed the transfer in each
requesting base is a maximum of positive parts of the form
[Pₓ−constant]₊/2 in the raw mass Pₓ. Decreasing the substituted
bound on Pₓ by Δ costs at most Δ/2 per requesting base, even
with several offers in it. The remaining price is nondecreasing
in Pₓ. This applies before taking the uniform savings of 046f §3,
so those savings can be kept together with λₓΔ.

For W sum the following over the five ring centres x, using
G = G(αₓ), λ = λₓ.

| Code | Conditions | Deduction in W |
|---|---|---:|
| 11 | m = 0 | 120000 λ G |
| 11 | m = 1 | λ [120000 G − 10986]₊ |
| 11 | m ≥ 2 | 0 |
| 2j | j+m ≤ 2 | 60000 λ (2+j) G |
| 2j | j+m > 2 | 120000 λ G |

For 11, to lose to a centre mate requires winning the opposite
base. Use A−60000 G per mate, and for m = 1 use 234938 for the
one extra blocker by the code 00 bound in 046f. Here
2A+234938−535000 = 10986.

For 2j choose a full base at x, taking the first Bᵢ in index order
in a tie. As for U = 2A+V(j+m) in 046f, losing to a mate in the
chosen base requires winning the opposite base. Save 120000 G
there. In the remaining events x wins the chosen base. For
j+m ≤ 2 use the individual prices of its j opposite mates and m
extra blockers. The first j improve V(j+m) by 60000 j G.
In addition each extra blocker at angle b to a mate of the
chosen base saves at least 30000 G(b) after transfers since
λ ≥ 1/2. Use this last deduction only in L, where it is worth
63750 G(b). Also reserve the leaf deductions 120000 λ G ≥ 60000 G
for L, worth 127500 G there.

## 2. Forced choices and the two marker savings

Take a uniform direction p. Candidates are rays with strength
|p·x| > 1/√3. A mark means being the only candidate of some
base. Ignore equalities of probability zero. Use the candidate
graph of [045c §3](../threshold/045c-counting-shared-rays-once.md),
joining the two candidates in each base containing two.

At x with centre mate z, write C(z) for half the probability
that z and x are candidates and z is marked. This is the marker
charge directed from z towards x. For any ray y perpendicular to x
write H(z,y) for the corresponding half probability with y also
a candidate. This H with arguments is distinct from the degree
sum H. Write Y(z,y) = C(z)−2H(z,y).

### Chain saving

Suppose x belongs to a full Bᵢ with leaf fᵢ. For each centre z
in the opposite base of x, other than x, **deduct H(z,fᵢ)**.
Indeed on this event the candidate path starts z,x,fᵢ with z
marked. The path ends at fᵢ if that leaf is marked. Its two marks
then force the same parity class. Otherwise it continues for
one more step to a private ray in the class that cannot be chosen.
In both cases the half charge for the mark at z is unnecessary.
In the proof of 045c it is needed only for disagreeing marks or
to cover a possible missing half at an unmarked private endpoint
in the selected class. Neither occurs here. If both endpoints
are marked leaves, both halves can be dispensed with.

Each directed charge is used for at most one such path event since
there is at most one leaf in the opposite base. This saving is
compatible with removing extra prohibitions whose endpoint x is
forced unavailable by z. In fact we can remove all such prohibitions
before doing the path accounting.

### Extra pairs in full bases

For each centre x with a chosen full base {x,z,w}, take
m′ = min(m,2) of its extra neighbours y. By 056r §1, the half
charge at x for the extra pair xy can be reduced by

    H(z,y) + H(w,y).

These events are disjoint. Assign half of each of the two prices
C(z), C(w) to this neighbour. After the reduction the cost is

    (Y(z,y)+Y(w,y))/2.

For j+m ≤ 2 put k = 1, κ = 12000, P = 63800. Otherwise put
k = 0, κ = 0, P = 61000. We prove in §3 that for every y
at angle b to z,

    (Y(z,y)+κ G(α_z)+Y(w,y)+κ G(α_w))/2
      − 63750 k G(b)  ≤ 122963−P.                                 (2)

The term with k spends the extra-blocker winner deduction of §1.
For the remaining fraction 1−m′/2 of each C use
C(z) ≤ 122963−40000 G(α_z) by 056r §5.

Thus add m′P to L at each x with a chosen full base. For the
directed marker from z to x also add

    (40000 − (40000−κ)m′/2) G(α_z),

and likewise for the marker from w. Use 40000 G(α_z) on every
other directed marker from z. We drop these nonnegative angular
terms when z is a leaf. All these estimates price the full C
minus the extra-pair reductions, leaving the chain saving to be
deducted independently.

## 3. Integrating a marked path

Use azimuth as in 056r §2. Orient z vertically and p towards z.
Set a = 1/√3, t = p·z, r = √(1−t²), u = acos(a/r). Then

    a < t < √(2/3),         0 < u < π/4.

Let w complete the frame of x,z, irrespective of whether it is
listed, and write y = z cos b + w sin b with b in [0,π/2].
Let g = α_z. The azimuth θ in the x,w plane modulo π is uniform.
Reflecting if needed, the interval where x is a candidate and z
is marked is

    I = [−u,u] ∩ [g−π/2+u,g−u].

Indeed the other mate frame at z excludes arcs of half-width u
about its two directions, a quarter turn apart. Only the displayed
gap can meet the interior of [−u,u]. Conditional on θ modulo π
the two possible projections on y are t cos b ± r sin θ sin b.
Neither can be below −a since |r sin θ| ≤ √(1−t²−a²) ≤ a.
Set

    l = asin clip_[−1,1] ((a−t cos b)/(r sin b)),   v = min(u,|l|),

using l = −π/2 at b = 0. Counting how many of the two projections
exceed a gives

    C = (10⁷/(2π)) ∫ |I| dt,
    Y = (10⁷/(2π)) ∫ sign(l) |I ∩ [−v,v]| dt,       H = (C−Y)/2.

For v ≤ u the length in the second integral is

    min(2v, π/2−2u, [g+v−u]₊).

The other possible cross term π/2−g+v−u is no smaller since
g ≤ π/4. The first length uses v = u. Both lengths are
nondecreasing in g. In terms of c = cos u the unclipped
arcsine argument is

    (c − √(3c²−1) cos b)/sin b.

It increases with b and is convex in c. Thus Y increases and H
decreases with b.

### Directed computation

Use n = 2048 and angular ticks π/(4n). The
[Python generator](pentagon_prices.py) uses
[enclosures.py](../enclosures.py) to enclose cosines, squared
cosines, √(3c²−1) and the t widths of the u cells using
t = √(3c²−1)/(√3 c). The scale passed to the
[C++ checker](pentagon_prices.cpp) is 10⁹.

At each positive b tick, take the larger upper tick for l at
the two u endpoints of a cell. In taking the ratio, use the lower
sine denominator for a nonnegative upper numerator and the upper
denominator for a negative one. Round the arcsine up by searching
lower sine bounds, clipping at the last tick. Call the resulting
signed tick s. On u ticks [i,i+1] do the following.

* If s ≥ 0 take v = min(i+1,s) ticks and use u = i in the
  length formula. Multiply by the upper t width. This bounds
  the positive contribution above, with negative part bounded
  below by zero.
* If s < 0 take v = min(i,−s), u = i+1, and use the lower t width.
  This bounds the magnitude of the negative contribution below.
* For C take min(g,2i,2(n−1−i)) times the lower t width.

The dependence on g is always a capped ramp. The class
`Ramp` sums those functions by adding changes of slope at the
start and end of each ramp. The arrays `pos` and `other` bound
half the positive contribution above, and half of C plus half
the magnitude of the negative contribution below. The common
denominator for these halves is 16n·10⁹ before multiplying by 10⁷.
For g in [g₀,g₁] use the upper positive contribution at g₁ and
the lower negative magnitude and C at g₀. In particular H is at
least max(0,other[g₀]−pos[g₁]) at the upper tick for b.

For (2) maximise the resulting upper Y+κG over all adjacent
g ticks using G at the left endpoint. Pair complementary b
cells with upper ticks i and 2n+1−i, 1 ≤ i ≤ n. Bound G(b)
below by its value at i. The savings certified this way are
61408 and 63926, respectively. All evaluations of G use outward
rounded squares and division in the displayed formula of §1.

## 4. A mixed-area bound on five candidates

Take any five distinct real rays xᵢ with neighbours perpendicular.
Define

    tᵢ = (xᵢ₋₁·xᵢ₊₁)²,      a = t₀,      b = t₁,      d = a+b−ab.

All tᵢ lie strictly between zero and one. For example t₀ = 0
would give x₂ and x₄ both perpendicular to x₁, so x₃ would be
x₁. If all five are candidates, orient them towards p. The
distance-two dot products are positive by
[045b §1](../threshold/045b-odd-cycles.md), fixing the
orientation up to simultaneous reversal. Up to an orthogonal
transformation use

    x₀ = (1,0,0),                 x₁ = (0,1,0),
    x₂ = (√b,0,√(1−b)),           x₄ = (0,√a,√(1−a)),
    x₃ = (x₄ × x₂)/√d.

In particular

    t₂ = b(1−a)/d,       t₃ = (1−a)(1−b),       t₄ = a(1−b)/d.        (3)

Put R = |Σ xᵢ|, e = Σ xᵢ/R. Then

    R² = 5+2Σ√tᵢ ≤ 5√5.

Indeed the squared norm of Σ exp(2π i k/5) xₖ is
5+2 cos(4π/5) Σ√tᵢ ≥ 0.

### A containing polygon in the tangent plane

Write xᵢ = sᵢ e + uᵢ and rᵢ = |uᵢ|. Here 0 < sᵢ < 1 and Σuᵢ = 0.
Write p = (e+w)/√(1+|w|²) in the hemisphere towards e, with
w perpendicular to e. Including antipodes, the density in this
plane is at most 1/(2π). From p·xᵢ > 1/√3 we get

    −uᵢ·w ≤ h(sᵢ),         h(s) = r (√2 s−r)/(s+√2 r),     r = √(1−s²).

Indeed replace |w|² in the denominator by the square of its
coordinate along −uᵢ/rᵢ. The arctangent of this coordinate is at
most acos(1/√3)−acos sᵢ. Call the intersection of the five resulting
half-planes P.

The function h is concave. Direct differentiation gives

    −h″(s) r³(s+√2 r)³ = 6r + √2 s³ − 3√2 s r² − 2r³ > 0

using sr ≤ 1/2. Also h increases up to s = 0.7. In
h = √2 r−3r²/(s+√2 r) the partial derivative in s is positive
and the partial in r has sign √2(s²−r²)−2sr, negative there.
Thus Σ h(sᵢ) ≤ 5 h(R/5), with R/5 < 0.7.

### The comparison polygon

Construct a polygon Q with exterior unit normals −uᵢ/rᵢ and
corresponding side lengths rᵢ. Use cyclic steps of **two** in i.
To justify the order, write [x,y,z] for the determinant and set

    A₅ = Σ √(1−tᵢ),     B₅ = Σ √(tᵢ(1−tᵢ₊₁)).

The coordinates above give

    [xᵢ₋₁,xᵢ,xᵢ₊₁] = √(1−tᵢ),
    [xᵢ,xᵢ₊₁,xᵢ₊₃] = −√(1−tᵢ₊₂−tᵢ₊₄) = −√(tᵢ₊₁(1−tᵢ₊₂)).

The magnitudes follow from the Gram determinants and (3), and
the signs can be checked at a = b = 1/2 since none vanish on
the open unit square. Each [e,xᵢ,xᵢ₊₂] is negative, being a sum
of three negative terms divided by R. Thus successive planar
turns in step-two order have the same sign and magnitude below π.
The winding number is constant on the connected parameter square.
At a = b = (3−√5)/2 all tᵢ are equal and uᵢ·uᵢ₊₂ > 0, so each
turn is below π/2 and the winding number has magnitude one.
This proves the cyclic order. Rotating the −uᵢ a quarter turn
in the appropriate sense gives a closed convex polygon since
their sum is zero. In particular the normals surround zero and P
is bounded if nonempty.

Write Dⱼ = Σ [e,xᵢ,xᵢ₊ⱼ]. Summing the determinants gives
RD₂ = −A₅−2B₅ and RD₁ = 2A₅−B₅. Twice the signed area of Q
is the sum of determinants of ordered pairs of its successive
edge vectors, the earlier edge first. Average over the five
starting points. The weights at index separations 2,4,1,3 are
4,3,2,1 divided by five. Therefore

    |Q| = |3D₂−D₁|/10 = (A₅+B₅)/(2R).

### Area comparison and arithmetic

Suppose P has positive area. The mixed-area inequality gives

    2√(|P| |Q|) ≤ Σ rᵢ support_P(−uᵢ/rᵢ) ≤ Σ h(sᵢ) ≤ 5 h(R/5).

Here support_P(n) = max_{w in P} n·w. For completeness, normalise
two convex polygons to unit area. Match their horizontal sections
at heights cutting off equal area t below them, for 0 < t < 1.
For section lengths f,g the height derivatives are 1/f,1/g.
In a weighted Minkowski average of the polygons the section at
the weighted height has length at least the weighted mean of f,g.
Integrate in t. The product of this mean with the corresponding
mean of 1/f,1/g is at least one, so the resulting area is at
least one. Rescaling gives

    |Q+εP| ≥ (√|Q|+ε√|P|)².

For an upper bound shift each support line of Q out by ε times
the corresponding support of P. The resulting polygon contains
Q+εP and its area change to first order is the sum of side lengths
times shifts. The finite corner contributions are O(ε²). Comparing
linear terms proves the inequality.

Consequently the probability of five candidates is at most

    (5 h(R/5))² R / (4π(A₅+B₅)).                                  (4)

The function `odd_bound` checks (4) on a grid of 256² closed cells
for a,b. Rotate the indices first so a is largest. Then a ≥ 1/3
since tᵢ = (1−tᵢ₋₂)(1−tᵢ₊₂). Use the monotone endpoint bounds in (3),
upper R with the spectral cap, lower A₅+B₅, and π ≥ 3.14159.
Take c just above the upper R/5 and round each occurrence of
√(1−c²) outwards in h(c) using integer square roots. The upper
bound is **80486** in our units. The candidate graph has no other
possible odd cycle in our two systems, proving the odd-cycle cost
used in §1.

## 5. Evaluating the deductions and checking degrees

On the ring, the folded angle αᵢ is the fold of acos √tᵢ. Hence
F(αᵢ) = (1−2tᵢ)². For a leaf fᵢ the two chain savings at xᵢ and
xᵢ₊₁ from ring centres are

    H(xᵢ₋₁,fᵢ) with b = asin √tᵢ,
    H(xᵢ₊₂,fᵢ) with b = asin √tᵢ₊₁.

For instance fᵢ and xᵢ₊₁ are perpendicular axes in the plane
normal to xᵢ. On line 1 there are two more directed savings
between leaves through x₀, each at b = acos √t₀. In each direction
use the minimum of H+127500 G(g) over all g cells by §3, spending
the raw deduction at the starting leaf. On line 2 the leaf angles
are unnecessary. This finishes the definition of L.

### Finite rows for (1)

Use the surviving (M,H,δ) of 056r at E = 24. Split M in all
ways over the seven labelled centres. For δ deficits with at
most two per base, try each distribution among bases. Record
both sums of savings and the vector of qₓ. Negative residuals
already fail. For the remaining rows record R₁ and R₂ minus
8 Σ m′P in the second entry, the five slopes and offsets in
the positive parts for W, and the five angular coefficients in L.
The chain terms are common within a line.

If any base contains **three** deficits we may instead use the
loose-base deletion of 056r §4. It applies for arbitrary H and
δ ≥ 3 here. Every colouring after deletion must select all
three extra neighbours of the deleted rays. Other private rays
of any degree m still cost at most A m before transfers.
If j of the three targets are centres and k of those have no
full base, we need

    Σ U(m_new) + A(d−6+j) + J(k) − 10⁷ ≥ W_new.                    (5)

Here J is the simultaneous-winner bound of 056r §3, m_new
subtracts one at each centre target, and W_new uses qₓ = 0
throughout since no transfers are made. Try every choice of
j centre targets of positive degree. Two cannot share a listed
base, which would give two contacts between disjoint bases,
impossible by uniqueness of the common perpendicular. Retain
only the centre degree splits passing the preliminary raw test
with minimum savings at δ. Record (5) with second entry −1 to
indicate the absence of the mixed inequality.

### Verification

For each line, start with the whole unit square in (3). Bound
all tᵢ by monotonicity on each closed box. At a zero denominator
allow the full range. Bound F below by the value nearest tᵢ = 1/2
and bound each chain term as in §3. Every positive angular
deduction is rounded down. A box passes if each remaining row
strictly violates at least one required inequality throughout it.
Otherwise split it into four and continue with the unresolved
rows. Run from this directory with assertions enabled.

    g++ -std=c++17 -O3 pentagon_prices.cpp -o /tmp/ks-pentagon
    python3 -B pentagon_prices.py /tmp/ks-pentagon

| Line | Distinct rows, including (5) | Rows of (5) | Boxes at successive depths |
|---:|---:|---:|---|
| 1 | 410 | 1 | 1, 4, 16, 28, 36, 60, 96, 128, 128 |
| 2 | 126 | 0 | 1, 4, 12, 8 |

Every row fails on the entire parameter square. This excludes
E = 24 on both lines and proves the theorem.
