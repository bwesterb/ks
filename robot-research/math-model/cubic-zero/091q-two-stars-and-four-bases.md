# Two stars and four further bases at every angle

Fix real rays X,A,B in dimension three, with A and B
distinct and both perpendicular to X. The **height** of a
ray is its squared inner product with X on unit
representatives.

**Theorem, computer-assisted.** Take any finite family of
rays with all perpendicularities and a list of orthogonal
triples. If at most **four** listed triples contain none
of X,A,B, one can select X and meet every listed triple
by an independent selection. Every selected ray can have
height **strictly greater than 1/100**.

There is no bound on the number of triples through A,B,
called the two stars. Geometric triples can be unlisted.
The count four is sharp. The 30-ray system of
[091n §2](091n-four-and-five-further-bases.md) forbids
X at one with five further bases. Its 27-ray subsystem in
§1 shows both why prescribing a highest slot as in
[091l](091l-two-stars-and-three-bases.md) fails here
and why the strict height guarantee cannot reach 1/9.

The theorem includes the existence assertion of
[091o](091o-perpendicular-stars.md) at a right angle
between A,B.

## 1. Applications

* For any two distinct rays A,B with common normal X,
  **at least five** bases of any real KS list miss
  X,A,B. This still holds if any of the three rays are
  external, since they can be adjoined and a selection
  restricted back.
* At least five of the bases missing X,A,B have **each
  slot of height less than 99/100**. Otherwise remove
  those with a slot of height at least 99/100 and apply
  the theorem. Adding all such high slots is safe since
  two perpendicular rays have heights summing to at most
  one.
* The same conclusions apply to any system forbidding
  X at one. Thus if every horizontal slot in the listed
  bases missing X belongs to {A,B}, at least **five
  full bases** are needed, where a full basis consists
  entirely of rays nonorthogonal to X. For ten listed
  bases missing X this allows at most five through A,B.

## 2. Which prescriptions extend over both stars

Use unit horizontal directions U,V so that

    A⊥ = span(X,U),      B⊥ = span(X,V),      p = U·V ≥ 0.

A prescribed nonhorizontal ray has representative X+z
with z horizontal. A collection of such prescriptions
extends with X to both stars if for every two members i,j,
allowing equal indices,

    1 + zᵢ·zⱼ ≠ 0,                                              (1)
    1 + pᵐ(zᵢ·W)(zⱼ·W′) ≠ 0,         m ≥ 0,                     (2)

where W,W′ belong to {U,V} and coincide exactly for even
m. Take p⁰ = 1 also when p = 0.

Indeed discard the bases through X and start with all
prescribed slopes z. If projection of a chosen slope onto
one of the two lines gives a leaf of a remaining pair,
add that leaf. This choice is forced since the partner
is perpendicular to the source. Iterate until closed.
A projection to the line of W sends z to (z·W)W, and
switching lines introduces the factor p. Thus two chosen
rays can conflict only at an equality excluded by (1),(2).
When both have been projected, count both sequences of
switches and the possible extra factor p from taking the
inner product of their final directions.

In every pair still unmet choose a shorter slope. Its
length is at most one since partners are z and −z/|z|².
It cannot conflict with the closure, which would then
contain its partner. Nor can two such choices conflict,
since two slopes of length at most one with dot product
−1 are partners in the same pair. Use one choice at
repetitions. Projection never increases length and height
is 1/(1+|z|²), so any strict lower height bound below
1/2 for the prescriptions persists. This proves the
criterion directly, also when a prescription is a leaf.

## 3. Comparing two slots over an angular box

Write the azimuths of U,V as −θ,θ with 0 ≤ θ ≤ π/4,
so p = cos(2θ). Use d(φ) for the horizontal unit direction
at azimuth φ. For height h > 0 write

    z = d(φ)/w,    w = √(h/(1−h)),
    u = cos(φ+θ),    v = cos(φ−θ).

For h = 1 take w infinite with arbitrary φ. Put
m₀ = wᵢwⱼ and δ equal to the circular separation of
the two azimuths in [0,π]. The simple test of 091l §2
asks that all five costs

    −cos δ,       −uᵢuⱼ,      −vᵢvⱼ,
                   −p uᵢvⱼ,   −p vᵢuⱼ                               (3)

be strictly less than m₀. This gives strict positivity
in (1),(2). With i = j only the mixed cost matters.
It satisfies −p uv ≤ p(1−p)/2 ≤ 1/8.

For distinct frames we also use two alternatives, both
permitted because (1),(2) require nonzero inner products.

* The first cost may instead be strictly above m₀.
* Either same-line cost in the first row may instead
  be strictly above m₀ if multiplying by p² makes the
  cost strictly below m₀. This handles the higher even
  powers in (2). The mixed costs must still pass the
  simple test.

The alternatives matter already with p = 0. For the
four forced lowest slots of 091n, some inner products
of representatives oriented towards X are negative.

### A bound independent of the two star directions

Each cost in (3) is at most

    cos³((π−δ)/3).                                                (4)

For a positive cost, view it as a product of direction
cosines along a path from d(φᵢ) to −d(φⱼ), using at most
two intermediate directions chosen from U,V. Orient
the intermediate lines successively to give acute or
zero turns. The last cosine is positive too by the sign
of the product. Pad with zero turns to length three.
The unsigned turns sum to at least π−δ. Concavity of
log cos on this range of individual turns proves (4).

Besides this test and ordinary interval products we can
use product-to-sum. For example, with Δ = φᵢ−φⱼ and
Σ = φᵢ+φⱼ,

    −2uᵢuⱼ = −cos Δ − cos(Σ+2θ),
    −2uᵢvⱼ = −cos(Δ+2θ) − cos Σ.

Exchange u,v by negating θ. These identities preserve
some dependencies lost by multiplying intervals separately.

## 4. A corner test for arbitrary pairs of frames

Repeat exceptional frames as needed to have four.
With no exceptions take just X and the shorter leaves.
For each exceptional frame write G for the maximum
height, φ for the azimuth of a highest slot, and use
β ∈ [0,π/2] as in 091l §3 to describe the other slots.
With d = d(φ) and e its positive quarter turn, the slots
up to signs and order are

    a = √G X + √(1−G) d,
    b = cos β Y + sin β e,
    c = sin β Y − cos β e,      Y = √(1−G) X − √G d.

When the relevant slot is nonhorizontal its slope is

    z_a = √((1−G)/G) d,
    z_b = (−√G d + tan β e)/√(1−G),
    z_c = (−√G d − cot β e)/√(1−G).

Here is a second way to prove the **simple positivity**
test for a pair of slots. Keep θ and both azimuths φ
fixed. For each of the two frames consider a rectangle
of G,β parameters on which the slot has positive height.
It suffices to check the corners of both rectangles.

Indeed each cost divided by m₀ is bilinear in the two
slopes, with U,V fixed. Fix either slope and write L for
the resulting linear functional of the other. The positive
part of L(z_a) is largest at minimum G. For the other slots
first move β to an endpoint using monotonicity of tan β or
−cot β. Then for y = √G the expression takes the form

    F(y) = (s+t y)/√(1−y²),       F′(y) = (t+s y)/(1−y²)^(3/2).

An interior strict maximum requires s < 0 and t = −s y,
so F(y) = s√(1−y²) < 0. Thus the positive part is bounded
by its endpoint maximum. Applying this successively to
both slopes proves the claim. The rectangles used for
this test may include parameters violating the height
order, which is harmless. By testing only eligible slots
we avoid the singular endpoints of the secondary formulas.

This argument cannot mix signs at different corners.
In [four_frames.cpp](four_frames.cpp), `better` first
tries the tests of §3, including the two alternatives.
If unsuccessful, `certain<false>` requires strict
positivity for every corner comparison. For a highest
slot the single interval bound from minimum G suffices.
All azimuth and star angles still vary in their original
intervals during the corner tests.

## 5. The covering

The closed parameter box has thirteen dimensions. Order
the four triples G,β,φ by nonincreasing G, with

    1/3 ≤ G ≤ 1,      0 ≤ β ≤ π/2,       0 ≤ φ ≤ 2π.

We can restrict the first φ to [0,π/2]. Negating U,V
together rotates the coordinates by π and a reflection
can interchange U,V.
The final coordinate is θ ∈ [0,π/4].

Use N = 2048 ticks per quarter turn, and index G by
G = (N+2k)/(3N) for 0 ≤ k ≤ N. Intervals include all
intermediate **real** values. Use the tighter of available
bounds from the ordering and

    (1−G) cos² β ≤ G,      (1−G) sin² β ≤ G.

In the arrays `minK` and `minB`, scan nonnegative integer
endpoints for the first one where the first comparison
is not excluded, fixing the other parameter. Monotonicity
then permits using that endpoint **minus one tick** as a
lower bound on the real parameter. The second comparison
uses the complementary angle. Prune impossible inequalities
or empty intervals.

For each remaining box build a graph on the twelve slots.
A slot is eligible if its height is certified strictly above
1/100 and it passes the self test of §3. Join eligible slots
of different frames when the comparison is certified by
§§3–4. A clique of order four proves the box by §2.
On restriction to a subbox any previous certificates remain
true. Retain them and recompute only changed data. The
first edge completing a clique has two adjacent common
neighbours. This is the test in `update`.

If still unresolved, bisect the first interval with largest
weighted width among those wider than one tick, including
the midpoint on both sides. The weights on k,β,φ are 4,3,3
and that on θ is 4. A terminal box must be proved or pruned.
Any unresolved box stops the checker.

### Integer enclosures

As in 091l §4 use Q = 2²⁰ for heights and trigonometric
values. [star_margin.py](star_margin.py) bounds cosines at
integer ticks with [enclosures.py](../enclosures.py).
Include both endpoints and any intervening extrema in
the cosine of an interval. Azimuths of the secondary
slots are

    φ + π/2 + T(G,π/2−β),       φ − π/2 − T(G,β),
    T(G,x) = arctan(√G tan x).

Use the continuous endpoint value T(G,π/2) = π/2 and
monotonicity in both arguments. Enclose T by comparing

    sin² t cos² x ≤ G cos² t sin² x

for trial angles t in [0,π/2], rounding the left up
and the right down to certify a lower bound. Reverse
the comparison and rounding for an upper bound.

For h/Q a height endpoint with h < Q, compute the floor
of Qw by integer square root of the floor of hQ²/(Q−h).
Add one for an upper bound at an upper endpoint. For
height one use 2³⁰ as a finite lower bound. The code
also uses 2³⁰+1 as a sentinel at an upper endpoint of
one. It precludes both alternatives of §3, since its
product with the upper bound for Qw of any eligible
opposite slot exceeds Q². In corner mode the alternatives
are disabled independently.

For (4) take the largest separation δ in the interval.
An upper bound b/Q for cos((π−δ)/3) follows by bisection
from the triple-angle formula. On Q/2 ≤ b ≤ Q the cubic
is increasing and it suffices to have

    4b³−3bQ² ≥ −cQ²,

with c a lower bound for Q cos δ. Round b³/Q upwards
to obtain (4) in units of Q². Other upper bounds use
interval products, the upper endpoint of p for nonnegative
costs, or the identities of §3. Strict comparisons are
made in units of Q² or Q³. Products for the tilt angle
tests are at most Q⁵ and use signed 128-bit arithmetic.
Other products fit in signed 64 bits. In particular
4Q³ = 2⁶², and products of lower bounds on Qw greater
than Q² settle the slot comparison immediately.

### Reproduction

In this directory run [four_frames.py](four_frames.py)
with assertions enabled and a C++20 compiler supporting
signed 128-bit integers. The argument sets the number of
workers and may be changed.

    python3 -B four_frames.py 2

The driver distributes the boxes at depth 16 in depth-first
order modulo 256. All workers see the same 60,188 such
boxes. Count nodes above that depth just once. The driver
checks that the 256 parts are complete and that the full
tree has twice the number of leaves minus one nodes.
The result is

    nodes 15547050571 passed 7773525286 pruned 0 depth 87

No unresolved box remains.
