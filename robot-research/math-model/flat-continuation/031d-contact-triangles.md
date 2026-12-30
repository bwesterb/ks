# Angular losses on five- and six-cycles

**Theorem.** Under the assumptions of
[031b](031b-adjacent-centres.md), let H and P count the following
triangles of bases. Choose three pairwise disjoint bases with an
extra perpendicular pair between each two. Require all endpoints
of those three pairs to be private rays of extra degree at most two.

* For H, the two contacts at each base use different rays.
* For P, the two contacts at one base use the same ray.

Take any collection of these triangles sharing no extra pair.
Then

    52840 H + 40190 P ≤ 52480(E−32) + 50436.

In particular **E ≥ 32 + H**. Setting H = P = 0 recovers the lower
bound of 031b by a small count on the four centres alone. It uses
391 degree rows and the angular bounds of 031b, with no placement or
colouring search. At E = 32 no triangle of the first kind can occur.
At E = 33 there cannot be two with disjoint sets of extra pairs.

The geometric inequalities below apply to **any** five or six
distinct real rays in dimension three forming an orthogonality cycle.
They do not require a KS hypothesis. They also allow some ends to
be omitted, useful when a contact involves a centre or a higher
degree private ray.

## A sharper count at the four centres

Number the centres 0 to 3 with 0 and 1 in a common base. Use the
notation and charges of [031b](031b-adjacent-centres.md), including
all its weight factors. Put

    A = 155524,   B = 26240,   D = A−B = 129284.

At a centre i let Cᵢ be its cost including surcharges. Write d for
the sum of max(0,2−m) on private rays. The excess over one of the
charge allowance in units of 10⁻⁷ is

    2B(E−32) + V − Dd,    V = 50A + 14B − 10⁷ + Σ_centres (Cᵢ−B mᵢ).

We claim **V − Dd ≤ 50436**. Here are three lower bounds on d.

1. If m₀ = m₁ = 3 then d ≥ 2. Both centres have k = 4, with all
   six extra neighbours private. At most four can be in loose
   bases. Indeed each loose base can have only one contact with
   the base containing 0 and 1. A private target in a non-loose
   base has k ≤ 3 and z,q,m all positive, so z = q = m = 1.
   In particular such targets are distinct and each contributes
   one to d.
2. Count the unordered pairs i,j with kᵢ = kⱼ = 4, in no common
   base, without a direct extra edge, and with no extra edge from
   either to a centre mate of the other. Each such pair requires
   its own deficient private ray. By the equality case of
   [Rule V in 031c](031c-bases-and-ends.md) some mate of one centre
   must be adjacent to the other. The hypotheses leave only a
   private mate, and its adjacency to the other centre is extra.
   As in part 1 it has z = q = m = 1. Thus it determines the pair
   uniquely, and d is at least the number of these pairs.
3. Suppose there are no extra pairs between centres, every centre
   has k ≥ 3 and some centre x has k = 4. Then d ≥ 1. Otherwise
   x cannot have any private extra neighbour in a non-loose
   base. By Rule V every centre y in no common base with x must
   therefore have an extra edge to a private mate of x. The
   alternative via a third centre is impossible since the only
   edge on the centres is 01. The target has k ≥ 4, hence k = 4
   since k(y) ≥ 3. It cannot be the private ray in the base with
   0 and 1, which would have k ≥ 5. Each base of x containing
   just one centre can accept only one such target. Two would
   give k sum at least twelve, contradicting the nonnegative
   untouched count 11−Σk of 031c. If x is 0 or 1 there are two
   necessary targets and only one eligible base. Otherwise there
   are three necessary targets and only two eligible bases.

Take the maximum of these bounds and zero. Try every subset of
the five possible extra centre pairs, excluding triangles and
squares. With q now fixed, try q ≤ m ≤ 4−z−q, ordering m₀ ≤ m₁ and
m₂ ≤ m₃ by symmetry and imposing the k sum bound on each extra
centre pair. The function `centre_budget` in
[check_triangles.py](check_triangles.py) gives the claimed maximum
over 391 rows. In particular at E ≤ 31 the excess is at most
50436−52480 < 0, proving E ≥ 32 before using any cycles.

## Angular savings at a private ray

Write p(x,y) = (x·y)² on unit representatives, F(a) = (1−2a)²,
K = 57500 and ε = 10. For an extra neighbour y of a private x
with m ≤ 2, the charge bound can be decreased at the end (x,y) by

    K F(p(y,u)) − ε,

where u is either mate of x. The other mate gives the complementary
squared inner product and hence the same F. This is the single
comparison bound of [026d](../flat-winners/026d-no-33.md) and
[026e](../flat-winners/026e-centres.md) for all weights used in 031b.
At m = 2 one can sum the two single comparisons. The baseline
includes any surcharges, already assigned to the centre costs.

If the same private ray x is used twice, with blockers y,z, one
may instead decrease the bound for those two ends together by

    K R(p(y,z)) − 2ε,       R(a) = min(1,2a).

To see this, work in the perpendicular plane of x. Suppose y,z
are in different quarters between the two mate lines, at angles
α in [0,π/2] and β in [π/2,π]. Put δ = β−α. Their two F terms sum to

    1 + cos(2α+2β) cos(2δ).

If cos(2δ) ≤ 0 this is at least 1 + cos(2δ) = 2p(y,z).
Otherwise δ is within π/4 of 0 or π. Then α+β is within π/4 of π
and the sum is at least one.

For blockers in one quarter, the whole quarter bound saves at
least 2K against their two allowances, so it covers both forms.
Indeed [026e](../flat-winners/026e-centres.md) and its references
give a saving of A−B for ordinary blockers, for exactly one stronger
blocker, and for two of ratio 1.037. In the remaining cases compare
with two blockers of ratio 1.055 by monotonicity. The same directed
quarter calculation at N = 160 gives

    279276 + 1140 ≤ 281608 = 2A + 34160 + 51400 − 2K.

For the theorem as stated all three chosen contacts are between
private rays, so both blockers at a repeated ray are ordinary.

## The hexagon

Write the distinct rays in cyclic order r₀,…,r₅ with consecutive
rays perpendicular. Set

    pᵢ = p(rᵢ₋₁,rᵢ₊₁),      Lᵢ = F(pᵢ),

using cyclic indices. Then **Σ Lᵢ ≥ 0.920**. To verify it, let
a,b,c be the absolute inner products on the pairs 02,24,40 and
σ the sign of the product of those three inner products. When
the product vanishes either sign works. Then

    p₁ = a²,   p₃ = b²,   p₅ = c²,
    p₀ = (b−σac)² / ((1−a²)(1−c²)),
    p₂ = (c−σab)² / ((1−a²)(1−b²)),
    p₄ = (a−σbc)² / ((1−b²)(1−c²)).

For example r₅ and r₁ are unit normals to the pairs 40 and 02.
The inner product of their cross products gives the formula for
p₀. All denominators are positive by distinctness. The three
absolute inner products may be ordered a ≥ b ≥ c for the full sum,
which is symmetric.

Here and below digit strings list the retained indices. The bounds
also hold after cycling or reversing the hexagon.

| Retain | Lower bound on the sum |
|---|---:|
| 012345 | 0.920 |
| 12345 | 0.250 |
| 1234 | 0.150 |
| 1235 | 0.130 |

## The pentagon

Now let r₀,…,r₄ form an orthogonality cycle on distinct rays. Define
pᵢ as above and use L₀ = R(p₀), Lᵢ = F(pᵢ) for i = 1,…,4. Then
**Σ Lᵢ ≥ 0.700**. Take a = p₂, b = p₃ and t = a+b−ab. Then

    p₀ = (1−a)(1−b),
    p₁ = a(1−b)/t,       p₄ = b(1−a)/t.

Indeed in coordinates along r₂,r₃ and their normal, the squared
coordinates of r₁ and r₄ are (0,a,1−a) and (b,0,1−b). A unit normal
to these last two gives r₀ and the formulas above. Distinctness
gives t > 0. These bounds allow reversal keeping r₀ fixed.

| Retain | Lower bound on the sum |
|---|---:|
| 01234 | 0.700 |
| 0123 | 0.480 |
| 0124 | 0.690 |
| 1234 | 0.180 |
| 012 | 0.480 |
| 014 | 0.680 |
| 023 | 0.399 |
| 123 | 0.050 |
| 124 | 0.150 |

## Interval checks and application

Run `python3 -B check_triangles.py` with assertions enabled in this
directory. The script starts with the entire unit cube or square
and bisects every coordinate of any box still uncertain. Endpoints
are exact dyadics with denominator 2¹⁸. It bounds products, differences
and squares by their intervals, using the monotonicity of t in both
arguments in the pentagon. For a ratio, divide the lower numerator by
the upper denominator and conversely, rounding outwards. A zero lower
denominator allows the upper bound one by definition of p. A lower
numerator exceeding the upper denominator makes a box impossible.
Use the distance of each resulting p interval from 1/2 for F, and
its lower endpoint for R. All comparisons use integer arithmetic.
No box remained undecided on reaching the grid limit.

A triangle of the first kind gives a hexagon alternating contacts
and base edges. Each Lᵢ applies at the private end rᵢ of its contact,
since one cycle neighbour is its mate and the other its blocker.
Thus it saves at least 0.920K−6ε = 52840. A triangle of the second
kind gives a pentagon with the repeated ray at r₀. Its two blockers
use R and the other four ends use F, saving at least
0.700K−6ε = 40190. The two forms exhaust the possibilities under
the hypotheses. Two repetitions would give a square and three
would put the extra pairs in a triangle.

Sharing no extra pair prevents reusing any charged end. The
savings therefore add, proving the displayed inequality. More
generally one can use the partial tables on any of these cycles
for which the retained terms have the indicated private ends.
A retained pentagon term at r₀ uses both ends there. For fractional
weights on cycles it suffices that each directed end is used with
total weight at most one. For different quarters the two individual
F values dominate R together, and in a common quarter the saving of
2K covers the weighted total. Unused fractions of ends can keep
their unsharpened single bounds.
