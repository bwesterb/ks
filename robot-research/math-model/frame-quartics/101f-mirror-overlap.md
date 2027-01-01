# Mirror overlap gives the axial quartic through 35 rays

**Theorem, computer-assisted.** Let a finite family of distinct real
rays in three dimensions have required orthogonal triples, with all
perpendicular pairs imposed. Suppose a unit vector p gives a common

    K = Σ_{x in B} (p·x)⁴

on the required bases B, using unit representatives. If the family is
uncolourable, **at least 36 rays occur in the required bases**.

This improves the 31-ray range of
[101b](101b-the-axial-quartic-through-thirty-one.md) for exact equality.
The improvement uses every simultaneous miss of two bases at a
shared ray. In particular a shared **inactive** slot can contribute.
A graph on the missed bases controls the cost when three overlaps
apply at once.

## 1. Pencils and reflections

Use the notation of 101b. The squared heights x of any triple
sum to 1 and have sum of squares K. We may assume
1/3 ≤ K < 1/2 by 101b §1. Then 0 < x < 2/3. Orient towards p
and take horizontal azimuths. Write

    t(x) = √(x/(1−x)),        D(s) = π/2 + asin(s).

At perpendicular rays of heights x,y the smaller azimuthal distance
is D(t(x)t(y)). Within a basis the three smaller distances are
its three successive gaps, summing to 2π.

A height in a basis fixes the unordered pair of mate heights.
A basis through a fixed ray therefore has at most one alternative.
Indeed a mate of prescribed height can have only the two mirror
azimuths at the prescribed distance. It determines the third ray.
Reflection in the plane of the fixed ray and p interchanges the
possibilities. With equal mate heights it preserves the basis,
so the fixed ray is then private.

For the rest of the geometric argument suppose **K ≥ 0.44**.
The lower interval uses the original estimate in 101b with
a stronger numerical target.

## 2. A graph at one angle

Use any of the valid circle rules of 101b with nondecreasing
half-width f on the active interval. The angle selects an independent
set of rays. Ignore endpoints throughout. Make a graph with one vertex
per missed basis and one edge per shared ray whose two bases are both
missed. It is simple, of maximum degree three and has no four-cycle.
As in 101b, a four-cycle would give two opposite rays two different
common perpendiculars.

For every angle of an uncolourable family we claim

    Σ_B (1 − C(d_B)) ≥ 1,                                      (1)

summing over the missed bases with degrees d_B and putting

    C(d) = d/2 − binom(d,2)/6 − binom(d,3)/14.

Thus C(0),C(1),C(2),C(3) are 0,1/2,5/6,13/14. We prove (1)
on each nonempty component. Its height multiset is constant.

**Three distinct heights.** The two possible cyclic orders of
the sorted labels give a bipartition. Each sharing reflection
reverses this order. A singleton satisfies (1). Otherwise, for
d ≥ 1 the remaining weight 1−C(d) equals 1/(2(d²−d+1)).
For side sizes a,b, the sum of d(d−1) over the first side is
at most b(b−1) by the absence of a four-cycle. Cauchy–Schwarz
and its counterpart on the other side give

    Σ_B (1−C(d_B)) ≥ (a²/(b²−b+a) + b²/(a²−a+b))/2 ≥ 1

as in [101c §2](101c-overlap-at-any-multiplicity.md#2-a-bipartite-graph-at-one-angle).

**Repeated height.** Only slots at the repeated height x
can be shared. The component is a path or cycle. In a cycle
the successive shared rays, all at height x, advance in steps
of a common smaller distance δ strictly between π/2 and π.
The direction of advance cannot reverse since the successive
shared rays are distinct. A triangle is impossible and a
five-cycle requires δ = 4π/5. Then x/(1−x) = cos(π/5), giving
x = 1/√5 and K = 2/5 + (1−2/√5)² < 0.44. Thus every cycle
has at least six vertices. Its vertices leave at least one
in total, and the two ends of a nontrivial path already
leave one.

## 3. Exact overlap at a slot

For one rule write μ for angular length divided by two. With slots
indexed by increasing height, let Fᵢ be their half-widths, zero if
inactive. The missed set of B has μ-measure L = π−Σ Fᵢ.
Define Eᵢ to be the angles missing B and also missing its reflection
at slot i. Even at a private slot this second basis may be defined
formally. Put Jᵢ = μ(Eᵢ).

Here are explicit formulae with [u]₊ = max(u,0).
Take slot i as azimuth zero and write F = Fᵢ. On [0,π]
each active mate and its reflected copy exclude just the interval
centred at its positive azimuthal distance with its given half-width,
clipped to [0,π]. Indeed on this semicircle the copy at the positive
azimuth is at least as close as the copy at the negative azimuth.
Symmetry makes the remaining length in [0,π] exactly Jᵢ.

* With no active mate, Jᵢ = π−F.
* With one active mate of distance d and half-width U,

      Jᵢ = [d−U−F]₊ + [π−d−U]₊.

* With two active mates put their distances in order d ≤ e.
  Their half-widths satisfy U ≤ V in that order. Then

      Jᵢ = [min(d−U,e−V)−F]₊ + [π−e−V]₊ + [e−d−U−V]₊.

The last expression counts the initial, final and possible middle
gaps. An active i has F+U ≤ d and also F+V ≤ e when applicable.
The formulae include an inactive i with F = 0.

## 4. Paying for multiple overlaps

Use the marks from 101b §2. For an active i, their length in
each direction gᵢ is the first term of the respective Jᵢ formula
above. This includes gᵢ = π−F with no active mate. At an inactive
slot set gᵢ = 0. These marks have μ-measure gᵢ and belong to Eᵢ,
since the two directions of marking are exchanged by reflection.

Let m be the number of active slots. Two active slots i,j with
distance d have marks intersecting in μ-measure

    oᵢⱼ = [gᵢ+gⱼ−d+Fᵢ+Fⱼ]₊/2

plus, only if m = 2,

    [gᵢ+gⱼ−(2π−d)+Fᵢ+Fⱼ]₊/2.

Indeed on each intervening gap of the basis the two marks issue
from opposite ends. There is only the short gap for this pair
when m = 3. Put oᵢⱼ = 0 if either slot is inactive.

Define

    Qᵢⱼ = min(Jᵢ,Jⱼ, Jᵢ−gᵢ+Jⱼ−gⱼ+oᵢⱼ),
    Q₁₂₃ = min(minᵢ Jᵢ, Σᵢ (Jᵢ−gᵢ)/max(1,3−m)).

These bound the μ-measures of the respective intersections of E sets
from above. For two sets, outside the common marks at least one
relevant mark is absent. For three sets no angle has more than two
marks, or more marks than active slots.

With sᵢ indicating a shared slot, put

    H(B) = L − Σᵢ sᵢ Jᵢ/2 + Σ_{i<j} sᵢsⱼ Qᵢⱼ/6
             + s₁s₂s₃ Q₁₂₃/14.

In (1) the degree at B counts exactly the shared slots with the
angle in Eᵢ. Thus integrating (1) and increasing intersection
terms to the Q bounds gives

    Σ_B H(B) ≥ π.                                               (2)

## 5. Integer verification

Run in this directory with standard Python 3 and assertions enabled,

    python3 check_mirrors.py

The checker [check_mirrors.py](check_mirrors.py) uses
[mirror_rules.json](mirror_rules.json) and imports the pair
test and cell enclosures from [check_circle.py](check_circle.py).
The output ends with

    verified 13 intervals and 101919 boxes

The certificate format and arithmetic of [101b §4](101b-the-axial-quartic-through-thirty-one.md#4-checking-the-certificate)
apply. For K in the first interval through 0.44 use its original
symmetric marks, rescaling the target from 31 to 35. In the rest
use H from §4 above. In either case check, for all triples of
heights in the interval and all eight shared-slot patterns,

    35 Σⱼ wⱼ Hⱼ(B) < π (Σⱼ wⱼ) (3−Σᵢ sᵢ/2).

The sum of the rightmost factors over the bases is the number of
covered rays. Thus (2), or its original version on the first
interval, proves the theorem.

For clarity, the following are the extra rounding details.

* For each slot pair use the lower distance bound in 101b. An upper
  bound is 2π minus the lower bounds for the two other distances.
* Test every possible suffix of active slots. As before a full arc
  above the upper threshold gives zero cost. For the other choices
  use an upper bound on L and lower bounds on each gᵢ and Jᵢ
  from the interval formulae of §3. Use lower bounds for the
  intervening gaps in the oᵢⱼ terms.
* This gives an upper bound on **the combined H**. To see the
  rounding direction, first decrease the intervening gaps. This
  increases or preserves oᵢⱼ. Then decrease the g values. At
  fixed J, each Qᵢⱼ is nonincreasing in gᵢ and gⱼ since oᵢⱼ
  increases with slope at most one in each. The same monotonicity
  holds for Q₁₂₃. Finally decrease J. An increase of one unit of
  a shared Jᵢ would decrease H by 1/2 before the Q terms and
  increase those terms by at most 2/6 + 1/14. Private Jᵢ
  have no effect. This justifies using lower bounds throughout.
* The routine costs uses 84 times H in the fixed precision of
  101b. The pair variables o01,o02,o12 store twice the mark
  intersection in those angular units before scaling by 84.
  All denominators in that routine divide 84.

The search for the rules used linear programming and samples
of the height triples. For positive parts in J one can fix a
choice of branch from a previous solution to get a linear lower
bound, and use auxiliary variables below the terms of a minimum.
For Q one can fix the minimizing choice for an upper bound.
Only the integer certificate is needed for the proof.
