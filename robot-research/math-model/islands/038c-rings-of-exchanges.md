# Returning to the starting island

Continue with the finite real uncolourable systems of
[038b](038b-touching-islands.md). A **transfer** changes just
one selected ray to another and moves the unique failure to a
different specified basis. We first allow any independent
selection with one failure. Then we consider actual islands.

Suppose m ≥ 3 different bases are missed successively on a
closed walk of m transfers. In particular the final selection
equals the initial one. Require that no missed basis is
repeated before this return.

**Theorem.** These transfers come from a single **induced odd
cycle** of m ≥ 5 rays, each of multiplicity exactly two. Each
specified basis on the walk contains one edge of this cycle.
The failure moves by two steps around the cycle.

If all the selections occur as islands, there is more.

* Representatives of the cycle rays can be chosen to make
  **all nonconsecutive pairs strictly positive**.
* The third rays in the m bases are distinct, and each requires
  a blocker among the rays selected throughout the walk.
  There must be **at least three** such fixed blockers. In
  particular the family has at least 2m+3 rays and m+3 bases.

The second part does not even require consecutive islands to
touch. For touching islands we give a further angle constraint
and an exact test in §4. The hypotheses on the walk matter.
Several simultaneous exchanges at a meeting and walks that
revisit a failed basis have not been excluded by this theorem.

## 1. Counting the changes twice

For a transfer deleting x and adding y, the two rays are
perpendicular by maximality of the first selection. They have
equal multiplicity, since the total multiplicity selected is
always T−1. Every specified basis of x except the newly missed
one must contain y, and similarly with x,y reversed. Hence both
multiplicities are at most two. The two missed bases before and
after the step are disjoint by the common-normal argument of
038b.

Let M be the m missed bases, Y the rays whose selection varies
at any time. Each ray in Y has been added at least once, so
|Y| ≤ m. Each basis in M contains at least two members of Y.
Indeed on arrival a ray in it is removed and on departure
a ray in it is added. They cannot be the same ray. Its only
blocker on arrival is the ray just added in the preceding
transfer, so restoring it immediately would undo that step
and repeat the preceding failure.

Count incidences with multiplicities in the full list.

    2m ≤ Σ_{F in M} |F ∩ Y| ≤ Σ_{x in Y} r(x) ≤ 2|Y| ≤ 2m.

Equality holds throughout. Each changed ray occurs exactly
twice, both times in M. Each missed basis has exactly two
changed rays. This also proves that the m transfers add each
changed ray once and remove it once.

Join two bases of M by an edge for their shared changed ray.
This is a simple 2-regular graph. Each transfer moves along two
edges with a joint middle basis, since the two exchanged rays
have a common basis. Thus the graph is connected and is an
odd cycle. Indeed on an even cycle all moves would stay in one
parity class. With three bases, two successive missed bases
would intersect. Hence m ≥ 5.

Write m = 2h+1 and label the ring in its own order as

    Fᵢ = {xᵢ,xᵢ₊₁,wᵢ},        i modulo m.

Here Y consists of the xᵢ. None of the third rays wᵢ can be
selected, since each belongs to a basis that is missed at some
time and it never changes. With Fᵢ missed the selection on Y
is uniquely

    xᵢ₊₂, xᵢ₊₄, …, xᵢ₊₂ₕ.                                     (1)

These are all consecutive length-h windows in the order of
step two. Every nonconsecutive pair of ring rays occurs in
one of them, so no additional perpendicularity on Y is possible.
In fact the distance in the step-two order is at most h−1
precisely for these pairs of distinct rays.

## 2. Why a fixed selection is necessary for islands

Let A be the rays selected throughout the walk. They meet all
bases outside the ring. Suppose for now that A is empty, hence
the ring comprises the entire specified list.

Choose unit representatives tⱼ of x₂ⱼ along the doubly infinite
step-two order with tⱼ·tⱼ₊₁ > 0. Write

    tⱼ₊ₘ = ε tⱼ,      ε ∈ {1,−1}.

Each length-h window is selected by an island. Its orientations
toward that island have positive mutual products and agree with
ours up to global reversal. Thus

    tⱼ·tⱼ₊ₖ > 0               for 1 ≤ k ≤ h−1,
    tⱼ·tⱼ₊ₖ = 0               for k = h,h+1,
    sign(tⱼ·tⱼ₊ₖ) = ε         for h+2 ≤ k ≤ 2h.

If ε is negative, **all the wᵢ can be selected**. To see this,
take normals of consecutive ring rays, using arbitrary signs.
For two normals the dot product, up to sign, is the determinant
of the 2 by 2 matrix of dot products between their endpoint
pairs. For adjacent edges this is nonzero by the absence of a
chord. For disjoint edges with adjacent endpoints there is just
one zero entry, so it is again nonzero.

For all other pairs of edges the product of the four signs is
ε. Indeed rotate the first edge to x₀,x₁ represented by t₀,tₕ₊₁.
The signs against these two representatives agree at each
remaining even index 2j and have product ε at each remaining
odd index 2j+1, excluding the adjacent endpoints. The other
edge has one of each parity. Thus the determinant cannot vanish
when ε = −1. Selecting all distinct third rays now colours the
whole family, impossible.

If ε = +1 the ring rays have pairwise nonnegative products,
strict off the cycle. No other ring ray xⱼ lies in the span
of xᵢ,xᵢ₊₁. Otherwise it is a linear combination with two
strictly positive coefficients. Each of its two ring neighbours
must then be perpendicular to both xᵢ and xᵢ₊₁, making these
neighbours equal. Consequently wᵢ has no blocker in (1). We can
add it and colour, again impossible. This proves A is nonempty.

## 3. Fixed blockers

Orient all ring rays towards one fixed selection a in A.
In every window these orientations give positive mutual products
by the cap condition applied also to a. Thus the positive case
of §2 always holds. Its span argument rules out repeated wᵢ
and prevents any wᵢ from being blocked by (1).

In the selection missing Fᵢ we must therefore have some aᵢ in A
perpendicular to wᵢ. This places aᵢ in the plane of xᵢ,xᵢ₊₁.
Two successive planes meet only along their common ring ray
since the wᵢ are distinct. Hence aᵢ ≠ aᵢ₊₁. The odd cycle
requires at least three different blockers. These all occur
in specified bases outside M, and no two can appear together
in one such basis. This proves both counts in the theorem.

In particular the sign-positive part of
[060d](../holonomy/060d-odd-rings.md) always applies here. Its
short proof gives a strict total turning cost above π√2 for
the turns sending the incoming ring ray to the outgoing one.

## 4. Testing actual touches

Orient A consistently, so that each a in A has positive dot
product with each xᵢ. This is possible by co-selection with
the fixed ray used in §3. The two windows exchanging xᵢ and
xᵢ₊₁ share A and the h−1 rays

    Rᵢ = {xᵢ₊₃,xᵢ₊₅,…,xᵢ₊₂ₕ₋₁}.

The islands touch precisely when

    z·(xᵢ+xᵢ₊₁) ≥ 1        for all z in A ∪ Rᵢ.                (2)

Indeed the only possible contact point with these orientations
is (xᵢ+xᵢ₊₁)/√2. Now use the closed-cap characterization of
038b §1.

For consecutive turns αᵢ = angle(xᵢ₋₁,xᵢ₊₁) ∈ (0,π/2),
a full circuit of touches requires

    tan(αᵢ/2) ≤ sin αᵢ₊₁,        tan(αᵢ₊₁/2) ≤ sin αᵢ.        (3)

For example xᵢ·xᵢ₊₃ = sin αᵢ₊₁ sin αᵢ₊₂ by expanding in
the basis of xᵢ₊₁,xᵢ₊₂ and their normal. Use xᵢ₊₃ in (2),
then reverse the order. For a pentagon this yields an explicit
individual bound. Put tᵢ = cos αᵢ. Then (2) requires the two
diagonal cosines from the one remaining ray to sum to at least
one, so tᵢ+tᵢ₊₂ ≥ 1 for every i. Also

    tᵢ² = (1−tᵢ₋₂²)(1−tᵢ₊₂²)

by the same expansion, as in
[060c](../holonomy/060c-cycling-pentagons.md).
Write u = t₂, v = t₃ with u ≤ v after reversing if necessary.
Substitution in the equations for t₁ and t₄ gives

    t₁² = (1−v²)u²/(u²+v²−u²v²).

Since t₁ ≥ 1−v, this implies

    v² ≥ u² ≥ v(1−v)/((1+v)(2−v)),
    t₀² = (1−u²)(1−v²) ≤ 2(1−v)/(2−v).

The first inequality forces v ≥ ρ, the unique root in (0,1)
of 3ρ + ρ² − ρ³ = 1. The last bound decreases with v, giving
**every pentagon turn at least acos(1−ρ²) = 25.416…°**.
This only uses the common ring rays in (2).

## 5. What happens in two examples

Run [island_sites.py](island_sites.py) from 038b with assertions
enabled. Count connected components in the graph on islands
that joins every touching pair.

| System | Isolated | Paths on 2 | Paths on 5 | Paths on 7 |
|---|---:|---:|---:|---:|
| Conway–Kochen 31 | 30 | 4 | 0 | 2 |
| Peres 33 | 4 | 0 | 12 | 0 |

In each case this exhausts the graph. Every step exchanges just
one pair and the missed bases along each path are distinct.
The theorem supplies necessary conditions for a closed circuit
in another system. It does not show that every component must
be a path.
