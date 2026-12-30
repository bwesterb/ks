# More extra pairs from turns and the fourth harmonic

**Theorem.** Take an uncolourable family of 29 or 30 distinct real
rays in dimension three with exactly eleven orthogonal triples.
Count every perpendicular pair and every triple. Suppose that every
ray belongs to one or two triples and that each ray in two triples
has **at most one** such ray among its mates. Call the rays occurring
twice centres. Write s for the number of bases containing two centres
and E for the number of orthogonal pairs outside the bases. Then

| Rays | Centres w | s | Necessary E |
|---:|---:|---:|---:|
| 29 | 4 | 0 | ≥ 34 |
| 29 | 4 | 1 | **≥ 34** |
| 29 | 4 | 2 | **≥ 33** |
| 30 | 3 | 0 | **≥ 34** |
| 30 | 3 | 1 | **≥ 33** |

The 29-ray rows are [lines 7, 6 and 5](../flat-data/flat11.txt)
respectively. Line 7 was excluded by a larger search in
[026g](../flat-winners/026g-no-four-bowties.md). Here the proof
uses **no enumeration of graphs, degree profiles or colourings**.
The computation verifies inequalities involving at most five angles.
There is no assumption of criticality. The bound is a necessary
condition and leaves the minimum order open.

The key is to average once over directions and again over triples
and their pairs. The [turns of 040](040-turns-between-bases.md) make
this economical. An angular arrangement favourable to the winner
estimate uses up the possible pairs of bases without contact. Such
a pair cannot also make its largest contribution to the harmonic
sum of [036](../frame-average/036-ten-bases-always-colour.md).

## 1. Costs at one pair of bases

For two bases B,C write R for the orthogonal transition matrix and

    J = Σᵢⱼ P₄(Rᵢⱼ) = (35 Σᵢⱼ Rᵢⱼ⁴ − 63)/8,
    P₄(t) = (35t⁴−30t²+3)/8.

By the spherical addition formula as in 036, the sum of J over
ordered pairs of bases, including the diagonal, is nonnegative.
The diagonal value is 21/4.

Let V be the sum of the nine positive parts in the matrix
inequality of 040, with c = 209/400. We need the sharper joint bound

    V + J/25 ≤ 1/4.                                             (1)

Here are details of the [three-variable check](check_matrix.py).
If no entry is active then use J ≤ 21/4. Otherwise put an active
entry of absolute value a in the top left. Let d,e denote its
normalised row and column imbalances as in 040, ordered d ≤ e by
transposition. Permute the two remaining rows and columns so the
larger of the two relevant squares comes first on each side.

By the block description in 040, the squared entries in the opposite
block have the form

    ( √((1−x)(1−y)) ± a√((1+x)(1+y)) )² / 4,

where x is d or −d and y is e or −e. The signs in the formula
alternate across either row and either column. The other known
squares in the corresponding column and row are (1−a²)(1+x)/2
and (1−a²)(1+y)/2. The remaining square in each follows by summing to
one. Expansion gives an upper bound on the fourth-power sum of

    a⁴ + (1−a²)²(1+(d²+e²)/2) + (1+a⁴)(1+d²)(1+e²)/4
      + 3a²(1−d²)(1−e²)/2
      + a(1+a²)de√((1−d²)(1−e²)),

using the positive sign for the last term.

The checker bisects all three variables on [0,1] and rounds square
roots by integer square root below and the next integer above at
scale 2¹⁶. First try V ≤ 1/3 from 040. Otherwise, other active
entries can only occur on one diagonal of the opposite block.
Bound their contributions using intervals for the square t and
another square u in the same row or column. The imbalance is
|1−t−2u|/(1−t). Use its lower bound for each contribution and take
the larger sum on a diagonal. The smallest box side needed is 1/256.

## 2. A local sum at each ray

Write f₀(t) = (1−2t)². For a contact by x ⟂ y between disjoint
bases B,C, define Fₓ = f₀(|y·u|²) for either mate u of x in B and
similarly Fᵧ. Substituting the nine entries from §3 of 036 gives

    J = (−77+105(Fₓ+Fᵧ)+35FₓFᵧ)/32 ≤ j(Fₓ)+j(Fᵧ),
    j(t) = (−77+210t+35t²)/64.

If B,C share a centre and their mate pairs differ by α, then

    J = jₛ(cos² 2α),       jₛ(t) = (7+35t)/8.

There are w sharing pairs, one at each centre. Let U count the
disjoint pairs of bases without contact.

Use as blockers at x all its extra neighbours. At a centre x also
include its centre mate if present. This symmetric subset of the
eligible incidences of 040 deliberately omits private-to-centre
base edges. At x take

* D(x,y) equal to the minimum Fₓ over bases through x avoiding the
  blocker y,
* M(x) equal to the maximum sum of (1/3−2|y·z|²)₊ over disjoint
  pairs of its blockers y,z.

No two blockers at x are orthogonal. Otherwise they would complete
a triple with x, impossible for an extra neighbour, and there is
at most one centre mate. Supply each path by the bases attaining
the minima at its two ends. As in 040, distinct paths assigned to
a pair use distinct matrix entries. On a contact pair all these
entries contribute zero because the two blockers are nonorthogonal.
Thus

    Σₓ (M(x) − c Σᵧ D(x,y)) ≤ Σ_{U pairs} V.

Use (1) and the nonnegative sum of J. After multiplying by 30000
this yields

    Σₓ [30000 M(x) − 15675 Σᵧ D(x,y) − 1200 L(x)]
       ≤ 7500 U + 1200·11·21/8,                                (2)

where L(x) adds a term j(Fₓ) for **each** contact supplied by x
and a term jₛ for the two bases at x if it is a centre. Contact
multiplicity matters. An extra neighbour y gives one term per
choice of a base through x and a base through y. An adjacent pair
of centres gives one contact, using the other base at each.
These account for every contact since an orthogonal pair in a base
can give a contact only if each endpoint has another base.

## 3. Averaging over directions

Use the winner rule of [031b](../flat-continuation/031b-adjacent-centres.md).
For a uniform direction p the strength is |p·x|. Select every centre
strongest in some incident base. Add the private winners in bases
still uncovered. Every conflict is along a blocker edge from §2.
When allocating a conflict to the weaker ray, multiply the strength
of a centre by its comparison factor in §4 on an extra pair to a
private ray. All other comparisons are ordinary. These factors
leave selection unchanged.

Write P(x) for 10⁷ times the probability that x wins some base and
loses to some blocker in these comparisons. Uncolourability gives
Σ P(x) ≥ 10⁷. At each ray put

    C(x) = P(x) + 15675 Σᵧ D(x,y) + 1200 L(x) − 30000 M(x).

By (2) we must have

    10⁷ ≤ 7500 U + 1200·11·21/8 + Σₓ C(x).                     (3)

Use z for the number of centre mates at x, m for its extra degree,
q for the number of extra neighbours that are centres and
k = z+m+q. As in [031](../flat-continuation/031-endpoint-capacities.md),

    k ≤ 5 at private rays,     k ≤ 4 at centres,
    k(x)+k(y) ≤ 7 on each extra pair xy.

## 4. Local estimates

### Centres

The table gives the factor used at a centre and an upper bound
on C(x). The last column also includes a surcharge for each of
its m−q private extra neighbours, assigned here for convenience.
The surcharge is 34100 at factor 1.037, 51400 at factor 1.055
and zero otherwise, with one exception. In the row (0,1,0) use
a surcharge of 34100 even at factor one, allowing the private
neighbour to use the upper bound for a 1.037 blocker.

| z | m | q | Factor | C(x) ≤ | Including surcharges |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 1 | 6300 | 6300 |
| 0 | 1 | 0 | 1 | 267500 | 301600 |
| 0 | 1 | 1 | 1 | 267500 | 267500 |
| 0 | 2 | 0 | 1.037 | 389000 | 457200 |
| 0 | 2 | 1 | 1.055 | 410000 | 461400 |
| 0 | 2 | 2 | 1 | 528525 | 528525 |
| 0 | 3 | 0 | 1.037 | 452500 | 554800 |
| 0 | 3 | 1 | 1 | 578000 | 578000 |
| 0 | 4 | 0 | 1 | 648000 | 648000 |
| 1 | 0 | 0 | 1 | 180124 | 180124 |
| 1 | 1 | 0 | 1.037 | 371000 | 405100 |
| 1 | 1 | 1 | 1 | 396000 | 396000 |
| 1 | 2 | 0 | 1.037 | 473000 | 541200 |
| 1 | 2 | 1 | 1 | 562500 | 562500 |
| 1 | 3 | 0 | 1 | 618000 | 618000 |

The rows (0,0,0), (0,1,q), (0,2,2), (1,0,0) use the ordinary
bounds on P(x) of 0, 234938, 469875 and 155524 respectively from
[013](../flat/013-flat-pair-budget.md) and 031b. Simply add at
most 15675 per blocker, 2625 per contact and 6300 for sharing.
The remaining rows are checked in §6.

### Private rays

Write A = 155524, B = 26240. In this subsection remove all
surcharges from C(x), as well as the constant

    1200 j(0) (m+q).

The second removal leaves just j(F)−j(0) for each contact.
On this convention an upper bound is

| m | Upper bound after removals |
|---:|---:|
| 0 | 0 |
| 1 | A+10 |
| 2 | 2A−10000+20 |
| 3 | 2A+B+11300 |
| 4 | 2A+2B+2·11300+10000 |
| 5 | 2A+3B+3·11300+20000 |

For m ≤ 2 use the single comparison estimates of
[026d](../flat-winners/026d-no-33.md). After surcharges these give
A+10−57500F for each end, as checked by [check_count.py](check_count.py).
Here F = D(x,y). The endpoint addition is 15675F and the contact
addition is at most 2·1200·(35/8)F since j′ ≤ 35/8. This still
leaves at least 30000F in savings. For two blockers in different
quarters, §2 of [031d](../flat-continuation/031d-contact-triangles.md)
gives Σ F ≥ min(1,2|y·z|²). Adding the turn term thus saves 10000.
For two in the same quarter the ordinary pair bound on P(x) is
A+B by [011](../twelve-bases/011-bowtie-bound.md). If a surcharge
is paid, use the common-quarter bound 280416 for two 1.055 blockers
by monotonicity. Either way the saving exceeds

    10000 + 2(15675 + 2·1200·245/64),

covering all positive additions and the stated saving of 10000.

At m = 3 there can be at most two centre blockers. With q = 2,
both centres have k ≤ 2. At m = 4 there can be at most one,
again of k ≤ 2. Every centre of k ≤ 3 with a private contact is
covered by a surcharge, and the 1.055 row has k = 3. Thus §6
needs just the following cases. Bounds in this small table still
include surcharges but remove the constant 1200 j(0)(m+q).

| m | q | Ratio for centre blockers | Upper bound |
|---:|---:|---:|---:|
| 3 | 0 | 1 | 348400 |
| 3 | 1 | 1.037 | 382500 |
| 3 | 1 | 1.055 | 399800 |
| 3 | 2 | 1.037 | 416600 |
| 4 | 0 | 1 | 396000 |
| 4 | 1 | 1.037 | 430150 |

At m = 5 all blockers are ordinary. One quarter has at least
three blockers. Of its first four successive gaps, two consecutive
ones have total length at most π/4. Remove their common endpoint.
The change of P(x) is at most

    10⁷ (2f(π/8)−f(π/4)) ≤ B

by the gap formula and concavity in 036, with f as defined there.
The matching can ignore the added blocker. Hence we can use
396000+B+15675+1200·245/64, which suffices.

## 5. Counting the rays

There are r = 33−2w private rays. Let m₀ be the sum of m over
the centres, b the number of extra pairs between centres, and put

    d = Σ_private (2−m)₊,       h = Σ_private (m−2)₊.

Counting ends and contacts gives

    h−d = 2E−m₀−2r,
    Σ_private (m+q) = 2E−2b,
    U = 55−w−s−E−m₀−b.

Indeed an extra pair between two private rays gives one contact,
a mixed pair gives two and a pair of centres gives four. The s
adjacent pairs of centres give one each. These contacts are all
distinct as in §2. There are w sharing pairs.

The sum of private estimates in §4 after removals is at most

    2r A + (h−d) B − (A−B)d + 11300 h − 10000(r−d−h) + 660.

Here 660 covers the errors of 10 per end for E ≤ 33. At m = 4
or 5 the negative count in r−d−h supplies the extra 10000 or 20000.
Write Tᵢ for the last column of the centre table. Restoring the
constants and using (3) gives

    10⁷ ≤ F(w,s,E) + Σ_centres (Tᵢ−55040 mᵢ−2306.25 qᵢ) − 97984 d,
    F(w,s,E) = 2r A + (2E−2r)(B+21300) − 10000r + 660
               + 1200 (231/8 − 2E·77/64) + 7500(55−w−s−E).

This is increasing in E. Compare each adjusted centre summand to
a baseline of **389680** for z = 0 and **431120** for z = 1.
The table in §4 gives the following changes.

* At k = 4 the gain is at most 38160 for z = 0 and 21760 for z = 1.
* All other changes are nonpositive. At k ≤ 2 the loss is at least
  42560. At k ≤ 3 with q > 0 the loss is at least 40666.
* For z = 1 either of these losses is at least 81060.

It remains to use two elementary lower bounds on d.

1. For each pair of k = 4 centres in no common base without an extra
   edge from either to a centre mate of the other, count one unit
   of d. Indeed these centres cannot be adjacent by the k sum bound.
   By [Rule V at equality](../flat-continuation/031c-bases-and-ends.md)
   there must be an extra pair from one to a private mate of the
   other. A common centre mate is impossible since a centre has at
   most one centre mate. The private target has k ≤ 3 and z,q,m ≥ 1,
   hence z = q = m = 1. It determines this pair uniquely.
2. With four centres, no extra pair among them and all k ≥ 3,
   any k = 4 centre forces d ≥ 1. Otherwise its outgoing extra
   pairs must all reach private rays in loose bases since a
   non-loose target would have z+q+m ≥ 4. Rule V then requires
   each of the 3−z other centres outside its bases to have an
   extra pair into one of its bases. A private target would have
   k ≥ 4, hence exactly four, so cannot be in a base with two
   centres. Two targets in the same base with one centre would
   give a k sum of at least twelve, contradicting the upper
   bound eleven in 031c. Also, two sources cannot use the same
   target since this would give k ≥ 5 there. Only 2−z bases are
   available.

Take E at the largest value to be excluded in each case.
The margin is 10⁷ minus F and the sum of the centre baselines.
The last column bounds the total change from those baselines
**including** −97984 d.

| w | s | E | Margin | Maximum change used |
|---:|---:|---:|---:|---:|
| 4 | 0 | 33 | 79417.5 | 76320 |
| 4 | 1 | 33 | 4037.5 | 2854 |
| 4 | 2 | 32 | 13350 | 0 |
| 3 | 0 | 33 | 49661.5 | 38160 |
| 3 | 1 | 32 | 58974 | 43520 |

Here is a hand check of the last column. Call k = 4 centres
saturated. An extra pair of centres forces a loss of at least
40666 at one of its ends since the k sum is at most seven.

* For s = 0 every pair of saturated centres costs a unit of d
  by part 1. With two or more, subtracting 97984 per pair leaves
  a nonpositive change. The displayed bounds suffice.
* For w = 3 and s = 1, two saturated centres on the shared base
  gain at most 43520. If the third and one of these are both
  saturated then d ≥ 1, or there is an extra pair of centres.
  Even all three gains together, less 40666, give at most 43520.
* For w = 4 and s = 2, a positive d outweighs all four gains.
  With d = 0 any gain requires a loss of at least 81060, by
  part 2 or by an extra pair of centres. This outweighs the
  other three gains.
* For w = 4 and s = 1, four saturated centres force d ≥ 2 by
  part 1. Otherwise when d ≥ 1 the change is at most
  2·38160+21760−97984 = 96. Suppose d = 0. Both z = 0 centres
  cannot be saturated by part 1. If a saturated z = 0 centre
  and a saturated z = 1 centre coexist, part 1 forces an extra
  pair to the remaining z = 1 centre, costing at least 81060.
  Otherwise the total gain is at most 43520 and any gain requires
  a loss of at least 40666 by part 2 or by an extra pair of
  centres. This leaves at most 2854.

The margin exceeds the change in all five rows. This proves the
theorem subject to the angular estimates.

## 6. Verifying the local angular estimates

Use [sample_turns.py](sample_turns.py) and
[check_turns.cpp](check_turns.cpp). For clarity, write

    H(r,u) = r |cos u| / √(1+r²cos²u),
    L₀(u) = max(H(1,u), H(1,u−π/2)).

At a private ray the winning threshold is L₀(u). At a centre it
is min(L₀(u),L₀(u−α)), where 0 ≤ α ≤ π/4 by reflection. When
there is a shared mate put it at angle zero. The other blockers
have angles βᵢ in [0,π]. P(x) is the azimuthal mean over u modulo
π of the positive part of the maximum blocker value H(rᵢ,u−βᵢ)
minus the winning threshold, multiplied by 10⁷. This follows by
conditioning on the uniform absolute axial component, as in
[026](../flat-winners/026-weighted-conflicts.md). The ratio rᵢ is
the weight of the blocker relative to x in this comparison.

Bisect all angles simultaneously down to a grid with N = 1024
steps per π. Begin testing at box side π/4. Among equal types
of extra blockers keep angles ordered. At each box use a lower
bound on M(x) by taking the smallest turn value on the interval
of each difference and then the maximum matching. The minimum
is at an endpoint or a multiple of π. For the other terms take
the largest sum at a corner and add the following corrections.

For side δ round each angle independently to neighbouring box
endpoints, preserving means. The blocker correction to the mean
of P(x) is at most 10⁷·5δ²/32, and the α correction at most
10⁷δ²/15 by [031e](../flat-continuation/031e-path-of-high-rays.md).
The curvature estimate there also holds through ratio 1.055
since (1+3·1.055²)16/(25√5) < 5/4. The trapezoidal calculation
uses azimuth step π/(2N) and costs at most 10⁷·5π²/(192N²).
Directed samples of H use units of 10⁻⁹.

The function cos²(2β) has second derivative at least −8. Thus
its rounding correction is at most δ² per independent angle in
the argument, using variance at most δ²/4. The correction for
j or jₛ composed with it is at most 35δ²/8 per angle by
convexity and the derivative bound on [0,1]. For the smooth
terms one can allow

* 15675·8 δ² for the imbalance terms,
* 1200·(35/8)·14 δ² for the harmonic terms.

Indeed there are at most four blockers with at most two angles
per imbalance. At a centre, each extra contact to a private ray
uses one unshifted and one shifted term, costing three angle
corrections, doubled for a centre neighbour. Here m+q ≤ 4.
Allow two more for the shared mate and the sharing pair.
At a private ray only unshifted terms occur.

One extra correction is needed at a centre where the minimum of
cos²(2β) and cos²(2(β−α)) can switch branches. This requires
2β−α crossing a multiple of π/2. Keep the original minimising
branch in the smooth estimate. The expected excess of this
branch above the rounded minimum is at most 3δ since the two
derivatives in β are bounded by two in magnitude, the derivative
in α by two, and each expected absolute displacement by δ/2.

Combining, for a box of side wπ/N add

    ceil((25000000 w² + 3000000)/N²)

plus ceil(150000 w/N) for each possible switch. All table entries
are rounded outwards. A box not yet covered by the claimed upper
bound is subdivided again. Any unresolved box at the final grid
causes a nonzero exit. The two tight centre estimates, 473000 and
452500, used 4680 and 131169 boxes respectively.

Run from this directory with assertions enabled.

```sh
python3 -B check_matrix.py
python3 -B check_count.py
g++ -std=c++17 -O3 -march=native check_turns.cpp -o /tmp/ks-turns
python3 -B sample_turns.py | /tmp/ks-turns
```
