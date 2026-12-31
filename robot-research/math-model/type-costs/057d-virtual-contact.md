# Ten bases forcing two ones at low overlap need at least 28 rays

**Theorem, computer-assisted.** Suppose ten orthogonal triples of
distinct real rays in dimension three force both x and y to one.
Impose at most one 1 per perpendicular pair and exactly one in
each of the ten triples. Suppose the absolute inner product of
the two unit representatives is at most 1/3.

* At least **27 rays** must occur in the ten triples, even with
  other geometric triples left unrequired.
* If these are **all** the geometric triples, at least **28 rays**
  must occur.

Thus the pentagon connected-complement conclusion of
[055c](../pentagon-types/055c-ten-bases-cannot-force-a-clifton-pair.md)
holds through **31 rays**. By [055b](../pentagon-types/055b-twelve-bases-and-a-clifton-gadget.md)
the ten-base side of such a cut on twelve bases would force the two
ones at this overlap. There are at least four more rays in the small
component off the pentagon. No assumption of criticality is needed
for the forced-pair theorem itself.

The idea is to add a **virtual contact** between the terminals x and
y. A selection containing both terminals is now a failure, charged
to the weaker of x and y. This allows us to count the area of its
union with other failures at the same ray. The angular calculation
works at any terminal overlap below one. It gives a one-variable
integral with two different cutoffs.

## 1. Winners and terminals

Use the terms private (one listed base) and shared (at least two).
Discard unused rays, which can be set to zero. Each terminal must
occur since otherwise we could simply switch it off. A colouring
exists by [036](../frame-average/036-ten-bases-always-colour.md).
By [037b](../prescribed/037b-forced-one.md) the number n of remaining
rays is at least 23. Even after imposing all triples a system on at
most 22 rays would permit x to be zero.

Write r for the number of listed bases at a ray. Each neighbour
of either terminal is forced zero and therefore private, since at
least nine triples must miss it by [027c](../zero-arcs/027c-nine-required.md).
**Each terminal occurs at most twice.** Indeed select x and the
normalised projection of x onto the plane perpendicular to y.
This is impossible with the 10−r(x) triples missing x. But their
overlap is at least √8/3 > 31/33, so by [027h §2](../zero-arcs/027h-nine-context-cuts.md)
we need at least eight such triples. Use the same argument at y.

Choose a uniform direction p. Strength is the absolute projection
onto p, and the strongest ray in a base wins it. Ignore ties of
measure zero. Select every shared ray winning some base, then the
private winner in each base still unhit. These choices hit every
base. A conflict can only involve

* an extra pair, meaning a perpendicular pair in no listed base,
* two shared mates, meaning two shared rays together in a listed base,
* or the virtual pair x,y.

Indeed any actual conflict with a private ray in a listed base
would contradict the choice rule there. There must be a conflict,
since a colouring would select both x and y.

Charge each conflict to the weaker end. We may choose separate
positive comparison weights for individual pairs, leaving the
winners unchanged. At v let P(v) be the probability in units of
10⁻⁷ that v wins some base and loses a comparison with **any**
blocker, meaning an extra neighbour or, at a shared ray, a shared
mate. At a terminal include the other terminal as one more blocker.
We do not require the blocker itself to win. Then

    10⁷ ≤ Σ P(v).                                                 (1)

Throughout §2 and §3 all comparisons use ordinary strengths.

## 2. Two halves of a circle

Fix terminal x with m extra neighbours. There are no shared mates
at x. Orient the terminals to have nonnegative inner product d. Put

    q = √((1−d)/(1+d)),        1/√2 ≤ q ≤ 1.

Fold p so that t = p·x ≥ 0 is uniform on [0,1]. Its azimuth in
the perpendicular plane is uniform, measured from the projection
of y. For z > 0 put

    α_z(t) = acos(min(1,z t/√(1−t²))),       u = α_1(t).

At fixed t, each ordinary blocker beats x over a fraction 2u/π
of the circle. Winning a specified base requires t ≥ a = 1/√3
and avoiding the two perpendicular mate directions. For t ≥ a
this leaves fraction 1−4u/π. All these conditions are invariant
under a half-turn, so the same fractions hold on each half of
the circle. The fraction winning some base is bounded by

    L_r(t) = min(1,r(1−4u/π)),          t ≥ a.

The virtual blocker behaves differently on the two halves.
Indeed y beats x when

    |d t + √(1−d²) √(1−t²) cos θ| > t.

On the half with cos θ ≥ 0 this means cos θ > q t/√(1−t²).
On the other half it means −cos θ > t/(q√(1−t²)). Thus in the
two halves, with z = q and 1/q respectively, a bound on the
fraction charged is

    min(L_r(t), 2m u/π + 2 α_z(t)/π).

To integrate, switch at any chosen cutoff s in [a,1/√2] from the
first to the second bound. Define

    R_z(s) = √max(0,1−(1+z²)s²),
    H_z(s) = ∫_[s,1] α_z(t) dt/π
           = (atan(R_z(s)/z) − s atan(R_z(s)/(zs)))/π,
    B(r,m,s,z) = ∫_[a,s] L_r(t) dt + 2m H_1(s) + 2 H_z(s).

The formula for H follows by integration by parts. The first
integral uses H_1 up to the point where L_r reaches one, and
then length alone. The switch is at t = c/√(1+c²), with c = 1
for r = 1 and c = cos(π/8) for r = 2. The upper bound on the
probability before scaling is

    (B(r,m,s₊,q) + B(r,m,s₋,1/q))/2.                            (2)

**Endpoint rule.** For any fixed cutoffs and any interval of q,
the maximum in (2) is at an endpoint. Differentiate the two H
terms to obtain

    d/dq [H_q(s₊)+H_(1/q)(s₋)]
       = [R_(1/q)(s₋)−R_q(s₊)] / [π(1+q²)].

The numerator is nondecreasing. When the two cutoffs coincide,
the derivative is nonpositive up to q = 1.

Here are the resulting upper bounds. The last column uses both
cutoffs equal to 1/√2 so the ordinary blocker term vanishes, for
arbitrarily many marks. The other cutoffs are in `CUT` in
[virtual.py](virtual.py), in units of 1/10000.

| r | m = 0 | 1 | 2 | 3 | ≥ 4 |
|---:|---:|---:|---:|---:|---:|
| 1 | 373127 | 501433 | 543574 | 562616 | 595767 |
| 2 | 448723 | 655592 | 763588 | 820951 | 906815 |

In particular the bounds **491120+26240m** and **606210+78720m**
work at private and shared terminals respectively.

## 3. Paying by contacts

For a private nonterminal with m extra neighbours use

    P(v) ≤ 2A + B₀(m−2),           A = 155524,    B₀ = 26240.

This is the ordinary gap bound V(m) of
[046f §2](../winner-backup/046f-both-mates-and-high-rays.md),
weakened when m < 2. At a shared nonterminal use its bound
U(r,z,j,m) from the same section. Here z is the number of shared
mates and j the largest number in one base. We only need the
raw winner bounds, without any requirement on minimum degree.
For m = 0 and z = 0 or 1 at r = 2 use 0 or A respectively.

Two disjoint bases have at most one perpendicular pair between
them by uniqueness of a common perpendicular. Counting pairs
of bases gives a budget of 2·45 = 90 with the following charges.

* At each ray use r(r−1) for the pairs sharing it.
* For each extra pair of multiplicities r,s, the rs pairs of
  bases are disjoint and in contact. Use 2r−1 and 2s−1 at its
  ends, totalling at most 2rs.
* For shared mates, use only the pairs of other bases through
  the two rays. These are disjoint by the same uniqueness,
  and in contact. Use 2r−3 and 2s−3 at the ends, totalling at
  most 2(r−1)(s−1).

Thus for each nonterminal shared ray keep the maximum of

    U(r,z,j,m) − B₀ [r(r−1) + (2r−1)m + (2r−3)z]                (3)

over 0 ≤ m ≤ 10−r. Indeed each extra neighbour needs a different
base missing the ray. For a private nonterminal keep 2(A−B₀).
For the terminals keep 491120 or 606210−2B₀ according as r is
one or two. Adding 90 B₀ to all the retained amounts together
bounds the right side of (1).

The profiles in [virtual.py](virtual.py) require only integer
partitions and the shared counts of [046g §§1–2](../winner-backup/046g-extra-pairs-with-high-rays.md).
Partition 30−n into parts r−1 for the h shared rays. At each
record b,c, its numbers of bases containing two and three
shared rays respectively. Then z = b+2c < h, and j equals two
when c > 0, one when only b is positive and zero otherwise.
The numbers of bases containing one, two or three shared rays
are Σ(r−b−c), Σb/2 and Σc/3. Require integral counts with sum
at most ten, each large enough to allow the individual counts.
Use also

    Σ z² ≤ h(h−1) + 2 Σ c.

Indeed in the graph on shared rays joining mates, a pair has
at most one common neighbour. An adjacent pair has none unless
its listed base is wholly shared. Count paths of length two.
Choose zero, one or two of the rows (2,0,0) as shared terminals.
All other terminals are private.

| n | Profiles | Largest bound |
|---:|---:|---:|
| 23 | 710 | 9758026 |
| 24 | 262 | 9810506 |
| 25 | 93 | 9901504 |
| 26 | 33 | 9956593 |
| 27 | 11 | 10111424 |

This proves the first assertion. At n = 27 just two profiles
reach 10⁷. In both, x,y are private and the three shared rays
are centres, meaning r = 2. The centres all occur in a common
base, or the graph joining centres that are mates is a path.
The respective bounds are 10111424 and 10011682.

## 4. Adding the turn inequality

Now require all geometric triples. We explain the changes to
[055c §§3–4](../pentagon-types/055c-ten-bases-cannot-force-a-clifton-pair.md).
In particular, its octant argument gives k ≤ 7−r, improved to
6−r at a terminal, where k counts all bases missing the ray
and containing a neighbour. Write k = m+z+q′ with q′ counting
extra neighbours that are centres. For each of the two remaining
profiles a centre has q′ = 0, and a private ray q′ ≤ 1. In fact
any pair of centres is adjacent or already has a common neighbour
among the centres. An extra between centres would complete an
unlisted triangle in the path case, and no private ray can be a
second common neighbour in either case.

Use the comparisons, turn matching and fourth harmonic of 055c.
A centre with k ≤ 3 gets factor 1.05 in a comparison with a
private extra neighbour. All comparisons at terminals remain
ordinary, including the virtual one. At any ray write

    C = P + 18000 Σ D + 3000 L − 18000 M.

The **virtual** blocker enters only P. To recall the definitions,
for a blocker in a base calculation use β, its angle to the nearer
mate in a base through the ray missing that blocker, and

    D = (1−√2 tan β)₊,       X = cos²(2β),       j₄(X) = (−77+210X+35X²)/64.

For D take the minimum over eligible bases. In L add j₄(X) for
each contact of disjoint bases at that end, and at a centre add
(7+35 cos²(2α))/8 for the relative rotation α of its mate frames.
M is the maximum weight of a matching among the real blockers,
giving a pair b,c weight (1−2|b·c|)₊. Omit pairs in a common base
with the ray. With U₀ pairs of disjoint bases without contact,
(1) and the geometric inequality of 055c give

    10⁷ ≤ 78750 + 16000 U₀ + Σ C.                               (4)

The geometric inequality does not use any of the comparison
events, so adding a virtual comparison leaves it unchanged.

Move 43400 per boosted comparison or 7875 per unboosted
centre-private comparison from the private ray to the centre.
The private nonterminal bounds after transfer, in order m = 0
through 6, are

    0, 152100, 289300, 339700, 390100, 436115, 488230.

The change at m = 3 from 055c uses q′ ≤ 1, so at most one
comparison is boosted. The relevant tasks of
[040c](../turn-count/040c-tangent-turns.md) give 339700 or
383100−43400. With an unboosted centre the extra term in L
costs at most 7875, covered by the transfer. Hence private
nonterminals cost at most 188500+50400m.

We claim a terminal costs at most **431200+50400m**. The next
section proves this. Using the centre tables of 055c with q′ = 0
and the transfer, subtract 3·50400m at each centre. The maxima
are 325350 with both centre mates in the same base, 367520 with
one in each base, and 229600 with just one centre mate.

If W counts pairs of centre mates then

    Σ_private m + 3 Σ_centres m + 2 U₀ = 2(45−3−W).

This is exact by the pair count of §3 with no extra between
centres. Thus the bound in (4) is at most

    78750 + 22·188500 + 2·431200 + 2·50400(42−W)
        + the three centre maxima.

The totals are **9995400** for W = 3 and **9946870** for W = 2.

## 5. All angular corrections on the negative half

Here a terminal has one base, m ≤ 5 ordinary private blockers
and one virtual blocker. Put R = C−P. When q ≥ 19/20, add to the
ordinary costs of §4 the bound (2) with m = 0, q = 19/20, both
cutoffs 0.654. This works by the endpoint rule for equal cutoffs.

For 1/√2 ≤ q ≤ 19/20 use the positive half of §2 as before.
On the negative half, a union bound suffices for the virtual
event alone. Every ordinary event has the same mass on both
halves, so with P₀ denoting P without the virtual blocker we get

    C ≤ 10⁷ [B(1,m,s₊,q)/2 + H_(1/q)(a)] + (P₀+2R)/2.         (5)

The bracket still has its maximum at an endpoint by the same
derivative test with s₋ = a. The positive cutoff is in `CUT`.
The advantage is that the **doubled** corrections can be tested
using ordinary unweighted gap sums.

Use f(t) = 2 asin(sin(t/2)/√2)/π. In a quarter between mate
directions, put the blockers in order and sum 10⁷ f(gap) over
the gaps including the gaps to the endpoints. Subtract 10⁷/3.
This gives the contribution to P₀ by [036 §2](../frame-average/036-ten-bases-always-colour.md).
Add 36000 D + 6000 j₄(X) at each mark. Ignore all matching
savings, **except** at m = 2 with one mark in each quarter.
For these two marks at angles t and π/2+v subtract

    36000 (1−2|sin(t−v)|)₊.

The marks are nonorthogonal since the pair through x would
otherwise be in another geometric base. They are eligible for
the matching.

At multiples of Δ = π/480 maximise the sum in each quarter
by a longest path. For each number of marks and each final
mark keep the largest sum up through that mark. Closing with
the gap to the other mate gives the quarter bound. Test every
split of m, computing the exceptional two-mark case directly
at all pairs of knots.

For the grid error use a single uniform offset in [0,1), added
to all positions in steps before taking floors. The endpoints
are fixed. Each position, gap and difference rounds to adjacent
integers with its mean preserved. For a second derivative bounded
below by −K the interpolation costs at most KΔ²/8, also valid
with upward derivative jumps. Use the following bounds.

* Each gap costs at most 10⁷ Δ²/120 by 036.
* At each mark D has second derivative at least −3 on its
  positive branches, with upward jumps at the transitions to
  or from zero. The second derivative of j₄(X) is at least −35,
  since X″ ≥ −8, j₄ is convex and 0 ≤ j₄′ ≤ 35/8. Thus the
  mark costs at most 318000 Δ²/8.
* The negative matching term costs at most 72000 Δ²/8. All
  changes of branch occur at grid knots, including ±π/6 and
  zero, so this follows from the second derivative on each
  interval.

The total is below 40 for seven gaps, five marks and one
matching term. Here are the caps used and the resulting maxima
after including both ranges of q.

| m | P₀+2R ≤ | C ≤ |
|---:|---:|---:|
| 0 | 0 | 373127 |
| 1 | 151000 | 459465 |
| 2 | 287000 | 531550 |
| 3 | 361000 | 579415 |
| 4 | 425000 | 629815 |
| 5 | 477000 | 675830 |

Each entry in the last column is at most 431200+50400m, completing
the proof.

## Verification

Run `python3 -B virtual.py` in this directory with assertions
enabled. [The checker](virtual.py) uses the interval arithmetic
of [enclosures.py](../enclosures.py) and the raw shared prices
from [pressure.py](../winner-backup/pressure.py). It checks the
new angular inequalities, profiles and final totals. The local
prices used unchanged from 040c, 046f and 055c rely on the
checks in those notes. No placements of extra pairs are searched.
The assertions through `count()` alone give the listed theorem
and need none of the turn inequalities.
