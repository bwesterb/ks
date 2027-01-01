# Two perpendicular centres allow four more bases

**Theorem, computer-assisted.** Fix any real orthonormal frame
in dimension three. Impose all perpendicular pairs and a
finite list of orthogonal triples. If at most **four** listed
triples miss the frame, **each** of its axes can be prescribed
at one, separately. The axes may be external, with their
perpendicularities imposed. There is no order restriction.

**Sharpness.** [091n](091n-four-and-five-further-bases.md)
gives 30 rays with all geometric bases required, five missing
the frame, and one axis forced zero. Also at four one cannot
in general prescribe a highest slot among the further bases.

Equivalently give X one, with A,B perpendicular centres in
X⊥. Take arbitrarily many bases through A or B, called the
two stars. They can be met together with **any four further
bases**. Unlike [091l](091l-two-stars-and-three-bases.md),
the calculation uses perpendicular centres. The conclusion persists
for centres sufficiently close to perpendicular, as explained
in §6.

The main calculation uses bounds on **differences of logarithms**
in a fixed frame. Each perpendicular pair defines a strictly
monotone curve among three sums of log coordinates. Its
inverse is simple, giving bounds in both directions. The
calculation uses integers only.

## 1. Removing the stars

Take X vertical and A,B the first and second axes. Set
horizontal rays in X⊥ to zero. Write every other ray as (x,y,1).
A basis through X is already met. Every remaining basis
containing A or B is a star pair of leaves

    (0,t,1), (0,−1/t,1)     or     (t,0,1), (−1/t,0,1).

Two leaves in different stars have product one. Within a star
the perpendicular pairs form a matching. Thus given one choice
(x,y,1) per further basis the following conditions suffice.

* No two chosen rays are perpendicular.
* Between any two chosen rays neither the two x coordinates
  nor the two y coordinates have product −1.

Indeed two exclusions in one star pair would violate the
second condition. Choose any allowed leaf of each pair,
reusing choices at repetitions. When a chosen ray is a leaf,
its mate is excluded. We can now assume exactly four further
bases missing the frame by repeating bases if needed. If
there are none, the stars alone suffice.

## 2. Interior rays and quadrants

An interior ray has all three coordinates nonzero. Its quadrant
is a number from 0 to 3 with bit 0 marking a negative x and
bit 1 a negative y, using last coordinate one. Perpendicular
interiors always have different quadrants.

Each further basis has at most one noninterior. Indeed two
noninteriors off the axes either have just one overlapping
coordinate, or belong to one plane and complete with an axis.
There are ten possible forms.

| Form | Interior quadrants | Other slot |
|:---|:---|:---|
| 0,1,2,3 | All except the indicated one | None |
| 4,5 | {0,3} or {1,2} | Horizontal |
| 6,7 | {0,2} or {1,3} | A leaf (t,0,1) |
| 8,9 | {0,1} or {2,3} | A leaf (0,t,1) |

For a horizontal slot the two interiors have proportional
horizontal parts, with negative proportionality by their
perpendicularity. For the leaf (t,0,1) the two interiors
have the same x = −1/t and opposite signs in y. The other
leaf type is analogous.

An interior choice covers its quadrant. A leaf choice covers
both quadrants whose signs it satisfies weakly. If all four
bases cover a common quadrant the conditions of §1 hold by
choosing in that quadrant. Thus forms 6 through 9 cover all
four quadrants individually, forms 4,5 cover opposite pairs,
and a form 0 through 3 covers three quadrants.

The [checker](right_stars.cpp) tries every nondecreasing list
of four forms with no common quadrant. Use the eight symmetries
of negating and permuting the two horizontal coordinates to
keep only the least list in each orbit. Within this list assign
the interior occurrences in order, either to a new ray or to
any previous ray in the same quadrant. This includes all
coincidences among interiors. Leaves need no separate identity
check, since their coordinates are supplied by the interiors.

## 3. Necessary conflicts

Follow [047 §2](../interior/047-twelve-interior-rays.md).
For a representative r = (x,y,1), and i,j,k cyclic, put

    σᵢ(r) = sign(rⱼ rₖ),
    Lᵢ(r) = log₂ |rⱼ/rₖ|,
    vᵢ(r) = σᵢ(r) Lᵢ(r).

Use these only on interiors. A relation in plane i means
equality of vᵢ at two rays. For the signed ratio rⱼ/rₖ,
this means equality if the signs agree, negative reciprocals
otherwise. The signs differ precisely when the bitwise XOR d
of the quadrants belongs to neither 0 nor i.

Impose perpendicularity of the interiors in each given basis.
With a horizontal slot impose also the relation in plane 3.
With a leaf (t,0,1) use plane 2, and with (0,t,1) plane 1.
In these last two cases represent the leaf by the first
interior of its basis, using that plane's relation and
**reversing** the sign. Indeed replacing a coordinate by
its negative reciprocal preserves the corresponding v.

Enumerate every choice of one nonhorizontal slot in each
of the four bases. In an obstruction this choice must exhibit
at least one of the following conflicts across two bases.

* Two interiors are perpendicular. Use this alternative only
  in different quadrants.
* In plane 1 or 2 the relevant signs, with the reversals
  above, are opposite and the two v values agree. A leaf
  participates only for its own plane.

This covers every failure of §1. In particular perpendicularity
to a leaf is exactly the product test in its one nonzero
horizontal coordinate.

### Search

For each choice form a row of these possible relations. Branch
on an unsatisfied row with few remaining alternatives, trying
one and excluding it in subsequent branches at the same node.
A forced equality of v in a forbidden pair is a contradiction.

Apply the signed orders of
[047d](../interior/047d-orders-of-signed-log-ratios.md)
throughout. Drop alternatives contradicting those orders.
Also a new perpendicularity cannot create a square among the
distinct interiors. Two interiors with the same signed ratio
in one plane have a common perpendicular on that plane, so
cannot have a common interior neighbour. Equality of signed
ratios in two planes would identify the two interiors.

When every row has a conflict, keep the recorded perpendicularities
and the derived equalities of v for §4. Omitting other constraints
at this stage is safe. Every genuine counterexample follows at
least one branch to such a terminal record.

## 4. A quantitative form of the three orders

Use Q = 32 units per binary logarithm, so that one unit
corresponds to a multiplicative factor of 2^(1/32). For
a perpendicular pair r,s put i = d, the exceptional
coordinate in §3, and i,j,k cyclic. Write

    u =  Q (Lⱼ(r)+Lⱼ(s)),
    v = −Q (Lₖ(r)+Lₖ(s)),
    w =  Q (Lᵢ(r)+Lᵢ(s)).

Dividing the perpendicularity equation by |rᵢ sᵢ| gives

    2^(u/Q) + 2^(v/Q) = 1,           w = v − u.

Equivalently

    u = F(w),     v = F(−w),     F(t) = −Q log₂(1+2^(t/Q)),
    w = G(u),    −w = G(v),      G(t) = Q log₂(2^(−t/Q)−1).

Both functions are strictly decreasing on their domains,
and u,v must both be negative. These identities permit a
numerical contradiction even when the signs and comparative
orders alone do not rule out a record.

### Difference bounds

[log_bounds.hpp](log_bounds.hpp) maintains an upper bound on
each difference of two of the signed variables ±Q Lᵢ(r) in
each plane i. This allows sums too, by reversing a sign.
Start with just the diagonal and the equalities from §3
transcribed using their signs.

* Add difference bounds along paths. Bound a−b by half
  the sum of bounds on 2a and −2b, rounding upwards.
* The three cyclic coordinates sum to zero. A difference
  is the sum of the two opposite differences in the other
  two planes.
* For every perpendicularity, use the monotone identities
  above on the bounds obtained. For instance a lower bound
  on w gives an upper bound on u. An upper bound on u
  strictly below zero gives a lower bound on w.

Negative diagonal bounds and violations of the strict
negativity of u or v are impossible. Iterate at most forty
passes per box. If undecided, among the w intervals choose
one whose intersection with [−5Q,5Q] is widest. Bisect at
an integer near the centre of that intersection, including
the cut in both subproblems and **retaining the parts outside
the window**. A box still unresolved at depth 24 or without
a sufficiently wide intersection stops the checker.

### Exact rounding

The [driver](right_stars.py) supplies integer upper bounds
on F(−i) for 0 ≤ i ≤ 10Q and G(−i) for 1 ≤ i ≤ 10Q.
Their overestimates are at most one unit. Indeed bracket
2^(±i/Q) on the grid of step 2^(−64) by five integer
square roots, checking the result by raising back to Q.
The floor of Q log₂ on a positive grid point follows by
bit length after taking its Q-th power. For the inputs
1+2^(−i/Q) and 2^(i/Q)−1, verify equal floors at the two
enclosing points. This suffices for the negated log. For
the other log use that floor plus one, or the floor itself
if the upper endpoint gives an exact integral scaled log.

For larger i use upper bounds 0 and i, respectively, still
within one unit by monotonicity of F(−i) and G(−i)−i
towards zero and the checks at i = 10Q. Use F(i) = F(−i)−i
for the remaining arguments. To pass from an upper to a
lower enclosure of either function subtract one unit.

Use 2²⁰ as an infinite upper bound, skipping additions with
such a term. Its negative as a stored upper bound is finite.
Clamp more negative bounds upwards to that value. A missing
lower bound on w permits the upper bound zero on F(w).
An infinite upper bound on w gives no lower bound on F(w).
Likewise a missing lower bound on u gives no upper bound
on G(u). Thus the sentinel operations weaken bounds safely.
All finite arithmetic in this part uses at most a few
multiples of 2²⁰.

## 5. Reproduction

Run in this directory with standard Python and a C++20
compiler, keeping assertions enabled. The only other local
source is [log_order.hpp](../interior/log_order.hpp) from 047d.

    python3 -B right_stars.py

The successive counts are

| Stage | Count |
|:---|---:|
| Lists of forms up to symmetry | 18 |
| Identifications tried on the interiors | 1,952 |
| Conflict search nodes | 348,507 |
| Terminal records | 90,436 |
| Difference-bound boxes | 618,860 |
| Unresolved | 0 |

## 6. A neighbourhood of the right angle

There are absolute constants δ,η > 0 with this property.
Take two distinct unit centres A,B in X⊥ with |A·B| < δ,
and at most four further bases. The stars and those bases
can be met with X selected and every selected ray of height
at least η, where height uses squared inner product with X.
Thus a **uniform positive** margin persists even though
091n bounds it above by 1/9. This argument gives no useful
numerical values for δ,η.

Suppose otherwise. Take a sequence of counterexamples for
δ = η = 1/m as m tends to infinity, fixing X and padding
to four further bases by repetitions or copies through X.
Pass to a subsequence so that the centres and those four
frames converge. The limiting centres are perpendicular.
No limit of the stars themselves is needed.

At the limit choose a slot of positive height from each
of the four frames satisfying both tests of §1. If a
limiting frame now contains X choose X there. If it has
become a star pair, add its leaf choice by the extension
in §1. Either test involving such a leaf follows from
independence, since it has only one nonzero horizontal
coordinate.

In the sequence take the corresponding four slots, writing
each as X+z with z horizontal. These z remain bounded. Let
U,V be the two horizontal unit directions along the leaf
planes with p = U·V ≥ 0, so p tends to zero. A conflict
between prescriptions preventing extension on the stars
would require either a direct perpendicularity or

    1 + pʲ (z·W)(z′·W′) = 0

for two prescriptions, possibly equal, by the projection
paths of [091l §2](091l-two-stars-and-three-bases.md).
Here W,W′ are U or V and j ≥ 0, with W = W′ for j = 0.
Direct perpendicularity and the case j = 0 are excluded
by continuity and §1. Every j ≥ 1 is excluded uniformly
by boundedness and p tending to zero. Thus the stars extend.
By the cut choice of 091l §2 all selected leaves preserve
any common strict height margin below 1/2 for the prescribed
slots. A fixed positive margin therefore works for large m,
contradicting the sequence.
