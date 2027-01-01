# Exactly nineteen pairs and 49 rays at seven centres

Fix X in real dimension three, with the terminology of
[091r](091r-seven-horizontal-centres.md). Impose every
perpendicular pair. Among the required bases missing X,
let one be full, meaning nonorthogonal to X in all three
slots. Every other one is a pair context with one slot
in X⊥, its horizontal centre.

**Theorem, computer-assisted.** Suppose X is forced to zero
and at most seven distinct centres occur. Then there are

* exactly seven centres,
* at least **nineteen pair contexts**, and
* at least **49 rays** including X.

At nineteen contexts six centres belong to three contexts
each and one to just one. All 38 leaves are distinct from
each other and from the three full slots.

Both lower bounds are attained simultaneously, even imposing
every geometric basis. The new example has **20 geometric
bases and 91 perpendicular pairs**. Its order improves the
seven-centre construction of 091r. The count of centres
is essential for the pair bound, since [056aq](../base-types/056aq-seventeen-binary-pairs.md)
allows seventeen pairs with more centres.

The proof records visits to a given *line* of projection,
independently of how many leaf pairs the line supplies.
A shared pair requires two visits with carefully balanced
losses on both sides. A certificate of 45 rational inequalities
controls all the angular cases.

## 1. Three paths on a half-circle

Use slopes v with representatives (v,1) and X vertical. Put

    f(a) = −log cos a,                 0 ≤ a < π/2,

using natural logarithms. A projection through angle a
decreases the log length by f(a). The three slopes of the
full basis are the roots Rᵢ. Write

    hᵢ = 1/(1+|Rᵢ|²),     Lᵢ = log((1−hᵢ)/hᵢ).

By 091r there are exactly seven centre lines, the directions
within the horizontal plane perpendicular to the seven centres.
For every root a sequence of projections onto these lines leads
from Rᵢ to its partner Rᵢ* = −Rᵢ/|Rᵢ|², with intermediate
vertices actual leaves. This is the conflict chain of 091r §1.
Its total loss is Lᵢ.

Measure the projective angles of directions modulo π.
Starting at Rᵢ, lift the turns of its chain, each of absolute
value less than π/2, to real angles. We can make the final
angular displacement at least π **in the same positive sense
for every root**. Indeed the displacement is an odd multiple
of π, and reversing the sequence and taking partners reverses
all turns and still gives a chain of the required form.

Keep the intermediate vertices which set a new strict maximum
of displacement between 0 and π, excluding both endpoints.
Call these the records. For this root there is at most one
record per centre line. Cut [0,π] at the record displacements.
Each gap is crossed in full by one step, the step entering its
right-hand record, or the first to reach or pass π for the
last gap. Consequently

    sum of f on the gaps ≤ Lᵢ.                                   (1)

At a record let B,C be the sums of f on the gaps respectively
before and after it. The log length z of its leaf satisfies

    B ≤ Lᵢ/2−z,           C ≤ Lᵢ/2+z.                              (2)

The two right sides are the actual losses of the prefix
and suffix. Equations (1) and (2) remain necessary on
**inserting additional cuts** at any unused centre directions,
by f(a+b) ≥ f(a)+f(b). This lets us test one omission of a
record without knowing all the others.

### Heights and root angles

The seven-centre bound of 091r gives

    1/|Rᵢ|² ≤ cos(π/8)^8 = (17+12√2)/64,       hᵢ < .347.

Since Σhᵢ = 1, each hᵢ > .306. Define uᵢ = (.347−hᵢ)/.041,
so uᵢ ≥ 0 and Σuᵢ = 1. By convexity of log((1−h)/h) on
this interval and evaluation at the endpoints,

    .6322 < Lᵢ < .6323 + .1867 uᵢ.                               (3)

Order the three root lines on the projective circle at angles
d₀ = 0 < d₁ < d₂ < π. Let βᵢ be the forward gap from root i
to the next, with indices modulo three. The slopes of the
full basis have mutual dot product −1. Thus their directions
are distinct even modulo π. Indeed two collinear root slopes
would span a plane through X in space, making the last slot
horizontal. The product of the three cosines of their
oriented separations is −∏ cos βᵢ < 0. Since the gaps sum
to π, all three are acute. The physical signs of the roots
along d₀,d₁,d₂ are therefore +,−,+, up to simultaneous reversal.

In particular

    βᵢ = arccos(exp(−tᵢ)),          tᵢ = (Lᵢ+Lᵢ₊₁)/2,
    βᵢ ≥ .6381 + .589 tᵢ > 1.                                      (4)

Indeed the function is concave, and the line lies below it at
both endpoints of [.6322,.7256], which contains every tᵢ.
[seven_losses.py](seven_losses.py) checks (3),(4) at the
needed endpoints by Taylor sums.

Each open arc from a root line to the next has at least one
centre line. Otherwise in (1) the first gap a exceeds one.
Since f(x) ≥ x²/2 and at most seven other gaps occur, this
would give

    Lᵢ ≥ (a²+(π−a)²/7)/2 > (1+2.14²/7)/2 > .8189.

## 2. A test for a shared pair

Suppose two roots i,j record the **same pair** at a centre
line with angle w in [0,π). For root i the physical direction
of the recorded leaf has sign

    (−1)^(i + [w < dᵢ])

along w, using the signs above. If the two signs agree the
leaves are identical and their log lengths agree. If the
signs differ the leaves are partners and their log lengths
are negatives of each other.

By (2) the following two sums must each be at most (Lᵢ+Lⱼ)/2.

| Signs | First sum | Second sum |
|:---|:---|:---|
| Same | Bᵢ+Cⱼ | Cᵢ+Bⱼ |
| Opposite | Bᵢ+Bⱼ | Cᵢ+Cⱼ |

Every actual record is strictly inside its half-circle.
A centre coinciding with a root line gives no record for
that root.

## 3. Exclusions and counts

List the seven centre lines in circular order starting at
root 0, numbering them 0 through 6. Assign a line on a
boundary to either adjacent arc, using this order also
for the sign test of §2. At a tie with d₀ one can equally
use angle π at the end of the list, which reverses the unit
representative for all visits to that line and does not
affect the sign comparison. Order the three positive counts
of lines per arc nondecreasingly by rotation and reflection
before constructing the records.

The checks in §4 give the following conclusions. Denote an
omission on root i at line k by (i,k), and a pair shared
by roots i,j at line k by (i,j,k).

| Cases ruled out | Number |
|:---|---:|
| Arc counts (1,1,5), (1,2,4), (1,3,3) | 3 |
| At arc counts (2,2,3), any omission except (0,6) or (2,4) | 19 |
| Both of those omissions | 1 |
| Any sharing except (0,1,4) or (1,2,6) | 19 |
| Both of those sharings | 1 |
| Omission (0,6) with sharing (0,1,4), or (2,4) with (1,2,6) | 2 |

In each case use (1) for the three roots, inserting cuts at
every centre except the stated omissions. Add the two sums
of §2 per stated sharing. Hence no unstated failure to record
a line or unstated sharing invalidates an exclusion.

Of 21 potential records at least twenty occur, and at most
one pair is shared. Thus at least **nineteen distinct pairs**
are recorded. At equality for pair contexts one omission
and one sharing are both needed. They must concern the same
line by the final row, so this line supplies just one pair
and the other six supply three each.

Distinct pairs have disjoint leaf sets by uniqueness of the
partner. Neither leaf of any recorded pair can be a root.
For the recording root itself the directions differ.
If the recorded leaf equals another root Rⱼ, its prefix
covers angular separation greater than π/2. If its partner
is Rⱼ, the suffix has that property. Either way at most
seven gaps on that side sum to more than π/2. By (2) and
f(a) ≥ a²/2 this requires

    (Lᵢ−Lⱼ)/2 ≥ π²/56,

contrary to (3). Counting X, the seven centres, the three
roots and the leaves gives at least 1+7+3+38 = **49**.

## 4. How to check all the inequalities

Run in this directory with standard Python.

    python3 -B seven_losses.py

The [checker](seven_losses.py) and [rational data](seven_tangents.txt)
use the cases in the order of §3. Every line of data consists
of ten trial widths followed by one nonnegative multiplier per
inequality, all in units of 10⁻⁵. Trial widths need not be
geometrically possible. They merely specify tangent points.

Cut the projective circle at the three roots and the seven
centre lines, giving ten nonnegative widths x₀,…,x₉ in
order from root 0. Every gap in (1),(2) is a sum of
consecutive widths with wraparound allowed. For such a gap
use its sum of trial widths as a tangent point for the
following convex polynomial below f,

    P(x) = Σ_{j=0}^6 aⱼ x^(2j+2)/(2j+2),
    a₀ = 1,        (2j+1)aⱼ = Σ_{i=0}^{j−1} aᵢ a_{j−1−i}.

Indeed tan x starts at zero with derivative 1+tan² x.
Starting at tan x ≥ x and squaring and integrating successive
polynomial lower bounds gives tan x ≥ P′(x), since omitted
terms are nonnegative. Integrate once more.

After summing with the specified multipliers a necessary
inequality has the form

    C + Σ cⱼ xⱼ ≤ Σ bᵢ Lᵢ.

In each root arc take μᵢ equal to its smallest cⱼ. Then the
variable part on the left is at least Σ μᵢ βᵢ. Write
p = min μᵢ. Use pπ ≥ 3.1415 p and apply (4) with weights
μᵢ−p. This leaves a constant on the left and a linear
combination of Lᵢ on the right. Bound terms of negative
coefficient using .6322 and terms of positive coefficient
by the upper bound in (3). Maximise the resulting linear
form on the simplex Σuᵢ = 1 at a vertex. In each of the
45 cases the constant on the left still exceeds this upper
bound by more than 1/2000.

## 5. Geometry at equality

Use the seven centre lines in order

    (1,s), (1,t), (1,u), (1,−u), (1,−t), (1,−s), (1,0).

Let t = 10/9, u = 9/2, and take s in
[40913302,40913303]/10⁸, solving the last equation below.

    r = (1+st)(1+tu)√(u²−1) / ((1+s²)(1+t²)(1+u²)),
    d = √(1+1/r²),
    r⁴ (1+td)(1+ud) = 1+tu.

The last left side minus right side changes from negative
to positive across the interval, and t < d < u throughout.
As in 091r take the full basis of slopes

    R₀ = (1/r,0),       R₁ = (−r,−rd),       R₂ = (−r,rd).

Project each root successively onto the following lines
and insert, for each projection L, the pair L,M = L* with
that line's horizontal centre.

| Root | Lines in order |
|:---|:---|
| R₀ | 0,1,2,3,4,5 |
| R₁ | 2,3,4,5,6,0,1 |
| R₂ | 4,5,6,0,1,2,3 |

Complete each projection path by projecting again onto
the root line. The cosine product for R₀ is r², since
the central gap from line 2 to line 3 contributes
(u²−1)/(1+u²). For R₁ the gap from line 1 to line 2
is split at arctan d. Thus the product is

    r² (1+td)(1+ud) / ((1+tu)(1+d²)) = 1/(r²(1+d²)).

Reflection gives the same for R₂. In every case the last
projection returns the root's partner. Thus selecting the
root with X leads to a conflict.

The R₂ path is the reflection of the reversed R₁ path
with partners taken, since reflection interchanges the
two roots and the projected directions determine every
step. In particular at line 6 the two paths use the same
pair, with L and M interchanged. Hence nineteen pairs
suffice.

To verify the signs and counts run

    python3 -B nineteen_pairs.py

The [checker](nineteen_pairs.py) uses the rational intervals
of [seven_stars.py](seven_stars.py). Besides the bases,
the contacts are X with all centres, R₀ with the centre
of line 6, and on every path the root with the first M,
each L with the next M and the last L with the root.
Every nonedge has absolute inner product greater than
1/200 in these representatives throughout the parameter
interval. The checker verifies distinct neighbourhoods
and no additional triangles. Its output is

    rays 49 pairs 91 bases 20

The example is colourable by selecting the seven centres
and R₁. In fact deleting X again gives all nonzero assignments
on the seven centres. If the centre of line 6 is selected,
use R₁. Both long paths then have a break at line 6.
On the R₁ path take L before the break and M afterwards,
and take L throughout the other two paths. If that centre
is zero but another is selected, use R₀ with a break at
that other centre, choosing L before and M after it.
Take L throughout the R₁ path and M throughout the R₂
path, which agree on the shared pair. In both cases skip
leaf choices at all selected centres.
