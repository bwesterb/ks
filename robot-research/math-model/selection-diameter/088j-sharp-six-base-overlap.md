# The sharp angle for two prescribed rays and six bases

**Theorem, computer-assisted.** Work in real dimension three. Fix
two rays A,B with absolute overlap p, using unit representatives.
There exist at most six orthogonal triples which no independent
selection containing A,B can meet if and only if

    p ≤ p₆ = 0.73804128314378141498359648077650859… .

Thus the minimum angle for such an obstruction is
**42.43517083238…°**. Section 4 defines the number exactly.
At equality the six triples and two rays are unique up to relabelling
and orthogonal maps. They use **20 distinct rays**, six disjoint
geometric bases and fourteen further perpendicular pairs.

A selection is independent when it contains no perpendicular pair.
The triples are required bases. Impose all perpendicularities,
including across triples. Neither prescribed ray has to occur
in a triple.

In an uncolourable family where at most six required bases miss
both A,B, the angle between them is **strictly larger**. In fact
there is a uniform gap, by §6. The distinction matters. Up to
order thirty, [057zk](../large-stars/057zk-two-large-stars.md)
already requires at least seven geometric bases missing both.
The sharp local bound is for extension with two given ones. It
does not by itself prune that whole-system case through thirty.

This continues [027f](../zero-arcs/027f-two-terminals.md)
and [101w](../frame-quartics/101w-sharp-five-base-overlap.md).
At five the extremal example forces every move. At six it
leaves two choices per triple and fails on their cross contacts.

## 1. The exceptional arrangement

Number the pairs of available slots

    01, 23, 45, 67, 89, ab       (a = 10, b = 11).

Complete each pair by its normal. A lies in the span of each
of the first three pairs, B in each of the last three. So one
normal per triple is excluded. Require the further contacts

    02, 06, 14, 18, 25, 39, 3a, 7b.                         (1)

These prevent any independent choice, as can be checked in 64
cases. For instance, choosing 0 forces 3 and 7, so both a,b
are excluded. Choosing 1 forces 5 and 9, then 3 by 25, in
conflict with 9.

We prove three assertions.

* Every obstruction at p ≥ 369/500 contains exactly this pattern
  as a necessary set of incidences on six triples, allowing
  additional constraints.
* Pattern (1) has a real placement and a matching upper bound
  at p₆.
* Deforming that placement covers the gap down to the
  [composition bound](../zero-arcs/027i-composing-pair-obstructions.md).

## 2. Exhausting the other cases

Suppose p ≥ 369/500. By [027g](../zero-arcs/027g-five-contexts.md)
any five triples admit a solution. In particular all six must
be different and none can be met by A,B. Start by selecting A,B.
Delete perpendicular slots. While an unmet triple has just one
available slot, select it. Remove every triple met and delete
all slots perpendicular to the new selection.

**A blockage.** If a triple loses all three slots, keep one
cause for each lost slot in it and in the preceding forcing
steps. A cause is an earlier selection perpendicular to the
slot. Causes in each row are distinct, since a ray ruling out
two slots would already meet the triple. Tracing causes back
must use all six triples by 027g, hence five forces. As in 027f
use [the cause lists](../zero-arcs/terminals.py) at depth five.
Each slot records all triples whose forced output it touches,
or the later triples containing slots which it eliminates, or
one of the two poles. There is at most one contact between a
given pair of triples in this record. Thus unordered lists of
neighbour labels per slot, modulo reordering the triples and
exchanging the poles, retain all the needed incidences.
Sorting first by slot sizes and numbers of pole labels saves
permutations. This leaves 817 cases.

**One force.** If there is no blockage, at least five triples
remain by the four-context lemma of
[027e](../zero-arcs/027e-propagating-margins.md). With one
force C, use the 24 patterns of 027g on the remaining triples.
For every pair of available slots choose A,B or C perpendicular
to the missing normal. Some pair needs C since 027g solves the
five with A,B alone. Two pairs sharing a slot cannot have the
same source. Indeed their respective other slots would both be
the direction of the projection of the source perpendicular
to the shared slot. This projection is nonzero, since the source
has not met either triple. Include a forcing triple for C with
its other two slots perpendicular to A,B respectively. Restore
each normal excluded by C and join it to C. Treat occurrences
as separate variables whenever no identification is required.
This gives 1,447 cases up to exchanging A,B.

**No forces.** Record the six contexts of available slots,
retaining all identifications. There are b pairs and 6−b triples.
If every pair spans the same source then every context spans it
and [027c](../zero-arcs/027c-nine-required.md) gives an independent
transversal. This also handles b ≤ 1.

Use the incidence and minimal-contact enumeration of
[088i §2](088i-six-bases-above-thirty-one-degrees.md), now
including b = 2,3. Every subfamily of five contexts has an
independent transversal by 027g. The unavailable third ray of
a pair cannot be an available slot anywhere, so the same triangle
and four-cycle exclusions apply. Assign A,B to the pairs as
above, requiring both to occur and allowing an exchange of poles.

| b | incidences | minimal patterns | assignments retained |
|---:|---:|---:|---:|
| 6 | 37 | 68 | 1,308 |
| 5 | 120 | 338 | 3,814 |
| 4 | 253 | 463 | 2,967 |
| 3 | 323 | 109 | 326 |
| 2 | 280 | 0 | 0 |

## 3. Projections onto one line

Use two poles X₀ = A, X₁ = B of equal norm with nonnegative
product. For each slot j let Yᵢⱼ be the orthogonal projection
of Xᵢ onto the slot. Occasionally add a third test vector
X₂ = Y₀ᵥ at a specified slot v. As in 027g eliminate the linear
relations first.

* On a full triple, the projections sum to the pole. On a
  pair they sum to its assigned source for that source only.
* A prescribed perpendicularity gives a zero projection.
  The third pole projects to itself on v and to zero on
  neighbours of v.

In the remaining vector variables impose the scalar zeros

    (Yᵢⱼ − Xᵢ)·Yₖⱼ,      Yᵢⱼ·Yₖₗ  on edges jl,       |X₀|²−|X₁|²,

for every ordered choice of test vectors i,k.

Here is a way to retain some of the rank-one condition lost in
using these zeros. Take a slot or the common normal of any edge.
Project two test vectors onto that line, obtaining U,V. On an
edge jl use Xᵢ−Yᵢⱼ−Yᵢₗ. For integers a,b,c put R = aU,
S = bV+cU. Since **R,S are collinear**, one of

    R·S−|R|²,   R·S−|S|²,   −R·S−|R|²,   −R·S−|S|²

is nonnegative. This includes zero projections. Branch into
these four cases. Changing a,b,c allows a split near any
chosen ratio of projections.

At each leaf take a positive multiple of

    (369/500)(|X₀|²+|X₁|²) − 2X₀·X₁,                        (2)

add signed multiples of the scalar zeros and subtract
nonnegative multiples of all the nonnegative forms on the path.
A positive definite matrix then proves p < 369/500. Linear
elimination and the positive pivots are checked over integers.

Of **10,679** cases, exactly one is set aside for §4.
The other 10,678 use 505 splits and 12,193 positive definite
matrices. In the [compressed certificate](six_overlap.txt.xz),
P starts a case and gives v or −1. W gives i,j,a,b,c followed by
one slot or an edge. Divide its four forms by max(|a|,|b|,|c|)².
L gives the scale of (2) and the weights for the zero and branch
forms in order. X indicates (1), checked against the generated
data. The numerical search for weights used a log determinant
barrier. Replaying a certificate needs no numerical solver.


## 4. A matching placement and upper bound

We give a small system defining p₆. It simultaneously constructs
a placement and proves its global optimality. No smoothness
assumption about the space of optimal placements is needed.

### The placement

Use arbitrary nonzero representatives. Write Pᵥ for projection
onto v. With nine unknowns x,y,u,v,t,h,k,d,r put

    A = (x,y,1),                 B = r(u,v,1),
    z₀ = (1,0,0),                z₁ = (0,y,1),
    z₂ = (0,1,0),                z₃ = (x,0,1),
    z₄ = (1,h,−hy),              z₅ = z₂ × z₄,
    z₆ = (0,1,t),                z₇ = B − P_{z₆} B,
    z₈ = (1,k,−ky),              z₉ = z₃ × z₈,
    zₐ = (d,1,−dx),              z_b = z₇ × zₐ.

The pair edges and (1) hold identically. So do the first two
span conditions for A and the first for B. Require

    A·(z₄ × z₅) = B·(z₈ × z₉) = B·(zₐ × z_b) = 0,
    |A|² − |B|² = 0.                                          (3)

The approximate parameters, in order, are

    1.686206, 0.692976, 3.769994, 6.861138, 0.740337,
    0.821935, 0.256796, 0.383244, 0.263461.

### A matrix with a prescribed kernel

Take the two-pole equations of §3 without branching. On the six
assigned pairs eliminate the first slot's projection of its source.
There are 20 remaining vector variables. Their values at the
proposed placement are the rows of a 20 by 3 matrix C in this
order, up to simultaneous negation by the elimination convention.

    projections of A onto 1,3,5,6,7,8,9,a,b, then A,
    projections of B onto 0,1,2,3,4,5,7,9,b, then B.

Use (2) with unknown p₆ in place of 369/500. Add signed multiples
of the 105 scalar zeros. Let M be the symmetric matrix of twice
this quadratic form. Fix 54 weights to rationals and allow 51
more to vary. We want

    MC = 0.                                                   (4)

Number rows and columns from zero. Rows 10,12,19 of C are
P_{z₀} B, P_{z₂} B, B, forming an invertible lower triangular
matrix in the box below. Drop entries (10,1), (10,2), (12,2)
from (4). The remaining equations imply all of (4), because
CᵀMC would be strictly upper triangular and symmetric. This
leaves 57 equations from (4) and four from (3), in 9+1+51
unknowns.

The [data](six_extreme.txt) give the 51 free indices, then the
fixed weights in millionths with placeholders at free indices.
The final 61 entries are a centre in units of 10⁻⁴⁵ for the nine
placement parameters, p₆ and the free weights. Take radius 10⁻³⁵
in every coordinate. Define p₆ as coordinate ten, counting from
one, of the unique solution in this box. In particular

    0.73804128314378141498359648077650858 < p₆
                                       < 0.73804128314378141498359648077650861.

### Exactly what the interval test proves

Write F for these 61 left sides and c for the box centre. The
[checker](six_extreme.py) encloses F(c) and the Jacobian on the
box by integer interval arithmetic with outward rounding. Each
derivative column is evaluated by the product and quotient rules.
For **every** J in the interval Jacobian, elimination has nonzero
pivots and gives

    ‖J⁻¹ F(c)‖∞ < 10⁻³⁵.

In particular this holds for the Jacobian averaged on the segment
from c to any box point w. Denote the average by J(w). The
continuous map w ↦ c − J(w)⁻¹ F(c) sends the box into itself.
A fixed point exists by Brouwer and is a root, since
F(w)−F(c) = J(w)(w−c). Averaging on the segment between any two
roots proves uniqueness. All projection denominators stay nonzero.

Delete rows and columns 10,12,19 of M. The remaining matrix is
positive definite throughout the box. To check this, start with
its entrywise lower endpoints and subtract each row's sum of
interval widths from its diagonal. The difference between the
actual matrix and this test matrix is positive semidefinite by
symmetric diagonal dominance. The test matrix passes positive
integer pivots after scaling.

At the root, (4) and the triangular minor therefore give M ≥ 0
with kernel exactly the column space of C. Indeed subtracting
a suitable column combination makes any vector zero on the
three deleted coordinates without changing its quadratic value.
Evaluating M on any placement, coordinate by coordinate, now
bounds its overlap by p₆. For the constructed placement the
value is zero. All added forms vanish, so A·B = p₆ |A|² and
equality holds.

The checker verifies distinctness and excludes all further
perpendicularities on the twenty rays, including the normals.
The required perpendicularities follow from the parametrisation
and (3). In particular there are exactly six geometric triples.

## 5. Equality and the rest of the interval

For another equality placement the projection variables must
belong to the same kernel in each coordinate. Thus a single
linear map L takes all vectors of C to the new ones. The
eliminated projections follow by subtraction. Each zᵢ has a
nonzero projection of A onto it, both here and in the new
placement, since these are the available slots. Consequently
L takes the twelve rays to the twelve corresponding rays.

Write G = LᵀL. Contacts 02, 01 and 23 successively force the
off-diagonal entries of G to vanish. Then 14 forces the second
and third diagonal entries equal, and 39 forces the first and
third equal, using z₉ = (−k,1+xky,xk). Thus L is a similarity.
All normals are determined. This proves the claimed uniqueness.

For the converse at smaller p, three nonzero vectors f,g,h
can exclude separate slots of a triple exactly when

    Δ(f,g,h) = det(f,g,h)² − 4(f·g)(g·h)(h·f) ≥ 0.            (5)

Indeed take unit vectors. For a unit first slot w perpendicular
to f, the projections of g,h onto w⊥ must be orthogonal, so
(g·w)(h·w) = g·h. The range of the left side has midpoint
(g·h−(f·g)(f·h))/2 and half-length
√((1−(f·g)²)(1−(f·h)²))/2. The criterion is (5) after squaring.
The projections also give the other slots, completing arbitrarily
when a projection vanishes. Scaling preserves the sign.

Replace u by u−s for 0 ≤ s ≤ 2/5, keeping all other parameters
fixed. Recompute z₇. The first four pairs still work. At s = 0
both Δ(z₁,z₃,B) and Δ(z₃,z₇,B) are nonnegative by the two last
triples. The checker verifies that their derivatives are positive
on this segment, splitting it into 40 equal pieces. For each s
use (5) to choose **new** last triples with slots excluded by
the indicated three rays. This retains (1) and the exclusions
by A,B. Coincidences across triples are harmless. At the far
endpoint the absolute overlap is below 0.719. Continuity and
[027i](../zero-arcs/027i-composing-pair-obstructions.md) cover
the entire interval down to zero.

## 6. Why the endpoint cannot occur in a KS family

Suppose all remaining required bases contain A or B. At equality
solve the six bases with **A alone** prescribed, possible by
027c. Keep just A and the selected slots of the six. For each
compatible pair of distinct kept rays f,g the checker verifies

    (f·g)|B|² ≠ (f·B)(g·B).                                   (6)

It does this for every compatible pair of the twenty except those
using B. If the two other members of a basis through B were both
blocked by the kept rays, the two blockers would have to be
different, since neither is B. Expanding in that basis contradicts
(6). So we can choose a compatible leaf in each basis through B
with B set to zero. Leaves from different bases through B cannot
be perpendicular, by uniqueness of the other line in B⊥. This
extends the selection to the whole family.

Even an arbitrarily close approach to p₆ in such families is
impossible. Otherwise extract a convergent subsequence of the
twenty labelled rays of (1). Its limit solves the span and
perpendicularity requirements. The proof of equality still
applies since the kernel identifies all projection vectors and
forces a similarity. In detail the equations on G can be taken
from perpendicularities of projected vectors even if a limit
projection vanishes. A nonzero pole rules out the zero similarity.
The same choice of six slots works with A for all sufficiently
late terms, and the finitely many inequalities (6) persist.
This contradicts uncolourability. This argument gives no explicit
size for the extra gap.

## Replay

From this directory use Python 3.10+ with assertions enabled
and a C++20 compiler supporting unsigned 128-bit integers.
The first command rebuilds the list of cases using
[six_patterns.cpp](six_patterns.cpp) and verifies all integer
forms. The second isolates the root, verifies the matching upper
bound and checks the additional assertions.

    python3 -B six_overlap.py
    python3 -B six_extreme.py
