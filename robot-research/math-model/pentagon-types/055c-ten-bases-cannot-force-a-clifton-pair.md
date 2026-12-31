# At twelve bases through thirty rays every pentagon has connected complement

**Theorem, computer-assisted.** Let G be the full perpendicularity
graph of at most thirty distinct real rays in dimension three.
Impose every perpendicular pair and every orthogonal triple. Suppose
there are exactly **twelve bases**, the system is uncolourable and
deleting any ray makes it colourable. Then deleting the vertices of
**any pentagon** leaves a connected graph.

**Forced-pair theorem.** In any colourable graph of at most
26 real rays in dimension three with exactly ten geometric bases,
two distinct rays forced to one must have absolute inner product
**greater than 1/3**. Here too impose every perpendicular pair
and every base. No criticality assumption is needed.

This closes the remaining case of
[055b](055b-twelve-bases-and-a-clifton-gadget.md) through thirty
rays. At eleven bases [055](055-pentagon-deletions-at-eleven-bases.md)
already gives the conclusion at all orders.

The new angular estimate concerns a pair of prescribed winners,
whether or not there is a pentagon. For two terminal rays with
absolute inner product at most 1/3, both private, the probability
that **both win their bases** in a random direction is less than
0.067. The estimate extends to repeated occurrences and is proved
in §2. We use this to bound the sum of winner conflicts necessary
to force both terminals to one.

## 1. Reduction to ten bases with two forced ones

By 055b a separating pentagon has a small component on four or six
vertices, and its other side with the pentagon restored has ten
bases and forces two vertices x,y of the pentagon to one, with

    |x·y| ≤ 1/3.

Discard rays in no base of the ten-base side, which could always
be restored at zero. Neither x nor y is discarded since each must
occur in a base. The resulting system B has n ≤ 26 rays and is
colourable by criticality. Thus the forced-pair theorem suffices.

From now on take any purported counterexample B to the forced-pair
theorem, discarding rays in no base as above. Write n for the
remaining order. By [037b](../prescribed/037b-forced-one.md)
we have n ≥ 23. In B write rᵥ for the
multiplicity of v. Say v is private at rᵥ = 1 and shared otherwise.
**Every neighbour of x or y in B is private.** Indeed it is forced
zero and nine bases must miss it by
[027c](../zero-arcs/027c-nine-required.md).

A mate of v lies with it in a base. An extra neighbour is a
perpendicular ray sharing no base with it. Define

    kᵥ = Σ_{u mate of v} (rᵤ−1) + Σ_{u extra neighbour of v} rᵤ.       (1)

This counts bases of B missing v and containing a neighbour of v,
since such a base can contain only one. We claim

    kᵥ ≤ 7−rᵥ−[v in {x,y}].                                 (2)

Use the [octant argument](../../notebook/22-colouring-rules.md)
with v as one axis and the other axes generic in its perpendicular
plane. For each of the four pairs of opposite closed octants select
the rays in it, excluding the axes themselves. This selects an
independent set since two vectors with at least two nonzero
coordinates in the same closed octant have positive inner product.
Every base through v is hit, since the two other members occupy
the two possible pairs of opposite quadrants in their plane.
Every base avoiding v with a member perpendicular to v is also
hit. For this, choose a representative of that member in the
horizontal plane. Both other members have horizontal projections
along the perpendicular horizontal line, with opposite signs
when oriented to positive height. These give the two remaining
horizontal quadrants. Every other base occupies three distinct
octant pairs so misses only one.

If v is a terminal none of the four selections can work since v
was omitted. Otherwise at most one works. Indeed if a terminal
is off the horizontal plane it occupies only one octant pair.
If both are horizontal choose the axes to place them in different
pairs of opposite quadrants, which is possible for distinct
rays. Thus at least three, or at a terminal four, of the bases
must avoid v and all its neighbours. This proves (2).

## 2. Two winners at low overlap

Take a uniform direction p. A winner is the member of a base of
greatest strength |p·v|, with all representatives unit and ties
ignored. For x and y as above let J denote the probability that
each wins at least one of its bases. In units of 10⁻⁷ we claim

    10⁷ J ≤ A(rₓ)+A(rᵧ),
    A(1) = 335000,    A(2) = 420000,
    A(3) = 560000,    A(r) = 580000 for r ≥ 4.               (3)

### Azimuth sectors

Take the plane of x and y as the equatorial plane. The projective
azimuth of p is uniform on a circle of length π. For a chosen
azimuth representative the signed height of p above the plane
is uniform on [−1,1], independently of azimuth. The terminal
directions have separation

    2δ ≤ d ≤ π/2,       δ = arctan(1/√2),

since cos(2δ) = 1/3. Split the azimuths according to which terminal
is farther away, assigning ties arbitrarily. On the part farther
from x we need only upper-bound the probability of x winning.

Measure azimuth λ from x towards y, in [−π/2,π/2]. The assigned
part consists of λ ≥ d/2 and λ ≤ −(π−d)/2. Winning requires
|p·x| ≥ 1/√3, so |λ| ≤ R = π/2−δ = arctan(√2). Write h(λ)
for the length in signed height of the set where x wins at least
one base. It is even by reflection of both coordinates transverse
to x. Take any nonincreasing upper bound g on [δ,R]. Then the
contribution to J from this part is at most

    (∫_{d/2}^R g + ∫_{(π−d)/2}^R g)/(2π) ≤ ∫_δ^R g/(2π).      (4)

The two intervals on the left have total length R−δ. Their
integrals are maximised by taking one as long as possible since
g is nonincreasing. Do the same at y.

### Computing the length

For λ in [δ,R] use coordinates proportional to (1,t,u) where
t = tan λ. The height is u/√(1+t²+u²). Any winning condition
implies t²+u² ≤ 2. The two mates at x are obtained by rotating
the last two coordinate axes by an angle α chosen in [−π/4,π/4].
For q = tan α ≥ 0, with c(q) = √(1+q²), the winning condition is

    |t+qu| ≤ c(q),          |u−qt| ≤ c(q).

For negative α reflect u. The inequalities in particular give

    qt−c(q) ≤ u ≤ min(qt+c(q), (c(q)−t)/q),                    (5)

dropping the quotient at q = 0. Over intervals of t,q use the
lower t endpoint in the lower bound and in the quotient. For the
lower bound take the minimum over the two q endpoints by concavity.
For the quotient take the maximum at the endpoints since its
derivative has the sign of t−1/c(q), increasing in q. If the q
interval includes zero and the lower t endpoint is at most one,
omit the quotient. If the lower t endpoint exceeds one, q = 0 is
impossible and the limit of the quotient is negative infinity.
The other upper bound uses both upper endpoints.

[The checker](joint.py) partitions q in [0,1] into 96 equal
intervals and t in [1/√2,√2] into 192 equal intervals, all
rounded out. Intersect (5) with the disk bound on u, transform
the interval into a height interval by monotonicity and round
out again. For each fixed q interval this bounds the length at
every t. At multiplicity two, use the union of both height
intervals. Up to reflections and exchange try both signs of the
second angle and all interval pairs in decreasing order of
absolute tangent. At multiplicity three simply use the smaller
of the full disk length and three times the largest single
interval length in each t interval. Use the disk length alone
at any greater multiplicity.

To obtain g replace each length by the maximum over its interval
and all later intervals. Bound dλ = dt/(1+t²) using the lower t
endpoint and use π > 3.14159. These are integer calculations with
outward rounding at scale 960000000. The resulting bounds on
10⁷ ∫_δ^R g/π are 667093, 823401, 1111628 and 1156436, proving (3).

## 3. Necessary conflict mass

Select every shared ray winning any of its bases, then the private
winners in the remaining unhit bases. Every base is hit. A conflict
between selected rays can only be an extra pair, or two shared
mates. If there is no conflict the selection is a colouring, so
both x and y win some base. This last assertion is where forcing
both ones enters.

Call a possible conflicting neighbour a blocker. At each blocker
pair compare strengths, possibly with fixed positive multipliers
specific to that pair. Let Pᵥ be 10⁷ times the probability that
v wins some base but loses at least one blocker comparison.
The winners themselves always use unweighted strengths. By (3)
and the union bound,

    10⁷ ≤ A(rₓ)+A(rᵧ)+Σᵥ Pᵥ.                                (6)

First use ordinary comparisons. Write m for extra degree at a ray,
z for its number of shared mates and j for the largest number of
shared mates in one of its bases. Use the raw winner bounds of
[046f §2](../winner-backup/046f-both-mates-and-high-rays.md)
in (6), without any backup savings. This gives V(m) at private
rays and U(r,z,j,m) at shared rays. These local probability bounds
are independent of any colourability assumption. The cost at
r = 2, z = m = 0 is zero. This test will suffice in particular
whenever there is a ray in three bases.

## 4. A stronger test for multiplicity at most two

Now call shared rays centres, so each occurs twice. At any vertex
put q equal to its number of centre extra neighbours. Thus
k = m+q+z. Use the comparisons of
[040c](../turn-count/040c-tangent-turns.md), multiplying the
strength of a centre by 1.05 against a private extra neighbour
if k ≤ 3 at the centre, otherwise using ordinary comparisons.

Use the local cost C of 040c §2, including all centre mates at
a centre as in [040d §1](../turn-count/040d-multiple-centre-mates.md).
To specify the convention, for a blocker b at v write β for the
angle to the nearer mate of v in an incident base missing b.
Put X = cos²(2β) and define

    j₄(X) = (−77+210X+35X²)/64,
    D(v,b) = min over those bases of (1−√2 tan β)₊.

Let L(v) add j₄(X) for each contact of disjoint bases at that
end, counting both choices of an opposite base when an extra
neighbour is a centre. At each centre add (7+35 cos²(2α))/8
for its sharing pair, with α the angle of the two mate frames.
Let M(v) be the maximum weight of a matching on its blockers
with weights (1−2|b·b′|)₊, omitting pairs that share a base with v.
Use

    C(v) = Pᵥ + 18000 Σ_b D(v,b) + 3000 L(v) − 18000 M(v).

For U₀ pairs of disjoint bases with no contact we obtain

    10⁷ ≤ A(rₓ)+A(rᵧ)+78750+16000 U₀+Σᵥ C(v).                  (7)

This is the turn argument of 040c applied to (6). The diagonal
term now uses ten bases, giving 3000·10·21/8 = 78750. In brief,
a matched turn at v can use the two endpoint penalties at most
once. Supply bases at its ends attaining D. The turn is a nonzero
entry of their transition matrix since the two blockers are
nonorthogonal. Only matrices without contact can leave positive
turn weight after penalties. Each matrix entry pays for at most
one turn by uniqueness of the common perpendicular. By 040c (1)
the remaining weights together with 3000 times the fourth harmonic
cost at most 16000 per such pair of bases. At the other pairs
the harmonic is bounded above by the corresponding terms in L.
The harmonic sum on unordered pairs is at least −10·21/8.

### Private costs

Transfer 43400 from the private ray to the centre on each boosted
comparison. On each **unboosted** comparison between a centre
and a private ray, transfer 7875 from the private ray to the
centre. Indeed an unboosted centre blocker can be treated as an
ordinary private blocker after this transfer. Its extra contact
in L costs at most 3000 j₄(1) = 7875.

Use the following upper bounds at a private ray after transfers.

| m | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Bound | 0 | 152100 | 289300 | 342000 | 390100 | 436115 | 488230 |

By (2) at most min(m,6−m) blockers can be boosted. For m ≤ 4
use the individual task bounds of 040c §5 plus the following
three extra tasks. Each task gives the cost before transferring
43400 per boosted blocker, having already treated unboosted
blockers as private.

| m | Boosted blockers | Upper cost |
|---:|---:|---:|
| 3 | 3 | 472200 |
| 4 | 2 | 476800 |
| 5 | 1 | 463400 |

With ordinary comparisons at m = 5,6 the deletion argument of
[040b §4](../turn-count/040b-turns-and-the-fourth-harmonic.md)
adds at most 26240+18000+7875 = 52115 per blocker beyond the
four-blocker bound 384000. Indeed a quarter with at least three
blockers has two consecutive gaps summing to at most π/4.
Removing their common blocker changes P by at most 26240 and the
turn matching can ignore it.

[extra_turns.cpp](extra_turns.cpp) checks the three tasks by the
box test of 040c. Use N = 1024, sort within the two comparison
classes, and at box side wπ/N add

    ceil((25000000 w² + 3000000)/N²)

to the largest corner cost before subtracting the minimum turn
rewards. The same coefficient suffices for five blockers since
the winner correction uses only the maximising blocker at each
azimuth and we have at most five penalties and six harmonic
contact terms. Turn matchings on five vertices have at most two
edges, checked directly.

### Centre costs

Use [forced_pair.py](forced_pair.py), table CENTRE. An entry
records the bound after the transfers for boosted comparisons.
Add another 7875 per private extra neighbour at k ≥ 4, for the
unboosted transfer in the preceding paragraph. Index by the
numbers of centre mates in the two bases in decreasing order,
then by m and q. Here are all entries with q = 0, before the
unboosted transfer.

| Type | m = 0 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|
| 00 | 15750 | 233400 | 437800 | 543800 | 640000 | 708000 |
| 10 | 197149 | 374400 | 532000 | 614000 | 700125 | |
| 11 | 307000 | 518720 | 600300 | 692250 | | |
| 20 | 307000 | 469070 | 612000 | 692250 | | |
| 21 | 459000 | 605000 | 684375 | | | |
| 22 | 650000 | 676500 | | | | |

For k ≤ 4, types 00 and 10 use the C′ column of 040c §3 for
all q. For 11, 20 and 21 use the C* column of 040d §2, undoing
its corrections as follows.

* At k ≤ 3 add 43400+820 per private extra neighbour. The first
  term is our transfer and the second covers the variance
  correction with arguments in [0,1].
* At k = 4 add 2099 per private extra neighbour.
  For X,Y in [0,1] the correction
  820(X−Y)²+[1312(X+Y)−525]₊ is convex, hence bounded by its
  largest value 2099 at the four corners.
* Add 1640 per centre extra neighbour. These steps use no
  private marking rules from 040d.

The remaining q > 0 cases have k = 5. Use the row for q−1
and add 15750 for the two extra contact terms. The comparisons
remain ordinary at the centre for both values of q. The local
tests may ignore the identity of the opposite rays.

### Four or five blockers at a centre

It remains to justify the last entry of each q = 0 row above
and type 22 with m = 0. Put l = m+z, either four or five.
Use ordinary comparisons, discard the turn reward and treat all
l directions as variable blockers. A fixed centre mate has
D equal to the minimum used for a variable blocker since in its
own base the fee is maximal. The variable-blocker formula for
L includes one extra term j₄(1) from that base. Thus deduct
7875 z from any upper bound for the variable-blocker calculation.

The second check in [extra_turns.cpp](extra_turns.cpp) uses
the same H and mate tables as 040c, with azimuth step π/(2N),
N = 1024. Use a coarser angle grid of step π/M, M = 128, for
the mate frame separation α in [0,π/4] and for the l blocker
angles modulo π.

At fixed α let the single blocker at angle index i have a
prefix sum over azimuths of the positive part of its H value
minus the winning threshold. The threshold is the lower of
the two mate envelopes. Between consecutive blockers the larger
H comes from the nearer endpoint, so split the gap halfway.
This is a grid point in azimuth, including for a gap across
the end of the period. Two differences of prefix sums give
its cost, to which we add the left blocker's penalty and
harmonic terms. On a zero gap include only these latter terms.

Fix the first index. Extend a nondecreasing list of indices,
keeping the largest sum at each possible last index for each
length. Close the list by adding the gap to the first index.
If all coincide this gap takes a whole period. Finally add
the sharing harmonic. The sampled maxima rounded upward are
668330 and 694447 for four and five blockers.

The correction to the grid maximum is at most

    ceil(35000000/M²) + l ceil(150000/M).

Indeed, use the angular rounding and trapezoid bounds of 040c
and 040b. For every fee allow its Lipschitz correction even
without a branch switch. The total is at most 150000/M per
blocker by 040c §5. For the smooth terms count at most 16
independent angle contributions to the harmonics, three per
blocker for j₄ at β and β−α and one for the sharing pair.
Thus a sufficient numerator for the quadratic errors is

    π² (10⁷(5/32 + 1/15) + 3000·16·35/8) + 3000000 < 35000000.

The last term covers the azimuth quadrature since N ≥ M.
This gives 675155 and 702444, within 681500 and 708000 respectively.
Subtracting 7875 z proves the remaining table entries.

## 5. Counting the incidences

Use the generator [bases_thirteen.py](../odd-holes/bases_thirteen.py)
as proved in [052g §1](../odd-holes/052g-thirteen-bases-have-two-holes.md).
Only the incidence generator is needed. It takes the numbers of
rays and bases, maximum multiplicity and minimum number of bases
on an incidence cycle as parameters. Here use ten bases, at most
eight occurrences of each ray since Σ(rᵥ−1) = 30−n ≤ 7, and
at least five bases on each cycle.

Mark x and y. Since all their neighbours are private, each is
either a ray of an isolated base or the sole shared ray in its
whole connected component of bases. The two components differ.
Thus one marking per possible unordered multiplicity pair on a
given incidence structure suffices. Completing each base to three
slots with fresh private rays gives every case needed.

Let H be the number of pairs of bases sharing a ray, and W the
number of contacts of disjoint bases by mates in a third base.

    H = Σᵥ binom(rᵥ,2),      W = Σ_{mate pairs u,v} (rᵤ−1)(rᵥ−1).

Indeed disjoint bases have at most one perpendicular pair by
uniqueness of the common perpendicular and exclusion of squares.
Bases giving the W products must be disjoint or the common
perpendicular to u,v in their common base would be repeated.
For the same reason every extra pair u,v supplies rᵤrᵥ distinct
contacts. Hence

    K = 2(45−H−W) = 2 U₀ + 2 Σ_{extra pairs u,v} rᵤ rᵥ.

For (6) use Σᵥ (2rᵥ−1)mᵥ ≤ K, since
rᵤ rᵥ ≥ rᵤ+rᵥ−1. For (7) the exact identity is

    Σ_private mᵥ + Σ_centres (3mᵥ + qᵥ) = K − 2 U₀.

[forced_pair.py](forced_pair.py) computes the largest upper
bound at each used budget between zero and K. Start with zero
cost at budget zero. Process one ray at a time. Try every
nonnegative m up to the bound from (1)–(2), using at least
unit multiplicity for each extra neighbour. In (7) also try
each q ≤ m, including the additional q units in k, and use
q = 0 at the terminals. Add the corresponding local price to
every previous feasible cost, retaining maxima at equal new
budgets. In (7) the unused budget supplies twice U₀. Add the
terminal charges in both tests and the constant 78750 in (7).
No geometric joint arrangement of all local choices is assumed.

Use (6) first. Every case still reaching 10⁷ has maximum
multiplicity two, checked explicitly. Apply (7) to these cases.

| Rays | Marked incidences | Needing (7) | Largest final bound |
|---:|---:|---:|---:|
| 23 | 279 | 0 | 9879728 |
| 24 | 191 | 0 | 9951569 |
| 25 | 86 | 5 | 9986288 |
| 26 | 36 | 6 | 9994776 |

Every bound is strictly below 10⁷. This proves the forced-pair
theorem and hence the pentagon result.

## 6. Reproduction

After checking the cited results, run from this directory with
Python 3.10 or later, a C++17 compiler and assertions enabled.

    set -o pipefail
    python3 -B joint.py
    g++ -O3 -std=c++17 -march=native extra_turns.cpp -o /tmp/pentagon-turns
    python3 -B ../turn-count/sample_tangent.py | /tmp/pentagon-turns
    python3 -B forced_pair.py

The extra private tasks use 9129, 230142 and 1443151 boxes.
The new checks take a few CPU seconds. The 27-ray ten-base case
is outside this bound, so the proof leaves the four-vertex
component of 055b open on 31 rays.
