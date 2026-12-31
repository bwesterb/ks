# Two short cycles require twenty-six extra pairs

**Theorem, computer-assisted.** Suppose twelve listed orthogonal
triples cover 29 distinct real rays. Require one selection per
listed triple and at most one per perpendicular pair. Assume
ray-critical uncolourability and that every ray occurs once or
twice. If the graph on triples meeting at a ray has one of the
following forms, there are **at least 26 perpendicular pairs
outside the listed triples**, hence at least 62 perpendicular
pairs in total.

* A five-cycle, a path on three vertices and four isolated
  vertices. This is [line 5](../flat-data/flat12.txt#L5).
* A six-cycle, a single edge and four isolated vertices.
  This is [line 8](../flat-data/flat12.txt#L8).

Additional geometric triples are allowed. The proofs use only degree
splits and angles. At the five-cycle the main improvement is to
change the comparison against a private blocker at three centres
while keeping a reflected replacement elsewhere.

## 1. A local comparison on a cycle

A centre belongs to two triples. A private ray belongs to one.
At a centre x suppose each of its triples contains one other
centre and one private ray. Suppose x has just one other
perpendicular neighbour y and that y is private.

For a uniform unit vector p use ordinary strengths |p·v| with
unit representatives. Orient each extra pair and each pair of
centres in a triple towards greater strength. On the extra pair xy
give x a multiplier of **219/200** for this comparison only. Keep
the original strengths for deciding winners within each triple.
Ignore ties of measure zero.

At v charge the event that v wins at least one triple and has
an outgoing arrow. Use units of 10⁻⁷. At x this charge is at most
**424500**. At y the contribution of the comparison with x is
at most **246242**, using the L single bound of
[043 §5](../winner-promotion/043-promoting-the-centres.md).
The latter uses only the ordinary mate comparisons at y, so it
also applies if y's two mates include a centre.

In particular, at y with two extra neighbours we may pay 155524
for each ordinary comparison and 246242 for each changed comparison,
by a union bound. Relative to the prices of
[046f §2](../winner-backup/046f-both-mates-and-high-rays.md)
this saves at least

    535000 − 424500 − (246242−155524) = 19782

per changed pair. This works simultaneously for different x,
even when some of their y coincide. With no replacement terms
using the affected charges, the savings are additive. Indeed
the raw winner argument uses just the existence of an outgoing
arrow at the winner of a triple with no sink. If every triple
contains a sink, select all centre sinks, then one private sink
in every remaining triple.

### Checking the new charge

Put H(d,t) = d |cos t| / √(1+d² cos² t). In the plane of x's
neighbours put the centre mates at angles 0 and a, taking
0 ≤ a ≤ π/2 by reflection. Put y at b modulo π. Define

    J(t) = max(H(1,t), H(1,t+π/2)).

With projective azimuth t uniform modulo π, the vertical strength
is uniform on [0,1] independently. Thus the probability charged
at x is the mean over t of

    [max(H(1,t), H(1,t−a), H(200/219,t−b))
       − min(J(t),J(t−a))]₊.

Use steps δ = π/N in a and b and δ/2 in t. The sampling error
is at most 10/(3N²) by the argument of 043 §5. In detail the
maximum blocker term costs at most δ²/6 under mean-preserving
rounding of its angles. Round a just once for both the blocker
and the mate term. The expected loss of a chosen branch of the
negative mate term contributes at most δ²/(4π) after integration
over t. Both estimates can use the branches selected at the
original point, so they require no independence between these
two uses of a. Finally trapezoidal sampling costs at most δ²/36
since every downward corner of a negative mate term is now on
the t grid. The sum is below 10/(3N²).

The [checker](ring_angle.py) uses N = 256 and the directed tables
of [enclosures.py](../enclosures.py). The plus shifts in the
checker give the same grid by reflecting all angles. In units
of 10⁻⁸ it gives a sampled upper bound of 4231135 and an error
of 5087, proving the claimed bound.

## 2. Degree rows

By [056t](../base-types/056t-twenty-five-extra-pairs.md) it
suffices to exclude E = 25 extra pairs. Use (1),(2) of
[056r](../base-types/056r-blocked-candidates.md). Let m count
incident extra pairs, M its sum over the seven centres and
H the sum of (m−2)₊ over private rays. The number of private
rays with m = 1 is D = M+H−6. Call these deficits. The
centre codes are 10,10 followed by five 11 on line 5 and 00
followed by six 11 on line 8.

The complete surviving rows are below. The residuals subtract
the left sides in 056r from the right sides **without dividing
the second by 25**. Use the smallest possible savings over D
deficits separately in each inequality.

| Line | m in code order, sorted within codes | H | D | First residual | Second residual |
|---:|:---|---:|---:|---:|---:|
| 5 | 1 1 1 1 1 1 1 | 0 | 1 | 56081 | 1641737 |
| 8 | 2 0 1 1 1 1 1 | 0 | 1 | 28814 | 158442 |
| 8 | 2 1 1 1 1 1 1 | 0 | 2 | 49401 | 2329889 |

Run `python3 -B ring_angle.py` here with assertions enabled.
Starting from the 056r degree totals, the enumeration splits M
in every way among the centres with m ≥ 1 for codes 00 and 10
and m ≥ 0 for code 11.

## 3. Five-cycle

On the three-vertex path call the middle triple B. Its private
ray must be the unique deficit. Indeed 046f §3 saves 71451 for
a deficit there and at least 132027 elsewhere. The difference
60576 already exceeds the first residual.

A centre on the five-cycle has no extra pair to another centre
on that cycle. Nonconsecutive centres at distance two have a
common perpendicular already. They cannot be perpendicular to
each other, since then their common neighbour's two triples
would coincide.

At most two cycle centres can have their extra neighbour in B.
Consecutive cycle centres cannot both do so, since there is at
most one contact between their common triple and the disjoint
triple B by uniqueness of the common perpendicular. Thus these
centres form an independent set on a five-cycle.

All centres off the cycle belong to B. It follows that **at
least three** cycle centres have their extra neighbour private
with m = 2. Change the comparison on three such pairs by §1.
Neither endpoint belongs to B. No changed charge enters the
replacement accounting for B, and the sole blocker at its
private ray also retains its ordinary comparison with that ray.
Thus the saving of 71451 still applies. The new savings give

    3·19782 = 59346 > 56081,

a contradiction.

## 4. Six-cycle

For each centre of the cycle let α be the angle between its
two mate frames, F = cos²(2α) and G = F+F²/3. By the six-cycle
bound used in 056r §5,

    Σ G ≥ q = 0.920 + 0.920²/18.

Each cycle centre has two directed marker charges. In the first
row on line 8 the marker deduction alone from 056r §5 gives
8·80000 q > 158442.

In the last row the minimum raw savings for two deficits are
162482, attained in a triple of the isolated edge. If one deficit
is on the cycle, the savings are at least 132027+114641, over
49401 more. Otherwise there are no replacement requests at the
cycle centres. By the raw winner deduction of 056r §5 at m = 1
the first residual decreases by at least

    120000 q − 6·10986 > 49401.

This excludes the last row.
