# One adjacent pair of centres needs at least 32 extras

**Theorem.** Under the assumptions of [031](031-endpoint-capacities.md),
suppose exactly one base contains two centres and none contains three.
This is [line 6](../flat-data/flat11.txt#L6). Then **32 ≤ E ≤ 38**.

The upper bound is 031. For the lower bound we combine a weighted
winner estimate at the two adjacent centres with a search that fixes
the centres first. A branch can finish as soon as the chosen extra
pairs preclude every colouring. Both geometric contradictions used
at that point hold even if further orthogonalities are allowed.

## Two types of centres

Use the notation of [026e](../flat-winners/026e-centres.md) and 031.
Here m is the extra degree, q the number of extra neighbours that are
centres, z the number of centre mates and k = z+m+q. Two centres have
z = 1. The other two have z = 0. Each private ray has z = 0,1 or 2.

As in [013](../flat/013-flat-pair-budget.md), choose a uniform unit
direction p. The strength of a ray x is the absolute inner product
of a unit representative with p. In every base the strongest ray wins.
Select every centre winning at least once, then the private winners in
the bases still uncovered. Every base is met. A conflict is a selected
orthogonal pair. It must be an extra pair or the adjacent centres.
An uncolourable family always gives a conflict. Ignore ties of measure
zero.

Charge a conflict to the weaker ray, multiplying centre strength by the
factor in the table only when comparing with a private ray on an extra
pair. Compare two centres at equal strength. This leaves selection
unchanged. We bound the probability at each ray that it wins somewhere
and could be charged. Extra neighbours count as blockers, and so does
a centre mate if the ray itself is a centre.

Use units of 10⁻⁷ and put

    A = 155524,   B = 26240,   D = A−B = 129284.

By 026e, the private allowance before surcharges is

    2A + (m−2)B − D max(0,2−m).

Add 34160 per blocker of factor 1.037 and 51400 per blocker of factor
1.055. To see the same angular cases suffice here, recall that k ≤ 5
at private rays and k values on an extra pair sum to at most seven.
Every blocker of factor 1.055 has k = 3. Thus at m = 3 two stronger
blockers would both have factor 1.037. At m = 4 there can only be one
and its factor must be 1.037. At m = 5 there are none. These are
precisely the restrictions used in 026e.

Include the surcharges for each centre's private neighbours in that
centre's cost. The following entries cover all possible q since
0 ≤ q ≤ m and k ≤ 4 at each centre.

| z | m | q | Factor | Own allowance | Cost with surcharges |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 1 | 0 | 0 |
| 0 | 1 | any | 1 | 234938 | 234938 |
| 0 | 2 | 0 | 1.037 | 386000 | 454320 |
| 0 | 2 | 1 | 1.055 | 408800 | 460200 |
| 0 | 2 | 2 | 1 | 469875 | 469875 |
| 0 | 3 | 0 | 1.037 | 438000 | 540480 |
| 0 | 3 | 1 | 1 | 562925 | 562925 |
| 0 | 4 | 0 | 1 | 622096 | 622096 |
| 1 | 0 | 0 | 1 | 155524 | 155524 |
| 1 | 1 | 0 | 1.037 | 337500 | 371660 |
| 1 | 1 | 1 | 1 | 382500 | 382500 |
| 1 | 2 | 0 | 1.037 | 462180 | 530500 |
| 1 | 2 | 1 | 1 | 546500 | 546500 |
| 1 | 3 | 0 | 1 | 622096 | 622096 |

At z = 0 the entries are from 026e. For z = 1 and m = 0 the centre
can only lose to its shared mate while winning its other base,
so the single private blocker bound applies. At z = 1 and m = 3
there are four ordinary blockers and the usual four-blocker estimate
applies. The remaining entries use the following calculation.

## A blocker at a fixed angle

Take the charged centre as vertical axis. Use the azimuth u modulo π
and [026's function](../flat-winners/026-weighted-conflicts.md)

    H(r,u) = r |cos u| / √(1+r² cos² u).

The shared mate is at angle zero. Put F(u) = max(H(1,u),H(1,u−π/2)).
By reflection we can put the second mate pair at α and α+π/2 for
0 ≤ α ≤ π/4. The winning threshold is M(u) = min(F(u),F(u−α)).
The shared mate is both a mate and a blocker of weight one. Thus the
required upper bound is the mean over u of

    max(M(u), H(1,u), max_i H(r,u−b_i)) − M(u)

where the one or two extra blockers have angles b_i. The ratio r is
one or 1000/1037. This includes all the needed cases because if there
is a centre among the extra neighbours we use equal comparisons.

Use [check_anchor.py](check_anchor.py), with grid spacing δ = π/320
for α and the extra blockers. As in 026 the corrections for rounding
blockers, rounding α and trapezoidal integration on the δ/2 grid
are bounded by δ²/4, δ²/6 and δ²/24 in ordinary units. The fixed
blocker needs no rounding. After rounding M down and the blockers up,
sum the gain from the fixed blocker alone. Use the larger of that
blocker and the rounded M as the threshold in a second sum for the
remaining gain. This decomposition keeps the upper rounding valid
for the whole maximum. For two equal extra blockers split both gaps
at their midpoints and use prefix sums of the nearer blocker.
Coincident extra blockers are covered by the single case.

| Extra blockers | Ratio | Sampled upper bound | Add | Allowance |
|---:|---:|---:|---:|---:|
| 1 | 1 | 382011 | 448 | 382500 |
| 2 | 1 | 545978 | 448 | 546500 |
| 1 | 1000/1037 | 336706 | 448 | 337500 |
| 2 | 1000/1037 | 461332 | 448 | 462180 |

## What remains after fixing the centres

Write W for the sum of the four costs with surcharges and M for the
sum of the centre extra degrees. Let N be an upper bound on E. On
the 25 private rays put

    d = Σ max(0,2−m),       h = Σ max(0,m−2),       T = 2N−M−50.

Then h−d = 2E−M−50 ≤ T. The sum of charge bounds must be at least
one, so

    d ≤ floor((W+50A+TB−10⁷)/D) = d₀,       h ≤ T+d₀ = h₀.

We also use a local price test. For each integer j from 0 to 14
apply the endpoint price f(k) = 500j(2k−7) just to the pairs of two
private rays. Their total price is nonpositive by the k sum bound.
At each private ray maximise

    (m−2)B − D max(0,2−m) − (m−q) f(z+m+q)

over the remaining possible range of m. Adding these maxima to
W+50A−10⁷ must give a nonnegative result.

## Search and symmetry

[search.cpp](search.cpp) uses the following numbering after permuting
the rays and bases of line 6. The centres are 0 to 3. Base 0 is
{0,1,4}. Bases 1 and 2 have centres 0 and 1, bases 3 and 4 centre 2,
and bases 5 and 6 centre 3. Their private slots are the successive
pairs from 5 to 16. The last four bases have the triples from 17
to 28. A group is the set of private slots of a base.

1. Choose all extra centre pairs, then all centre degrees. Enforce
   the k bounds of 031. By relabelling require m₀ ≤ m₁ and m₂ ≤ m₃.
   Reject impossible d₀,h₀.
2. Place the extra centre to private pairs, centre by centre in
   increasing order, never forming another triangle or a square.
   Among interchangeable slots in one group put a 1 before a 0 in
   the vector of centre contacts. Among interchangeable groups
   (3 and 4, 5 and 6, or the loose bases) order the incidence matrices
   lexicographically with 1 first, scanning by centre and then slot.
   The ordering test on adding a 1 is safe. If the preceding group
   has 0 there and the earlier entries tie, all those earlier entries
   and that 0 have already been fixed. The same applies to the
   slot test.
3. At a private ray x the cap on final m starts at 5−z−q. Each extra
   neighbour y already placed gives a cap 7−k(y)−z−q. The number of
   possible new neighbours gives a further cap. Apply the price test.
   Open the remaining possible private pairs. For each new pair
   require the k sum bound after adding the pair. When d₀ = 0 one
   may use final m ≥ 2 at every private ray in this test.
4. Adding a private pair ab closes every option from b to a vertex
   at distance at most two from a and conversely. Also close options
   between the old neighbours of a and of b. This preserves the ban
   on new triangles and squares. Update the caps, removing options
   at saturated slots and options violating the k sum bound.
5. The current value of h is a lower bound. If h = h₀ there can
   be no more increases at slots already of degree at least two
   outside bases. For d, bound each group's final deficit below
   in two ways. At each slot use the smaller of its cap and current
   m plus the number of distinct target groups among its open
   neighbours. Also take the current group deficit minus the number
   of target groups available to the group as a whole. Each pair
   of bases can accommodate at most one such private pair. Take
   the larger lower bound for each group, and sum over groups.
6. If this sum reaches d₀ then every group with zero lower bound
   must reach zero deficit. Suppose a slot x there needs exactly
   as many new neighbours to reach two as it has available target
   groups. It must use each one. No other slot of its group can
   use them, and any target with only one option forces a pair.
7. For ordinary branching choose a colouring of the current graph,
   trying each independent subset of the four centres and then one
   allowed slot in each remaining group. An uncolourable completion
   must add some open pair of the selected private slots, since every
   centre contact is already fixed. Branch on each such pair. The
   absence of any such pair refutes this branch.
8. After trying a pair, later branches may exclude its whole orbit
   under permutations of slots that have the same group, the same
   centre contacts and no chosen private pair yet. These permutations
   fix the current graph. The forbidden pairs inherited from earlier
   branches are invariant because whole orbits were removed and
   the available permutations only shrink. All cap restrictions
   and forced exclusions are necessary for the completion. Thus a
   completion using an equivalent pair would have a relabelling in
   the branch already tried, whether or not this relabelling fixes
   the chosen colouring. The inner loop can revisit some equivalents,
   causing harmless repetitions.

## Geometry and reproduction

If there is no colouring, [geometry.hpp](geometry.hpp) first uses the
strict projection cycle of [026f](../flat-winners/026f-no-36.md).
If this fails it uses the sign equations of
[026g](../flat-winners/026g-no-four-bowties.md). Every strict inequality
comes from established orthogonalities and distinct rays. The sign
equations also hold for a partial graph. In particular, if a known zero
term leaves two terms in the expansion of a perpendicular pair on a
base, those two terms cannot vanish together, as proved in 026g.
Any leaf escaping both tests stops the checker with its adjacency
masks.

Run from this directory with assertions enabled.

```sh
python3 -B check_prices.py
python3 -B check_anchor.py
g++ -std=c++17 -O3 -march=native search.cpp -o /tmp/ks-line6
/tmp/ks-line6 31
```

| Stage for N = 31 | Count |
|---|---:|
| Placements of centre contacts entering the private tests | 33,691 |
| Placements passing the preliminary caps and prices | 1,290 |
| Private search nodes | 33,844,984 |
| Forced private pairs | 13,278,527 |
| Uncolourable leaves rejected by a strict cycle | 4,809 |
| Further leaves rejected by signs | 165 |
| Unresolved leaves | 0 |

Counts include repetitions. This rules out E ≤ 31.
