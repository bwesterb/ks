# One adjacent pair of centres needs at least 33 extras

**Theorem.** Under the assumptions of [031b](031b-adjacent-centres.md),
**E ≥ 33**. This concerns [line 6](../flat-data/flat11.txt#L6) of the
flat eleven-base problem on 29 real rays.

Here is the obstruction at E = 32. High private rays, those with at
least three extra neighbours, would have to form a path on three or
four vertices, each of extra degree three. Their other neighbours are
severely constrained by a pentagon inequality. A short exact check
shows there is no way to place the remaining edges. The proof uses
no colouring search.

The new step is to choose who pays for a conflict on one extra pair
using **other** blockers at its endpoints. This gives a saving at
each end of a path. Choosing weights independently on different
pairs is legitimate because winner selection is unchanged and we
only need to charge each actual conflict somewhere.

## Six rows at the centres

Use the notation of [031b](031b-adjacent-centres.md) and
[031d](031d-contact-triangles.md). Centres 0 and 1 belong to the
base T = {0,1,4}. A wing has just one centre and a loose base has
none. Extra pairs are perpendicular pairs outside bases. At a ray,
m counts extra neighbours, q counts centres among them, z counts
centre mates in its bases and k = z+m+q. Write

    d = Σ_private max(0,2−m),       h = Σ_private max(0,m−2).

By 031d it suffices to exclude E = 32. At this value the excess
of the 031b allowance over one, in units of 10⁻⁷, is V−129284d.
The 391 centre rows in 031d leave only the following with
nonnegative excess. In each row the upper and lower bounds on d
agree. The digits list degrees in centre order.

| m | k | Extra pair among centres | V | d |
|---|---|---|---:|---:|
| 2224 | 3324 | none | 18576 | 0 |
| 2233 | 3333 | none | 23120 | 0 |
| 2244 | 3344 | none | 133872 | 1 |
| 2323 | 3423 | none | 28556 | 0 |
| 2334 | 3434 | none | 143852 | 1 |
| 2323 | 4433 | 02 | 50436 | 0 |

Use the rules of [031c](031c-bases-and-ends.md). The k values sum
to at most seven on each extra pair. If d = 0, private extra
neighbours of a centre with k = 4 are therefore in loose bases.
Two disjoint bases can have at most one perpendicular pair across
them. No added pair may form a triangle or square.

* At 2224, Rule V at centre 3 requires 0, 1 and 2 each to have
  an extra pair to a private mate of 3. Indeed the extra neighbours
  of 3 are loose and there is no path of length two on centres
  starting from 3. These three targets must be distinct. A shared
  target would have k ≥ 5 and both sources would need k ≤ 2.
  Two targets in the same wing give a k sum of at least twelve
  there, exceeding eleven.
* At 2323 without 02, Rule V at centre 1 similarly requires 2 and
  3 each to have an extra pair to a private mate of 1. Again these
  targets are distinct and cannot both be in the wing. Of 2 and 3
  only 2 can reach ray 4, since 4 then has k ≥ 5. Thus 24 is extra.
  Centre 0 cannot send either extra pair to a wing of 2 because
  this gives a square through 4, or to the wing of 1 because this
  gives a triangle. It can reach at most one private mate of 3 by
  the square ban. Hence 0 reaches a loose base. Together 0 and 1
  use up the contacts from T to all four loose bases. Yet 4 needs
  another extra neighbour with k ≤ 2, necessarily a loose private
  ray since 2 is already a neighbour. This is impossible.
* With 02 extra, centres 0 and 1 again use up all four contacts to
  loose bases. Ray 4 cannot reach 2 by the triangle ban, or 3 by
  the k sum bound. It cannot reach the wings of 0 or 1, or either
  wing of 2 since 02 already gives the contact. At most one private
  mate of 3 remains possible by the square ban, contradicting m ≥ 2
  at 4.

In each remaining row with d = 1, exactly two centres have k = 4.
By the second lower bound of 031d their pair forces the sole
deficient ray to be a wing slot with z = q = m = 1 reached by a
k = 4 centre.

## Smaller allowances

Use A = 155524 and B = 26240. Keep the 031b comparison factor
1.037 at centres of k = 3 and one at centres of k = 4. For these
three rows use the following tighter centre allowances. Include a
surcharge of **34100** for each private neighbour of a protected
centre.

| z | m | Own allowance | Including surcharges |
|---:|---:|---:|---:|
| 1 | 2 | 461580 | 529780 |
| 0 | 3 | 437450 | 539750 |
| 1 | 3 | 622096 | 622096 |
| 0 | 4 | 622096 | 622096 |

Here is the slight sharpening to the grid error of
[026](../flat-winners/026-weighted-conflicts.md). For every ratio
r ≤ 1.04 used below,

    H(r,u) = r |cos u| / √(1+r² cos² u)

has second derivative at least −5/4 between its upward corners,
since (1+3r²)16/(25√5) < 5/4. Rounding the blockers to adjacent
grid points of spacing δ = π/N with their mean angles preserved
costs at most 5δ²/32 by variance at most δ²/4. The trapezoidal
correction at step δ/2 costs at most 5δ²/192 by applying convexity
after adding 5u²/8 on each sample interval.

For rounding the relative mate angle α, the negative mate
envelope is convex between two corners with slope drops
4/(3√3) < 4/5. For a corner at x, use 4/5 times the interpolation
excess of the positive part (t−x)₊ as in 026. Integrating that
excess over x gives half the rounding variance. Indeed if a is
the left endpoint of the rounding interval, integrating the ramp
over x in that interval gives (t−a)²/2. Each of the two corners
sweeps the rounding interval once as the azimuth goes around the
circle of length π. The mean loss is therefore at most
(4/5)(δ²/4)/π ≤ δ²/15. At each step we may keep the original
maximising branch. The sum of the three corrections is below
δ²/4.

Thus for a centre we may add just ceil(25000000/N²) in the working
units. The sampler of 026 for three blockers gives 436946+499 at
N = 224 and the sampler of 031b for two extras and a shared mate
gives 461332+245 at N = 320. The private estimates below can use
the original larger grid corrections.

For the private part of the accounting use 2A+(m−2)B for m ≥ 2
and mA otherwise, with surcharges already in the centre table.
We justify these allowances with savings below. The excess before
savings, now using h−d = 14−Σ_centres m, becomes

| Centre m | d | h | Excess |
|---|---:|---:|---:|
| 2233 | 0 | 4 | 20220 |
| 2244 | 1 | 3 | 3148 |
| 2334 | 1 | 3 | 13118 |

## How to pair the blockers

Call a private ray low if m ≤ 2 and high otherwise. A private ray
of m = 5 would have z = q = 0 and need five targets of k ≤ 2,
all loose since the only possible deficient slot has k = 3. There
are only three other loose bases. Thus the highs have m = 3 or 4.
At m = 4 they cannot have centre blockers, since q ≥ 1 would give
k ≥ 5 and all centres have k ≥ 3. At m = 3 there can be at most
one, necessarily protected.

At each ray we may sum the charges for separate groups of blockers
by a union bound. Split into groups as follows, using the quarters
between mate lines in the plane perpendicular to the ray.

* At a low ray each blocker is a single.
* At m = 3 choose two blockers in a common quarter as a pair and
  keep the other single.
* At m = 4 use two pairs if the quarters split 2+2. Otherwise use
  a triple in one quarter and a single.

Each single is budgeted A, each pair A+B, each triple A+2B, plus
any surcharges. Ordinary pairs and triples meet these bounds by
[011](../twelve-bases/011-bowtie-bound.md). In fact a triple costs
at most 190765, since its four gaps give at most
4f(π/8)−f(π/2) in the notation of [001](../pentagon-loss/001-pentagon-loss.md).
This saves **17239**.

For private to private comparisons the default ratio is one. On
certain edges chosen below we multiply a blocker's strength by
1.04 at a pair, so the opposite end sees ratio 1000/1040. Do
this only when that opposite end is a single. Hence these changes
never compete for the same comparison. The following bounds use
the directed samples of [check_high.py](check_high.py).

| Case | N | Sampled upper bound + correction | Allowance |
|---|---:|---:|---:|
| Single, protected blocker | 1280 | 189594 + 18 | 189624 |
| Single, reciprocal 1000/1040 | 768 | 122307 + 50 | 122370 |
| Pair, one protected | 400 | 206628 + 183 | 207000 |
| Ordinary pair, one near a mate | 400 | 162264 + 183 | 163000 |
| Pair inside, one boosted | 400 | 208868 + 183 | 209060 |
| Pair inside, both boosted | 400 | 232451 + 183 | 233000 |

Near means within π/40 of either mate. Inside means both are at
least π/40 from the mates. These cutoffs are grid points, so
rounding preserves each closed case. For the near bound reflect
the quarter and exchange the ordinary blockers if necessary to
place the first one near angle zero.

A pair containing a protected blocker already saves at least
A+B+34100−207000 = **8864**. Leave its weights unchanged. For an
ordinary pair, call an end available if the opposite end of the
edge is a single. If one blocker is near a mate, leave both
unchanged and save at least A+B−163000. Otherwise boost the
available blockers. Each reciprocal single saves A−122370 = 33154.
With one or two available the net savings are at least

    A+B+33154−209060 = 5858,
    A+B+2·33154−233000 = 15072.

In particular any pair with one available end can save 5850,
and one with two available ends can save 8864.

A triple already exceeds both budgets for h = 3. For h = 4
there is either another high ray of m = 4 or two of m = 3.
A second triple suffices. If the other m = 4 ray uses pairs,
at most one blocker is the first high ray, so a pair with a
low blocker saves at least 5850. In the case of two m = 3 rays,
their pairs cannot both consist entirely of high blockers since
this would give a triangle of extra pairs. One pair therefore
contains a centre or a low blocker and saves at least 5850.
Together with 17239 this exceeds 20220. Hence there are no triples.

## The path

Make a graph with one vertex per chosen pair, joining two vertices
when the same extra edge is used in their pairs at both ends.
There are h vertices of maximum degree two. A cycle would give a
closed trail of distinct extra edges of length at most four, which
is impossible. Thus all components are paths, allowing isolated
vertices.

Every degree-one vertex saves at least 5850 and every isolated
vertex at least 8864. Indeed every end outside these mutual edges
is either available or a protected blocker. Since h ≥ 3, two or
more components save at least 2·5850+8864 = 20564. This exceeds
every budget. We have a single path. It visits h distinct high
rays, since repeating one would give a closed trail of length at
most three. Thus all high rays have m = 3. An additional edge
between high rays would give a triangle or square.

The path saves at least 11700. This eliminates 2244 and leaves
at most **8520** for 2233 and **1418** for 2334.

## A pentagon cannot use three specified low rays

On a pentagon of perpendicular rays mark a low vertex F when
one incident cycle edge is extra and one is a base edge. Mark
it R when both are extra. These are all the low vertices, since
two base edges there would yield a chord and a square. If two
adjacent vertices are marked F then **the opposite vertex must
be a centre or high**.

Indeed at a low ray each single can still save
K F(p)−10 in the notation of 031d, with K = 57500. Use the
single comparison check of [026d](../flat-winners/026d-no-33.md)
also for the two changed allowances 189624 and 122370. For two
extra edges at the same ray the joint K R(p)−20 bound of 031d
continues to hold. The proof in different quarters is unchanged.
In one quarter it suffices to save K, since R ≤ 1. With no
protected blocker the two single allowances sum to at least
2·122370 against a joint cost at most A+B by monotonicity.
With one protected blocker compare 189624+122370 to 207000.
With two use the bound 239071+7121 of
[026e](../flat-winners/026e-centres.md).

If the opposite vertex is F, the retained indices 124 of the
pentagon in 031d give a sum at least 0.150. If it is R, the
indices 023 give at least 0.399. The three terms therefore save
at least 0.150K−40 = 8585 beyond the path savings. This proves
the claim in either row.

## The remaining placements

[check_32.cpp](check_32.cpp) uses the numbering and initial
symmetry reductions of 031b.

1. Place the extra pairs of the four centres, in increasing order
   of centre and then slot. No extra pair may form a triangle or
   square. Test the k sum with q as placed so far and m ≥ q.
   Once complete, check Rule V at each centre of k = 4.
2. At every private ray set a preliminary m equal to two, reduced
   if needed by the k bounds there and on all pairs to centres.
   In the case d = 1 we have proved the deficient ray is forced
   this way. Reject if the total deficit differs from d. A
   candidate high must admit m = 3 and have z+q ≤ 1 to be on the
   path. Thus every future target with a private edge to add
   already has preliminary m > q. Check that the demands m−q
   can reach enough distinct target bases, both at each ray and
   over each base together.
3. Try the ordered paths of h eligible slots, increasing m by
   one at each used slot. Enforce k sums and the triangle and
   square bans. Slots on the path have distinct bases, since
   two in a common base would be at distance at most three along
   the path. Within a fresh group use only the first slot of
   each identical centre pattern. Of adjacent interchangeable
   groups with identical patterns require the earlier group to
   be used first. These permutations fix all earlier choices.
4. Check Σk ≤ 10 plus the number of centres in each base. Fit
   the remaining exact degrees recursively. For each slot list
   all other slots still needing edges subject to the k sum,
   the triangle and square bans, no more high to high pairs,
   and the pentagon test on every cycle closed by the new pair.
   A pentagon closed by ab is found by taking u adjacent to a,
   w adjacent to b, and v adjacent to both u and w. Once ab
   passes the triangle and square tests these five are distinct.
   It suffices to test the pentagons closed in this last step
   of the search.
5. Check the distinct target base counts as in step 2. When a
   slot requires as many neighbours as available target bases,
   we can branch just on the options within one such base.
   Choose a slot with the smallest resulting list, try every
   option and recurse. Any completed assignment stops the
   checker with an error.

Run from this directory with assertions enabled.

```sh
python3 -B check_triangles.py
python3 -B check_high.py
g++ -std=c++17 -O3 -march=native check_32.cpp -o /tmp/ks-check-32
/tmp/ks-check-32
```

| Centre m | Placements | After preliminary checks | Ordered paths | Recursive fit nodes |
|---|---:|---:|---:|---:|
| 2233 | 12,708 | 9,800 | 4,378,360 | 4,387,670 |
| 2334 | 3,118 | 14 | 1,085 | 852 |

Counts include repetitions. Neither row has a completion. This
excludes E = 32.
