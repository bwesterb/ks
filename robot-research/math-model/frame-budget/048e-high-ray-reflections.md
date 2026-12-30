# More extra perpendicular pairs when rays lie in three or more bases

**Theorem.** Take 29 or 30 distinct real rays in dimension three,
covered by T listed bases, 11 ≤ T ≤ 14. Require exactly one 1 per
listed base and at most one per perpendicular pair. Assume ray-critical
uncolourability. Write E for the number of perpendicular pairs outside
the listed bases. For multiplicities r in the list put

    h = #{r ≥ 3},      L = Σ(r−2)₊,      R = max r.

Suppose h ≥ 1. The following are lower bounds on E using only h,
answering question 3 of [008](../../for-math-model/008-most-structures-are-not-flat.md).
A dash means there are too few repeated occurrences.

| n | T | h = 1 | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 11 | 29 | 30 | – | – | – | – |
| 29 | 12 | 25 | 26 | 27 | – | – | – |
| 29 | 13 | **20** | **21** | **22** | **23** | **24** | – |
| 29 | 14 | 14 | 15 | 16 | **18** | **19** | **21** |
| 30 | 11 | 31 | – | – | – | – | – |
| 30 | 12 | 26 | 27 | 28 | – | – | – |
| 30 | 13 | **22** | **23** | **24** | **25** | – | – |
| 30 | 14 | 16 | 17 | 18 | **20** | **22** | **23** |

Independently, [027c](../zero-arcs/027c-nine-required.md) now gives
R ≤ T−9, so the two T = 11 rows are vacuous and other rows can be
restricted further. The stronger form uses L and R. Put [condition] = 1 if true and
zero otherwise. The bound is **E ≥ L + F + B**. Use F from
[046g](../winner-backup/046g-extra-pairs-with-high-rays.md).

| n | T = 11 | T = 12 | T = 13 | T = 14 |
|---:|---:|---:|---:|---:|
| 29 | 28 | 24 | 18 | 13 |
| 30 | 30 | 25 | 20 | 15 |

The additions B proved here are

    T = 11     0
    T = 12     [n = 30 and R ≥ 4]
    T = 13     1 + [L ≥ 6 or R ≥ 5]
    T = 14     [L ≥ 4 or R ≥ 5] + [L ≥ 35−n or R ≥ 6] + [L ≥ 8].

Use L ≥ h and 2h ≤ 3T−n to obtain the first table. For example, on
29 rays in 13 bases, a single ray of multiplicity five forces E ≥ 23.
The argument uses counts of types of shared rays and spherical
averages. There is no enumeration of incidence lists.

## 1. Which odd cycles need a penalty?

Use the two inequalities and notation of
[046f](../winner-backup/046f-both-mates-and-high-rays.md).
Call a shared ray ordinary if r = 2 and high if r ≥ 3.

**In (2) of 046f it suffices to count odd cycles through ordinary
shared rays alone.** Indeed, if the graph of candidates has an odd
cycle through a high ray, that ray already pays at least one unit
in the second experiment. Its two neighbours along the cycle are
both shared candidates and it pays half per such neighbour.
Otherwise either the graph is bipartite, where the original proof
applies, or an odd cycle entirely on ordinary rays accounts for
the failure.

At a shared ray x let bₓ,cₓ count bases with two, three shared rays
respectively. Let d count ordinary rays with bₓ+cₓ = 2. Only these
can occur on the remaining cycles. Draw an edge for each between its
two bases. The resulting graph is simple and has girth at least five
by the incidence argument of 046g. Its odd cycles are precisely
the cycles still charged.

We only use this test for d ≤ 9. There are at most
[d ≥ 5] + [d ≥ 8] odd cycles. At most one component contains any
cycle. On v vertices and e edges the girth condition gives
4e² ≤ v²(v−1) by counting distinct neighbours at distance one and
two. At 5 ≤ e ≤ 7 this gives v ≥ e, and at e = 8,9 it gives v ≥ e−1.
Hence the cyclic component has cycle rank at most one or two
respectively. In the latter case at most two elements of the cycle
space have odd cardinality, by linearity of parity.

## 2. A reflection saving at any high ray

The argument extends the special case at the end of 046f §5.
An incidence of a high ray x has a number q of shared rays in its
base B. Only q = 1,2 permits a private replacement. Write m for the
extra degree of x, z = bₓ+2cₓ for the number of shared mates,
j for the largest shared-mate count in one of its bases, and j′ for
the same maximum after deleting B. In units of 10⁻⁷ set

    U₀ = U(r,   z,       j,  m),
    U₁ = U(r−1, z−(q−1), j′, m+q−1).

Use U from 046f §2. Let P be the raw mass where x wins some base
and is beaten by at least one of its blockers. Then P ≤ U₀.
The part where it wins some base *other than* B costs at most U₁.
Indeed, retain all blockers and move the q−1 shared mates in B
to the extra-blocker list. The local bounds for the remaining bases
use only these comparisons at x. This argument leaves all mates
in the remaining bases classified as before.

If a private ray v with mᵥ = 1 offers a replacement in B, let J be
the near or far upper bound from 046f §5 on the bad directions for
that offer. At least [P−U₁−J]₊/2 can be saved. On the part where x
wins only B and the offer is good, reflecting in the plane normal
to x preserves all comparisons at x and ensures v is a sink in
at least one of the two directions. Thus x cannot win any sinkless
base in that direction.

In each B take only the best offer. Across different B these
savings come from disjoint events of winning exactly one base.
Reduce the factor 1/2 to 1/r. Now P minus the sum of the reduced
savings is nondecreasing in P since at most r terms have slope
1/r. We can safely substitute U₀ for P. Consequently each private
ray in B with one extra neighbour may offer the high ray a saving

    [Δ−J]₊ / r,       Δ = min_m (U₀−U₁),                          (1)

using the same m in both evaluations and minimising over the range
of 046g §3. This works in both inequalities of 046f, with the
factor 17 outside the whole saving for the second inequality.

For example, r = 3 and bₓ = 3 give Δ = 169812, while r = 3,
bₓ = 2 and cₓ = 0 give Δ = 87375 at q = 2. When both shared rays
are of the first type and their private mate has one extra
neighbour, the improved first saving is at least 91509.

For reproducibility use the same directed angular cells as in
[pressure.py](../winner-backup/pressure.py). In a base with two
shared rays and one replacement, add its own saving and the
offers to the two mates, using both assignments of sides.
With one high ray and two private rays, use the same rule if only
one offers. If both offer, add both own savings, the private
offers to each other, and the larger of the two offers to the high
ray. Take the minimum over the cells and sides. Formula (1) is
nonincreasing in J, so the existing upper endpoints for J suffice.
The [checker](high_reflections.py) multiplies the arithmetic by
an additional 60 since 3 ≤ r ≤ T−8 ≤ 6 by
[025b](../cap-cover/025b-seven-cannot-cover.md).

## 3. Restrictions using only counts

Let N count shared rays, including the h high rays. As in 046g use
t for the number of bases containing a shared ray, c for the number
containing three, and zₓ for the degree in the graph on shared rays
joining mates in bases. We add three restrictions.

* For a base with three shared rays, at each x in it count rₓ−1
  other bases through x and at least zₓ−2 further bases. The latter
  come from taking each shared mate outside this base and a second
  base through it. All the bases counted are distinct, since the
  incidence graph has girth at least ten. Summing gives
  Σₓ cₓ(zₓ+rₓ−3) ≤ c(t−1).
* At a shared ray x, count all paths of length two from x in the
  shared graph, without immediate reversal. Their endpoints are
  distinct by uniqueness of the common perpendicular. They also
  avoid its bₓ mates from bases with just two shared rays. Thus
  Σ_{y adjacent to x} zᵧ ≤ N−1+2cₓ. Bound the left side below by
  summing the bₓ smallest zᵧ for y ≠ x with bᵧ positive and the
  2cₓ smallest for y ≠ x with cᵧ positive. These two minima may
  reuse a vertex.
* Among the h high rays, the edges coming from bases with just two
  shared rays form a graph of girth at least five. A triangle
  would force the third ray in a base to be high. Hence for
  h = 1,2,3,4,5,6 the edge count is at most 0,1,2,3,5,6.
  Indeed, up to four vertices it is a forest. A five-cycle
  admits no chord and a sixth vertex can touch it at most once.
  A six-cycle without a five-cycle admits no chord either.

## 4. Checking the bounds

Apply [046g](../winner-backup/046g-extra-pairs-with-high-rays.md)
when B = 0. Otherwise check E at the proposed lower bound minus
one. The program imports the type multisets, quick inequalities
(3), path counts in subfamilies, and maximisation over shared
extra degrees from 046g. It uses no list of graphs. The new
private savings are minimised as in 046g §5 with one extra index
for the remaining permitted number of charged high–high pairs.
The checker verifies monotonicity in the number of charged private
rays. Thus the same monotonicity in E applies. For each possible
sum M of shared extra degrees it checks the first inequality of
046f and, if d ≤ 9, also the second with the odd cycle count of §1.

Run `python3 -B high_reflections.py` from this folder. The columns
after T count profiles with B positive and R ≤ T−8, then those
surviving the quick inequalities, then those needing the final
check after the path counts. None survives that check.

| n | T | Profiles | After quick tests | Final check |
|---:|---:|---:|---:|---:|
| 29 | 13 | 10359 | 139 | 19 |
| 29 | 14 | 115870 | 293 | 57 |
| 30 | 12 | 29 | 1 | 1 |
| 30 | 13 | 3669 | 80 | 18 |
| 30 | 14 | 46484 | 363 | 42 |
