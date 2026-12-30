# A linear increase in extra pairs with higher multiplicity

**Theorem.** Take n = 29 or 30 distinct real rays in dimension
three covered by T listed bases, 11 ≤ T ≤ 14. Impose exactly one
1 in every listed base and at most one per perpendicular pair.
Assume ray-critical uncolourability. At a ray let r be its number of
listed bases. Write

    L = Σ (r−2)₊,        E = number of perpendicular pairs outside the bases.

If L ≥ 1 then **E is at least L plus the table entry**.

| n | T = 11 | T = 12 | T = 13 | T = 14 |
|---:|---:|---:|---:|---:|
| 29 | 28 | 24 | 18 | 13 |
| 30 | 30 | 25 | 20 | 15 |

For example, on 29 rays in 14 bases the lower bound is 14 with
one threefold ray, 15 with one fourfold ray and 17 with two
fourfold rays, all other multiplicities at most two. If only the
number of rays in three or more bases is known, substitute that
number for L. The criticality hypothesis can be weakened to the
two extra-neighbour requirements in §1 of
[046f](046f-both-mates-and-high-rays.md).

The proof counts how often a given shared ray occurs in bases of
each size of shared part. No incidence list, enumeration of
isomorphism classes or search for extra pairs is needed. The
[checker](high_profiles.py) uses standard Python. The averages
from 046f leave just two cases to examine at the end.

## 1. Data kept from the bases

Keep the notation of 046f. A shared ray has r ≥ 2, and a high ray
has r ≥ 3. Let q be the number of shared rays in a base. The counts
of bases with q = 0,1,2,3 are ℓ,a,b,c respectively. A shared ray x
has type (rₓ,bₓ,cₓ), recording its total multiplicity and how
many of these occurrences have q = 2 and q = 3. Thus aₓ = rₓ−bₓ−cₓ
counts its occurrences with q = 1 and zₓ = bₓ+2cₓ counts its shared
mates. Let h count shared rays and p count private rays. We have

    w = Σ_shared(r−1) = 3T−n,        h = w−L,        p = n−h,
    Σ bₓ = 2b,       Σ cₓ = 3c,      a = 2w−L−2b−3c.

Partition w into h positive parts r−1, including at least one part
above one. For each multiplicity take every multiset of (bₓ,cₓ)
with bₓ+cₓ ≤ rₓ and zₓ < h. Require ℓ,a,b,c to be nonnegative
integers with aₓ ≤ a, bₓ ≤ b and cₓ ≤ c at every shared ray.

## 2. Two counts of paths of length two

The incidence graph of bases and rays has girth at least ten.
Two bases cannot share two rays. A triangle of bases with three
different crossings would force the same orthogonal triple at
each base. A quadrangle would give two common perpendiculars to
two different rays. Consequently a pair of bases has at most one
path through a single shared ray or through two different shared
rays and a middle base. Count unordered endpoint pairs throughout.

Put t = a+b+c, W = b+3c and g = Σ binom(rₓ,2) over shared rays.
There are g pairs of intersecting bases. For any shared mates x,y
in a base, picking another base at each of x,y gives
(rₓ−1)(rᵧ−1) additional pairs. These all use bases among the t.
Expanding and dropping the product (rₓ−2)(rᵧ−2) ≥ 0 gives

    g + W + Σ_shared (rₓ−2)zₓ ≤ binom(t,2).                          (1)

On the h shared rays form the graph joining mates. It has W edges,
degrees zₓ, and at most one common neighbour per pair. Of the W
adjacent pairs, only the 3c pairs from wholly shared bases can
have any common neighbour, since the third mate is unique. Hence

    Σ binom(zₓ,2) ≤ binom(h,2) − W + 3c,
    Σ zₓ² ≤ h(h−1) + 6c.                                            (2)

The multisets passing (1),(2) are the profiles in the first
count column of §6.

## 3. Two simple upper costs

For each profile suppose E is at most the proposed bound minus one.
In every test we may set E equal to this upper limit. For s = 0 and
s = 71000 separately, use the necessary inequality

    10⁷ ≤ 2(A+s)E − 2sp + Σ_shared
               [ max_m (Uₓ(m)−(A+s)m) + 1_{rₓ≥3} s bₓ/2 ].           (3)

Here A = 155524 and U is given in §2 of 046f, with j determined
by the largest q of any occurrence minus one. For each x take
0 ≤ m ≤ 29−2rₓ since n ≤ 30, and impose m ≥ 1 for zₓ ≤ 1.
For s = 0 this drops the private savings and H from (1) of 046f.
For s = 71000 use (3) there with p₁ ≥ 2p−2E+M. The s bₓ/2 term
allows for the high occurrences with q = 2. These two inequalities
leave 156 profiles over all eight rows.

## 4. Counting pairs in subfamilies

Strengthen (1) on each of the three subfamilies retaining all bases
with q ≥ i, for i = 1,2,3. Write N for the retained count and uₓ for
the retained multiplicity. First use Σ binom(uₓ,2) pairs. For each
retained q separately, form the multiset of numbers uₓ−1 over
shared occurrences in bases of this q. We must also use the sum
of all within-base pair products of these numbers. Take the larger
of two lower bounds for this sum.

* Let d be the sum of the numbers in a given base. The pair product
  sum there is binom(d,2) minus the sum of binom(value,2) in the
  base. For all bases of this q together the first terms are
  bounded below by distributing the total as equally as possible,
  and the subtracted terms are known exactly.
* Repeat each occurrence q−1 times. Each pair product uses two
  of the resulting copies. The minimum over unrestricted pairings
  is obtained by pairing largest with smallest, then recursing,
  by the exchange inequality for a sorted list.

For i = 3 a middle base with q = 2 gives further pairs. Its two
shared rays x,y supply cₓ cᵧ paths from one retained base to
another. Add a lower bound for their sum by pairing the cₓ values
on the q = 2 occurrences largest with smallest. All contributions
together must be at most binom(N,2).

**Six wholly shared bases.** The following additional case is
impossible. Suppose c = 6, every cₓ ≤ 2 and Σ binom(cₓ,2) ≥ 6.
Suppose also b ≥ 3 and every ray occurring in a q = 2 base as
a shared ray has cₓ ≥ 1.

Join the six wholly shared bases by their common rays. This simple
graph has at least six edges. It uses at least six more pairs by
paths of length two, since the degree sum is at least twelve.
At least three more pairs are used by the q = 2 bases as above.
The total is at most fifteen, so all these bounds are equalities
and the graph is 2-regular. It must be a six-cycle. The three
q = 2 bases must each join an opposite pair of its vertices. Each
uses two distinct rays occurring just once among the six, and no
such ray can be used twice since each vertex has only one opposite.
Consequently the six bases and any two of the three intermediate
bases contain a flat subpattern with eight vertices and ten edges
in its graph of bases. If the two intermediates shared a ray it
would have to be one of their two shared slots, already accounted
for. This contradicts the two-stars obstruction in
[046b §3](046b-sinks-and-candidates.md). Other occurrences outside
these eight bases do not affect that obstruction.

## 5. Retaining individual savings

Eight profiles remain. Test each integer M from 0 to 2E−p.
For fixed M let U* be the largest sum of Uₓ over shared rays for
which the extra degrees sum to M, with the ranges of §3. It is
obtained by starting at sum zero and adjoining one ray at a time,
maximising over its possible extra degrees.

Set

    d = 2E−M,         k = (2p−d)₊,        H₀ = (d−2p)₊.

At least k private rays have m = 1 and H ≥ H₀. Let D*(k)
minimise the sum of the first savings in 046f §3 when charging
exactly k private rays. We may choose any pairings of shared
occurrences into the q = 2 bases for this minimum, even pairing
two copies of the same ray. For q = 1 the shared codes are known
from the profiles and for q = 0 the row is always the same.

For clarity, first form a list of the shared codes occurring at
q = 2, using bₓ copies of each. The minimum cost of charging j
such bases is the cheapest way to select j disjoint pairs from
this list, priced by the corresponding table rows. The first
item is either skipped or paired with one of the later items.
Combine these costs with the q = 1 and q = 0 rows by adjoining
one base at a time, minimising over how many private rays to charge
in that base. Define D′*(k) by the same calculation with the
second savings. The individual rows are nondecreasing, so using k
is valid even when more such private rays are present.

The final raw condition is

    10⁷ ≤ A d − 129284 H₀ + U* − D*(k).                              (4)

Increasing E at fixed M increases d and decreases or preserves k.
Even once H₀ increases, A−129284 is positive. Thus the upper
limit on E remains a valid relaxation. The same holds for the
mixed condition below since 25K > 63500.

## 6. Reproduction and the two final cases

Run `python3 -B pressure.py` and `python3 -B high_profiles.py`
from this folder. The counts before the last column are multisets
of types. The last column also fixes M.

| n | T | Profiles | Pass (3) | Pass §4 | Pass (4) |
|---:|---:|---:|---:|---:|---:|
| 29 | 11 | 11 | 0 | 0 | 0 |
| 29 | 12 | 386 | 5 | 1 | 1 |
| 29 | 13 | 10861 | 2 | 2 | 0 |
| 29 | 14 | 159892 | 113 | 4 | 1 |
| 30 | 11 | 3 | 0 | 0 | 0 |
| 30 | 12 | 121 | 0 | 0 | 0 |
| 30 | 13 | 3814 | 0 | 0 | 0 |
| 30 | 14 | 77654 | 36 | 1 | 0 |

**Twelve bases.** The remaining profile on 29 rays has one
(2,0,1), two (2,1,1), two (2,2,0) and one (3,2,0).
Here E = 24 at the test limit, M = 3, k = 1, H₀ = 0,
U* = 3019004, F = 2368720 and D′*(1) = 508.

There is at most one simple incidence cycle. To see this, replace
each shared ray by a star on its incident bases, centred on one
of those bases. This gives a simple graph with w = 7 edges and
girth at least five. Indeed a shorter cycle could be compressed
by replacing each maximal segment in a single star with the
two-step path through its ray, giving a closed nonbacktracking
walk of length below ten in the incidence graph. The cycle rank
is unchanged, since replacing a ray of degree r by r−1 edges
removes one vertex and one edge without changing connectivity.
Private rays are leaves. In a component of girth at least five
with e edges on v vertices,

    4e² ≤ v Σ deg² ≤ v²(v−1)

by counting neighbours at distances one and two. For e ≤ 7 this
forces v ≥ e. Two cyclic components would require at least ten
edges. Thus the incidence cycle rank is at most one, giving o ≤ 1.
Now the right side of (2) in 046f, using U*, D′*(1) and o = 1,
is below 25·10⁷ by 4173340.

**Fourteen bases.** The other profile on 29 rays has two
(2,0,2), five (2,1,1) and three (3,3,0). Here E = 15 at the
test limit, M = 0, k = 8, H₀ = 0, U* = 5691488 and D*(8) = 347926.
The right side of (4) exceeds 10⁷ by only 9282.

If even one of the eight charged rays belongs to a base with
two high rays, use the additional 54000 in 046f §3. Every high
ray meets its hypotheses. Otherwise each charged ray in a q = 2
base costs at least 114641. The rest are in four loose bases.
Minimising over how many of the eight to put in those loose bases
already exceeds 347926+9282. This excludes the last case and
proves the theorem.
