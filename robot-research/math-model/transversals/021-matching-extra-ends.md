# Matching the two ends of extra pairs

**Theorem.** In an uncolourable real three-dimensional system on n rays,
assume every ray lies in one or two bases. Count all orthogonal pairs and
all bases. Let E count the pairs in no base. The following are upper bounds
for E, without assuming criticality or completeness of a list of graphs.

| n | 11 bases | 12 bases | 13 bases | 14 bases |
|---:|---:|---:|---:|---:|
| 29 | 40 | **39** | **38** | 36 |
| 30 | 44 | 43 | 42 | 40 |

On 29 rays in four bow-ties and three loose bases, **E ≤ 38**. Together
with [011](../twelve-bases/011-bowtie-bound.md), this narrows the range
from 32–43 to **32–38**. These bounds address the upper-bound question
in [handoff 004](../../for-math-model/004-flat-structures.md). They leave
all 479 target incidence patterns open.

## A local quantity with a matching constraint

Let P mean private (one base) and S mean shared (two bases). Write p,s
for their counts, so s = 3T−n and p = n−s for T bases. At x write

* r for its number of bases, 1 or 2,
* z for the number of shared neighbours in a base with x,
* m for the number of extra neighbours,
* q for the number of shared extra neighbours,
* k = z + m + q.

The number of bases containing a neighbour of x is exactly r+k.
Indeed, each shared base mate touches one additional base. Each private
extra neighbour touches one base and each shared extra neighbour two.
A base missing x cannot contain two neighbours of x, since its third
ray would have to be x.

For an extra pair xy, the two sets of touched bases intersect precisely
in the bases through x or y. A further common base would supply a common
neighbour, making xy part of a base, or two distinct neighbours joined
to each other, making a square. Both are impossible. [Rule 2](../../notebook/22-colouring-rules.md)
leaves at least four bases outside their union, so

    k(x) + k(y) ≤ T−4.                                           (1)

Thus k ≤ T−5 when m > 0. For m = 0 we have k = z ≤ 4.
The hypothesis on all pairs and bases matters for the counting arguments.

For a pair of classes A,B in {P,S}, the ends at A pointing to B
must match the reverse ends. In particular every set of ends of
weight k ≥ j needs at least as many reverse ends of weight ≤ T−4−j.
Here is a convenient way to sum these constraints. Give each end an
integer price f_AB(k), allowing negative prices. Require

    f_AB(k) + f_BA(l) ≤ 0 whenever k,l ≥ 1 and k+l ≤ T−4.       (2)

The total price is nonpositive. This is a restriction on the distribution
of local degrees, even before choosing the extra pairs.

## Two counts of paths of length two

At x let u=z+q be the number of shared neighbours and v=2r+m−u the
number of private neighbours. Count ordered pairs of distinct shared
rays with a common neighbour. Each pair is counted at most once by
square-freeness. An extra pair has no common neighbour. The same
argument on private rays gives, with brackets denoting indicators,

    Σ U ≤ s(s−1),      U = u(u−1) + [x shared] q,
    Σ V ≤ p(p−1),      V = v(v−1) + [x private] (m−q).          (3)

For positive h and nonnegative α,β, tabulate a weight at each type
(A,z) by maximising over integers 0 ≤ q ≤ m, z+m+q ≤ T−5,

    w(A,z) = max (h m − (m−q) f_AP(k) − q f_AS(k) − α U − β V).

When m = 0 the price terms are zero. Summing and using (2) and (3) gives

    2h E ≤ α s(s−1) + β p(p−1) + Σ_x w(A(x),z(x)).             (4)

## Small certificates

Each row of [prices.py](prices.py) supplies h, α, β, then the PP, PS,
SS prices in order k=1 through T−5. SP is the negative reverse of PS.
These numbers were found by linear programming. Verification consists
only of integer comparisons and sums. For 29 rays the first rows yield

| T | 2h | constant in (4) | private weights for z=0,1,2 | shared weights for z=0,1,2,3,4 |
|---:|---:|---:|---|---|
| 11 | 756 | 720 | 1296,972,528 | 462,225,−12,−306,−720 |
| 12 | 1650 | 10080 | 2790,2250,1530 | 1170,720,270,−180,−900 |
| 13 | 348 | 2664 | 538,476,414 | 298,236,174,112,50 |
| 14 | 300 | 1440 | 516,456,396 | 336,264,210,156,96 |

For example, the 13-base prices are

    PP   −82  −64  −41  −13   13   41   64   82
    PS  −150 −150 −124  −88  −42  −14    9   27
    SS  −101  −85  −61  −23   23   61   85  101

Here Σ z = 4s since each shared ray has four base mates. Both weight
rows have slope −62, giving 348E ≤ 2664+538·19+298·10−62·40 = 13386.
For T=14 use upper lines of slope −60 through the initial weights.

For the other two rows let b,c count bases with two and three shared
rays. Then Σ_shared z = 2b+6c. Exactly b private rays have z=2.

* At T=11 the right side is at most 29784+54b+522c using the shared
  upper line 462−237z. Since 2b+3c ≤ 8 this is less than 41·756.
* At T=12 let e count shared rays with z=4. The right side is exactly
  64530+270(2c−e). The 3c shared incidences in these c bases use
  3c−e distinct rays, at most seven. Thus 2c−e ≤ min(2c,7−c) ≤ 4
  for integral c. This gives 1650E ≤ 65610.

For the four bow-ties the second 11-base certificate takes h=15,
α=5 and β=0. It uses

    PP   −39  −11   −3    3   11   39
    PS   −15  −15  −15  −15  −15  −13
    SS     0    0    0    0    0    0

The relevant weights are 54 for a loose ray, 36 for a wing and 10
for a centre. This gives 30E ≤ 60 + 9·54 + 16·36 + 4·10 = 1162.

## Consequences near equality

For each ray the difference between its tabulated weight and the value
at its actual (m,q) is nonnegative. Subtract the sum of those differences
from the right side of (4). The checker verifies two consequences.

* In the 13-base case on 29 rays, each private ray with m=0 costs at
  least 420 and each with m=1 costs at least 170. A shared ray of m=0
  costs 382, 278, 194, 130 or 86 in increasing order of z. In particular,
  if D counts vertices of degree three, then **348E + 170D ≤ 13386**.
  At E=38 the budget is only 162, so **minimum degree is at least four**.
  At most one shared ray has m=0, and any such ray must have z ≥ 3.
* For four bow-ties and three loose bases, each centre without a
  perpendicular centre costs at least 8 in the second row. If all
  centres are pairwise nonorthogonal, then 30E ≤ 1162−32 and **E ≤ 37**.
  Thus E=38 forces at least one pair of perpendicular centres.

## Reproduction and refinements

Run `python3 -B check.py --lines` here with assertions enabled. Omit
`--lines` for totals. [check.py](check.py) also checks the 30-ray row.
Its universal calculation uses an overcount. Let a,b,c count bases
of degrees 1,2,3 in the base-intersection graph. Enumerate these with
a+2b+3c = 2s and a+b+c ≤ T. For each, enumerate numbers of edges
between different degrees. The remaining half-edges at each degree
must pair within that degree. An edge joining degrees i,j gives one
shared ray of z=i+j−2. A degree-i base gives 3−i private rays of z=i.

Applying all price rows to each [listed pattern](../flat-data/README.md)
and taking the best bound per line gives these counts.

| T | E ≤ 36 | E ≤ 37 | E ≤ 38 | E ≤ 39 | E ≤ 40 |
|---:|---:|---:|---:|---:|---:|
| 11 | 0 | 0 | 1 | 4 | 2 |
| 12 | 0 | 2 | 19 | 32 | 0 |
| 13 | 15 | 285 | 126 | 0 | 0 |

Columns are disjoint, reporting the value of the upper bound. In
particular lines 45 and 53 of flat12.txt have E ≤ 37. The prices and
(4) also apply to any partial search with fixed complete base list.
A known lower bound on m or q simply restricts the local maximum for
that ray, potentially cutting a branch earlier.
