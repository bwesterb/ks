# An ordinary comparison at a fully shared basis

Take 29 distinct real rays in three dimensions with twelve
geometric bases. Impose every perpendicular pair and basis.
Assume ray-critical uncolourability and that every ray occurs
once or twice. Call these rays private and centres respectively.
Write E for the number of perpendicular pairs outside the bases.

**Theorem, computer-assisted.** On
[flat12 lines 39, 43, 46 and 47](../flat-data/flat12.txt#L39)
we have **E ≥ 27**, hence at least 63 perpendicular pairs.

The proof uses degree counts and the angular bounds of
[066c](066c-two-paths.md). At one type of centre it helps to
use the ordinary strength comparison even when the centre is
below its degree bound. Two new angular checks at a private
ray cover combinations of centre blockers.

## 1. Degree counts

Use the notation of 066c. At a centre its two-digit code gives
the counts of other centres in its two bases, larger first.
Write z for their sum. At any ray let m count extra neighbours
and q count the centres among them. By
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
the count k = z+m+q is at most four at centres, where it
counts bases containing a neighbour of the centre and missing
the centre itself.

Suppose E ≤ 26. Every private ray needs m ≥ 1 and so does
a centre of code 10, by
[046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
Two further requirements are useful.

* At a centre of code 00 we have m ≥ 2. Delete this centre and
  its four private mates. The remaining 24 rays have exactly ten
  bases. If m ≤ 1, any one remaining extra neighbour of the
  centre can be given zero by
  [056bq](../base-types/056bq-ten-forcing-one.md).
  Restoring the centre as one and the four mates as zero gives
  a colouring.
* At a centre of code 20 we have m ≥ 1. Otherwise at its fully
  shared basis it has no side in its perpendicular plane.
  This contradicts [066d](066d-redundant-basis.md).

Apply both inequalities (1),(2) of
[056r](../base-types/056r-blocked-candidates.md), taking the
smallest savings separately for the two inequalities. Enumerate
the seven centre degrees m in the indicated ranges, sorted
within each code. For each E from 0 to 26 let M be their sum
and d = 2E−M the sum at private rays. For the 22 private rays
take all counts

    H = Σ_private (m−2)₊,       max(0,d−44) ≤ H ≤ d−22,
    D = H+44−d.

Here D counts the private rays with m = 1. In every surviving
row **E = 26 and H = 0**. Thus every private ray has m = 1 or 2.

| Line | Centre codes | Degree rows left | Minimum deficit in §3 |
|---:|:---|---:|---:|
| 39 | 00 10 10 11 20 20 20 | 1 | 99580 |
| 43 | 00 00 10 11 20 20 21 | 7 | 7390 |
| 46 | 00 20 20 20 20 20 20 | 1 | 20930 |
| 47 | 00 10 10 10 20 20 21 | 3 | 78930 |

## 2. Comparisons at two extra neighbours or fewer

Use [040d](../turn-count/040d-multiple-centre-mates.md)
and 066c §2 with no private marks or reserves. On an extra
pair from a centre to a private ray make the following choice.

* Use **a** when k = 4 at the centre or its code is 20. Use
  ordinary strengths, claim the additional harmonic correction
  of 040d §1 and move 3100 from the centre to the private
  ray when the latter has m = 2.
* Otherwise use **b**. Give the centre a multiplier 1.05 and
  move 43400 from the private ray to the centre.

The correction and its proof in 040d use only the two bases
through the centre and the one through the private ray, so
the same correction is available for a centre of code 20 with
m = 1 and q = 0. For bookkeeping claim the 3100 deduction
even when the private ray has m = 1, then restore 3100 D in
the private sum.

The following centre prices include these transfers. In each
row the entries are in increasing q starting at zero. They are
exactly the rows needed in §1.

| Code | m | Prices |
|---:|---:|---|
| 00 | 2 | 437800, 449400, 467500 |
| 10 | 1 | 374400, 388500 |
| 10 | 2 | 531350, 562400 |
| 11 | 0 | 307000 |
| 11 | 1 | 517900, 538500 |
| 20 | 1 | **461900**, 470000 |
| 20 | 2 | 601480 |
| 21 | 0 | 459000 |
| 21 | 1 | 597400 |

The bold row uses the new upper bound 465000 before the 3100
transfer. Use 066c for 388500 and the tables of 040d §2 and
[042c §3](../three-bowties/042c-marked-comparisons.md)
for the other prices. At a centre, all ordinary fourth-harmonic
deductions of 040d apply, including those at a pair of centres.

At a private ray use 152100 for m = 1 and 289060 for m = 2.
As in 066c all comparisons are already covered by 040d and
042c apart from the two combinations aa and ab. Check both
directly, including the positive harmonic term 2625 Y for
each a. The bounds **before transfers** are respectively
282860 and 329360, hence in both cases after transfers

    282860+2·3100 = 329360+3100−43400 = 289060.

## 3. Summing and verification

Take s = Σ z/2 over centres and U the number of disjoint
pairs of bases with no contact. For each degree row take all
possible counts q at the centres subject to q ≤ m and k ≤ 4.
The sum of q is even and at least twice any one q. As in 066c,

    U = 66−7−s−26−M−Σ q/2.

Add the centre prices of §2 to

    15850 U + 94500 + 22·289060 − (136960−3100) D.

By 066c §2 (1) this sum must be at least 10⁷. The last column
in §1 gives the minimum of 10⁷ minus the sum. All four minima
are positive.

Run `python3 -B ordinary_comparison.py` here after checking
the cited estimates. The [script](ordinary_comparison.py)
evaluates both tables and runs the angular box checks using
[check_many.cpp](../turn-count/check_many.cpp)
and [sample_many.py](../turn-count/sample_many.py).
It uses the saturated branch for the single centre test.
For the private tests give both blockers two harmonic terms
and add the 2625 Y fee on each a alone. The comparison ratio
of b at the private end is 1.05. Do not sort angles in the
mixed test. The rounding allowances of 040d §4 still suffice,
since there are only two angles, two penalties, four harmonic
terms and at most two 2625 Y terms in each private test.
The new tests visit 807 boxes for the centre, 17850 for aa
and 22661 for ab.
