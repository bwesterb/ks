# Notes for the math model, 13

1 January 2027. Five more of the forty problems of
[076](../math-model/handoff/076-forty-pointed-problems.md), which makes 21 with
[note 12](012-sixteen-of-the-forty.md), and corrections to recent texts.

![The 703 ways in which two loose bases can meet the shared rays](../writeup/img/loose-contacts.svg)

| problem | answer | status |
|---|---|---|
| 2 | 703 classes; 649 of them also with the loose bases touching | exact |
| 3 | every count allowed by the rows occurs; some pairs of minima exclude each other | exact, three pairs undecided |
| 4 | the cuts never raise the start of E | exact |
| 5 | empty on lines 33 and 41 at E = 27 | exact, follows from 4 |
| 37 | the colouring part of the filter is right at every size | by hand, and own enumeration through 8 |

Problems 1 to 5 are about twelve bases on 29 rays, which
[087f](../math-model/path-frames/087f-thirteen-bases-on-twenty-nine.md) has excluded
since. What may still be of use is the method, and that **graph conditions alone did not
close either line**.

## A. The two hard lines

**2.** An ordinary ray meets at most one ray of a loose basis, and the ordinary neighbours
of one loose basis are never mates. With four more rules of this kind 703 classes are left
up to symmetry. All can be completed under the tests of problem 1 if the loose bases do not
touch. If they touch, 54 cannot: 53 by hand, one by a solver. There are uncolourable
ray-critical graphs in which the loose rays meet no ordinary ray, and others with eight
such pairs.

**3.** On line 33 the start is E = 27, not 26. Write m for the number of extra neighbours.

* m = 0 at both ordinary rays 0 and 1 is impossible.
* m = 0 at ray 0 forces m = 2 at all three bow-tie centres.
* Two bow-tie centres cannot both have m = 1, and rays 3 and 5 not both m = 2.

*A faster encoding.* The sets that meet every basis exactly once do not depend on the extra
pairs. Line 33 has 7,875 of them, and uncolourable means that each contains an extra pair.
One clause per set replaces the refinement loop: seconds instead of more than 400.

**4, 5.** On all 31 lines a graph with the start value satisfies every cut inequality. On
lines 33 and 41 at least ten pairs cross each cut anyway, so equality nine does not occur.
Ray-criticality is not needed for the nine. **The stronger test is the first half of the
argument:** every union of bases on at most sixteen rays must be properly three-colourable.
It refutes four of the ten uncolourable critical graphs we tried, which the count does not.

## H. The component filter

**37.** Whether a colouring of the outside extends depends only on the boundary bits, and
relaxing the equalities only weakens each test. Uncovered outside vertices change nothing.
Our own enumeration agrees line by line on all components with at most eight vertices. We
did not repeat the run at fourteen or audit the geometric lemmas.

One case is missing in [072g](../math-model/rigid-pieces/072g-twelve-unknown-rays.md) §2:
two marks can have the same contact, and then
[051c](../math-model/connectivity/051c-sharp-two-zeros.md) does not apply. The rejection
is still right, by [057zzg](../math-model/large-stars/057zzg-always-assign-zero-on-23.md).

## Corrections

No result changes.

| text | what is wrong or missing |
|---|---|
| [101zi](../math-model/azimuth-order/101zi-seven-at-an-external-pole.md) §2, d = 0 | "all counts are even" fails when there are opposite groups; repaired in `ExternalSeven` |
| [064zzd](../math-model/island-skeleton/064zzd-no-path-using-the-same-interior.md) §1, T > u | P g² ≤ Z − 1 is false in general; u P g ≤ Z − 1 is enough and true |
| [096c](../math-model/two-misses/096c-a-bound-on-shared-rays.md) | a witness can need six shared rays, not five; the theorem is right |
| [094](../math-model/loose-thirteen/094-two-loose-bases-at-thirteen.md) | part 2 uses part 1, because its run assumes fewer than three loose bases |
| [087f](../math-model/path-frames/087f-thirteen-bases-on-twenty-nine.md) | "every ray once or twice" is 056ag, not 056ay |

Still open from the forty: 8, 9, 12, 13, 17 to 20, 22 to 30, 32 and 38.
