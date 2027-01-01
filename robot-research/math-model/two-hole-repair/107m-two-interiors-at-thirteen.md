# Two interiors among seven choices at thirteen bases

Use all perpendicularities and all geometric bases on distinct
real rays in dimension three. Flat means that no ray occurs in
more than two bases. Given seven independent choices S meeting
all bases except F, call a choice an interior if it has no zero
coordinate in F.

**Theorem, computer-assisted.** Suppose the system is flat and
uncolourable.

* Through order thirty, S contains at least one interior.
* At order 29 with thirteen bases covering every ray, S contains
  **at least two interiors**. This includes systems with a full
  basis, meaning three twice-used rays in one basis.

In the second case S consists of five ordinary choices (used
twice) and two private choices (used once). The theorem forces
at least one of the axes of F to have just one blocker in S.

## 1. No interiors

Pass to a ray-critical subset. It retains F by uncolourability
and at least six members of S by
[064zzh](../island-skeleton/064zzh-six-for-one-miss.md).
Six alone are impossible by
[097b](../six-choices/097b-six-blockers-through-thirty.md).
So all seven remain. Use 26 ≤ N ≤ 30 and T ≥ 12 as in 097b,
with T ≤ 15 since seven choices meet T−1 bases.

Run [107j](107j-seven-at-thirteen.md) with arbitrary order in
this range. With q the number of old pairs, p the number of
interiors occurring twice, and n the total number of interiors,

    n = 2(T−1−q)−p,      N = n+10+q,      p+q = 2T+8−N.

Thus p ≤ 12. Use the same sixteen possible pairs and their
same symmetries, giving 8,906 lists through size twelve,
including the empty list. Interior multiplicity stays at most
two and n ≤ 20. Use the same degree, contact and sign checks
as 107j. At T = 12,13 add the two-selection and private-ray
checks of [092c](../eight-off/092c-extra-pairs-through-twenty-nine.md).
At twelve forbid extra pairs of ordinary rays by
[066k](../flat-cycles/066k-no-ordinary-extra-through-thirty.md).

| T | Assignments | Records | Nodes | Branch rows | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 12 | 584,999 | 139,513 | 23,611,078 | 15,418,004 | 0 |
| 13 | 1,423,507 | 535,092 | 93,285,276 | 59,744,218 | 0 |
| 14 | 1,729,502 | 720,418 | 30,509,975 | 18,816,581 | 0 |
| 15 | 881,756 | 307,362 | 2,023,669 | 1,177,893 | 0 |

## 2. One interior

Assume now N = 29 with thirteen bases covering all rays.
Criticality follows by [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
Suppose there are six blockers and one interior D among S.
Use [097d §§1–3](../six-choices/097d-two-interiors-through-thirteen.md)
with six blockers instead of five.

Make D positive. For each of the three coordinate planes at
least one positive blocker has a side, since otherwise the
closed positive octant restricted to rays nonzero on the
corresponding axis would colour the system. Assign the other
three blockers arbitrary labels and signs. Require multiplicity
one or two for each of the seven choices with sum twelve. Allow
an old pair at each blocker, at most one per plane. A side at D
of a given plane uses either the perpendicular mate of a positive
blocker in an old pair, or a fresh normal. The second option for
a private D contradicts §1 by replacing D with that normal. As
in 097d enumerate the omitted octants of triples at D and impose
its missing-sign test. Retaining a negative blocker occurring
in no side in this test only loosens it.

Identify pairs of interior slots of equal octant as in 097d,
including its checks for distances between bases. For q old
pairs and f fresh normals at D, require exactly

    n = 29−9−q−f

interiors including D, with n ≥ 15. Use the sole-blocker and
contact tests at thirteen bases from 097d. Exclude all six
blocker contacts with D. The two runs are as follows.

* **Without a full basis.** By
  [094g](../loose-thirteen/094g-no-extra-ordinary-pair.md) the
  graph joining bases that share an ordinary ray has exactly
  three odd components. The five ordinary choices form a
  matching with three unmatched bases. These comprise F and
  the two bases hit by private choices. Each odd component
  therefore contains just one unmatched basis. In particular
  each neighbour of F is hit by an ordinary choice. Its
  remaining slot besides that choice and the shared axis must
  be private since the basis is not full. Hence q ≤ 2, only
  ordinary blockers have old pairs, and none of their mates
  can be linked to D by a side. These are the only component
  restrictions in this run. Extra pairs between ordinary
  rays need not be explicitly forbidden.
* **With a full basis.** Use all the old-pair and link options
  of 097d. Require at most two isolated bases and at least two
  pendant neighbours at every full basis, with no neighbouring
  full bases by [094e](../loose-thirteen/094e-two-pendant-neighbours.md).
  With z(x) the number of ordinary mates of an ordinary ray x,
  require at least two extra neighbours at z(x) = 0 as in
  094g §1. Allow extra pairs xy of ordinary rays only when
  z(x),z(y) ≤ 2 and z(x)+z(y) ≤ 3 by
  [094f](../loose-thirteen/094f-shared-mates-at-an-extra-pair.md).

| Full basis | Forms | Generator visits | Before filters | Records | Nodes | Branch rows | Unresolved |
|---|---:|---:|---:|---:|---:|---:|---:|
| Absent | 2,089 | 6,315,060 | 4,486,591 | 1,050,942 | 139,048,558 | 89,539,240 | 0 |
| Present | 5,755 | 7,196,163 | 5,154,033 | 407,191 | 30,181,231 | 19,644,067 | 0 |

In both sections no live graph reached the interval test.

## 3. Replay

Use Bash, Python 3 and a C++20 compiler with the undefined
behaviour sanitizer and assertions enabled. The
[driver](seven_cases.py) prepares the above versions of the
097b and 097d programs and the contact solvers.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/seven.XXXXXXXX")
python3 -B seven_cases.py "$w"
for t in {12..15}
do
    "$w/zero/gen" "$t" stream < "$w/zero/words" | "$w/zero/run$t"
done
for d in paths full
do
    python3 -B "$w/$d/forms.py" 13 | "$w/$d/gen" stream | "$w/$d/run13"
done
~~~
