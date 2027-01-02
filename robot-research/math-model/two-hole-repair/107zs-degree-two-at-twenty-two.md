# Degree two at weight twenty-two on nineteen rays

Take nineteen distinct real rays in dimension three with
all perpendicularities. Give three rays weight two and
all others weight one. Thus W = 22. Assume each weight w
is at least the number τ of geometric bases through that
ray. Let α denote maximum independent weight.

**Theorem, computer-assisted.** Suppose α ≤ 7. Every
vertex has degree at least three, with one exception.
If there is a vertex v of smaller degree, it has exactly
two neighbours, making a basis with v. All three have
weight one. Deleting that basis leaves the 16-ray
exception of [073e](../three-colours/073e-nineteen-weighted-rays.md)
with the three coordinate axes doubled.

The exceptional construction is genuine. Adjoin a disjoint
generic basis to those weighted sixteen rays. It increases
α from six to seven.

**Consequence.** In any failure of the five-mark repair
at nine geometric bases, with nineteen available rays
of weights one and two, **every available ray has at least
three available neighbours**. Indeed with five marks the
weight is 22 and every neighbour-weight sum q(v) must
satisfy q(v) ≥ 2w(v)+1 by
[090g §3](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md#3-necessary-neighbours-in-a-failure).
In the exception above q(v) = 2. With fewer marks
[107zg](107zg-four-marks-repair.md) suffices.

## 1. Removing one copy at three vertices

If v has at most one neighbour, lower its weight and its
neighbour's weight if present, each by one. At least twenty
units remain, giving an independent seven by
[107zr](107zr-weight-twenty-three.md). Restoring weights
adds at least one unit if any lowered vertex is used.
Otherwise adjoin v. Both yield weight eight.

If v of degree two is doubled, its non-neighbours other
than itself have total weight at least sixteen. The
restriction still satisfies w ≥ τ. By 073e it has an
independent six, which suffices with v.

Thus v has weight one and two neighbours y,z. Lower one
copy each at v,y,z. The new family H has weight nineteen
and maximum independent weight at most six by the first
argument. Write N for its support size and b for the
number of y,z originally doubled. Then N = 16+b.

If b = 0, H is exactly the weighted 16-ray exception of
073e. If y,z are perpendicular we have the case in the
theorem. Otherwise both have independent neighbourhoods
in H. Indeed each perpendicular pair in H has a covered
endpoint already saturated, by the description in 073e.
By 107zr the two external rays fit together with an
independent six, impossible.

At b > 0, perpendicular y,z would again preserve w ≥ τ
throughout H, since their basis with v is deleted. This
contradicts 073e at N = 17 or 18. Hence y,z are compatible.
The only possible failures of w ≥ τ on H are at y,z
themselves when still present. In particular

    τ ≤ 2,      #{i : τ(i) > w(i)} ≤ N−16.

We show this still leaves no possibility after the
restoration.

## 2. A degree bound in the smaller family

Use one property of the **unweighted** sixteen-ray
exception Y of
[073d](../three-colours/073d-six-among-sixteen.md).
For every external ray t and every ray h of Y
nonorthogonal to t, there is an independent five in Y
including h and compatible with t. Try the 59 possible
neighbour masks with pairwise disjoint neighbourhoods in Y,
as in 073e §5. For each mask and each h outside it, at
least one of the 66 independent fives contains h and
avoids the mask.

Consequently any collection of seventeen copies admits an
independent six. Indeed if the first sixteen fail they form
Y. A new copy of an old ray works since that ray belongs
to an independent five. A new ray works by the preceding
property. This also follows from 073d for the first sixteen
when they already suffice.

Take any H with 17 or 18 rays as in §1. A vertex of weight
two must have neighbour weight at least five. Otherwise
its non-neighbours other than itself have weight at least
thirteen, giving an independent five there by 073d. Thus
each doubled vertex has degree at least three.

If a unit-weight vertex p has at most one neighbour, lower
one copy at p and at every neighbour as in §1. Seventeen
copies remain or more, contradicting α(H) ≤ 6. At degree
two there would remain sixteen copies with no independent
six, exactly the unweighted Y. Each of its three axes belongs
to two bases.

* At N = 17 both neighbours of p must have been doubled to
  leave sixteen different rays. Both must be axes of Y,
  since at most one unit-weight vertex can be in two
  bases. Their unique common normal is already in Y.
* At N = 18 precisely one neighbour h of p was doubled.
  It must be an axis of Y by the bound of two on the
  number of unit-weight vertices in two bases. The other
  neighbour t is external to Y. It cannot be perpendicular
  to h, since p,h,t would be a third basis through h.
  The property above gives five choices in Y including h
  and compatible with t. Doubling h and adjoining t gives
  seven in H.

This proves minimum degree three on H.

## 3. Checking H and putting v back

Use the enumeration of 073e §3 with maximum weight two,
total weight nineteen and support size 17 or 18. Again
choose a doubled X of degree d, and remove X and its d
neighbours. The n remaining vertices have minimum degree
at least two and total weight at most twelve by §2.
There are a ≤ 2 pairs among the neighbours of X. Since
n ≥ 2(d−a) and n+d ≤ 17 we have d ≤ 7 and 9 ≤ n ≤ 12.

The new rule is to bound τ by two everywhere, allowing
at most N−16 vertices in two bases at weight one.
Require minimum degree three and neighbour weight ≥ 2w+1
as in §2. Apply the signs and intervals of 073e, including
the tests on the n remaining vertices before extension.

| N | Full graphs | Signs pass | Intervals pass |
|---:|---:|---:|---:|
| 17 | 13,027 | 952 | 0 |
| 18 | 128,027 | 8,932 | 41 |

At N = 18 both y,z remain as unit-weight rays. Try all
pairs of such rays that are nonorthogonal, have no common
neighbour in H, and include every unit-weight ray in two
bases. There are 45 trials in all. Double y,z and add v
adjacent to just y,z. **Every trial admits independent
weight eight**, completing the proof without deciding
which graphs represent actual H.

## 4. Replay

Use [weight22_degree.py](weight22_degree.py), Python 3.10
or later with assertions, C++20 and nauty geng on PATH.
The driver modifies [nineteen.cpp](../three-colours/nineteen.cpp).
The generator supplies 26,673 inputs.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/w22-degree.XXXXXXXX")
python3 -B weight22_degree.py
python3 -B weight22_degree.py --solver "$w/solve.cpp"
c++ -O3 -march=native -std=c++20 -I.. "$w/solve.cpp" -o "$w/solve"
for n in 9 10 11 12
do
    geng -qfd2 "$n"
done | "$w/solve" > "$w/log"
python3 -B weight22_degree.py --restore "$w/log"
~~~
