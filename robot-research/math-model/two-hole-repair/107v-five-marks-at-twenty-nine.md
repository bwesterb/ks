# Two ordinary choices leaving at most five marks

Use 29 distinct real rays in dimension three with all
perpendicularities and exactly thirteen geometric bases. Suppose
every ray is ordinary (in two bases) or private (in one).
A full basis contains three ordinary rays.

Choose two nonorthogonal ordinary rays x,y. They hit four
bases. On each of the nine others mark the rays perpendicular
to x or y. Count a mark per occurrence, counting the same
slot only once. Write M for this count and ζ for the number
of other ordinary rays perpendicular to x or y.

**Theorem, computer-assisted.** If the family is uncolourable,
there is a choice with **M ≤ 5**. On at least 51 of
the 60 remaining patterns we can require **ζ ≤ 3** as well.
These include **all 15 without a full basis** and 36 of the
45 with a full basis.

After increasing the mark count to five on private rays, the
number of distinct unmarked rays is exactly **14+ζ**. In
particular, with no full basis we can leave at most seventeen
available rays. This links the matching bound to the weighted
nine-basis problem of
[090f](../matching-cuts/090f-smallest-nine-basis-failures.md).
The two choices need not be prescribed.

## 1. Which marks repeat?

By [094h](../loose-thirteen/094h-all-ordinary-pairs.md) there
is no perpendicular pair of ordinary rays outside a common
basis. Thus x,y correspond to any two disjoint edges in the
graph on bases joined at ordinary rays.

Write z(x) for the number of ordinary mates of x in its
two bases. If b indicates the presence of an edge joining
an endpoint of x to one of y, then

    ζ = z(x)+z(y)−b.

An ordinary ray counted by ζ already lies in a hit basis.
If it lies in two, it is the edge indicated by b, unique
since x,y have at most one common perpendicular. Thus **every
marked ordinary ray appears only once** in the nine bases.
Their total contribution to M is ζ−b. Conversely all 8−ζ
other ordinary rays besides x,y occur twice in the nine
bases, both times unmarked. Here there are 39−29 = 10
ordinary rays in total. Hence the number of distinct unmarked
rays is

    27−M−(8−ζ) = 19−M+ζ.

At least 27−M−16 slots are unmarked and private. We may
therefore mark 5−M more such slots to reach five when M ≤ 5.
Any independent repair for the resulting lists also works
for the original nine lists.

In general z(x), z(y) ≤ 3 since full bases are disjoint by
[094e](../loose-thirteen/094e-two-pendant-neighbours.md).
Thus ζ ≤ 5 at M ≤ 5. Indeed b = 1 gives this directly,
while b = 0 gives ζ ≤ M. At ζ = 5 either b = 0 and
the z counts are 2,3 or b = 1 and both are 3. In both
cases **at most one extra perpendicularity** leaves the
chosen pair. If b = 0 then its only possible endpoint
is a private mate of the other choice. This follows by
subtracting the z counts in the formula below.

## 2. Testing the opposite inequality

At any ray v write k(v) for the number of bases omitting v
with a ray perpendicular to v. In particular k(x) equals
z(x) plus the number of extra neighbours at x, all private.
For our two choices

    M = k(x)+k(y)−r,

where r is the multiplicity of their common perpendicular,
or zero if absent. This is [107u §2](107u-matching-two-ordinary-rays.md).
In particular r = 2b unless there is a private common neighbour,
in which case r = 1.

Test for a failure at a specified limit L on ζ. For each
matching of size two with ζ ≤ L require k(x)+k(y) ≥ 6+2b.
When b = 0, raise the lower bound to seven conditional on
a private ray having both neighbours. Test this implication
for each possible common private neighbour, including ones
in a hit basis.

By [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
the upper bound on k is five at ordinary and six at private
rays. At every ordinary ray k ≥ 2 by
[032g §1](../flat-cost/032g-which-pairs-to-try.md).
Indeed each ray deletion costs a basis, so the system
is ray-critical by
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
With z = 1 this forces an extra neighbour. With z = 0 a
sole extra neighbour could be given zero after deleting x
and its four mates, allowing x at one.

A private ray p with h ordinary mates and q extra ordinary
neighbours satisfies h+2q ≤ k(p) ≤ 6. This caps h+q at
3,3,4 for h = 0,1,2. For L ≥ 4 we can lower the caps to
**2,3,3**. Otherwise h+2q = 6, q ≥ 2. Choose two of its
extra ordinary neighbours x,y. They are nonorthogonal since
a triangle would make one of the extra pairs a basis pair.
At an extra pair the sum of the k values is at most nine by
[021](../transversals/021-matching-extra-ends.md). Thus
k(x), k(y) ≤ 3 and z(x), z(y) ≤ 2. We have ζ ≤ 4 and
M ≤ 3+3−1 = 5, contradicting the tested hypothesis.

## 3. Check

Take the 60 patterns in 094h, grouped by the number f of full
bases and maximum matching size ν. Use the whole-pattern solver,
real tests and symmetry breaking of
[097i §2](../six-choices/097i-seven-independent-choices.md)
without its assumption on seven choices. In particular forbid
extra ordinary pairs, require a clash in each exact transversal
and use no obstruction library. All added requirements are
invariant under relabelling a pattern.

In [few_marks.inc](few_marks.inc) use unary counters starting
at the number of ordinary mates, incremented by each extra
ordinary-private pair at both ends. At an ordinary end this
counts k. At a private end it counts h+q. For an increment
literal u, the updated j-th threshold is equivalent to the
old j-th threshold or the conjunction of u and the old
(j−1)-th threshold. Forbid an increment at the cap.
A lower bound R on k(x)+k(y) uses the disjunction

    k(x) ≥ i+1   or   k(y) ≥ R−i

for i = 1 to 5. For a conditional bound, append the negation
of each required contact to every disjunction.

Run L = 8 for all 60 patterns, so every pair is tested. For
L = 3 the table counts only completed checks. The nine lines
in [flat13](../flat-data/flat13.txt) outside that result are
331, 336, 342, 344, 345, 347, 349, 423 and 424. Their
stronger inequality remains open in this check. There are
zero candidates and no capped runs in the reported rows.

| f | ν | All pairs, lines | Conflicts | ζ ≤ 3, lines | Conflicts |
|---:|---:|---:|---:|---:|---:|
| 0 | 5 | 15 | 366,382 | 15 | 368,356 |
| 1 | 4 | 3 | 197,821 | 3 | 213,169 |
| 1 | 5 | 20 | 718,982 | 19 | 522,755 |
| 2 | 4 | 8 | 2,167,274 | 4 | 767,673 |
| 2 | 5 | 10 | 160,875 | 10 | 412,332 |
| 3 | 4 | 4 | 1,677,701 | 0 | – |
| Total | | 60 | 5,289,035 | 51 | 2,284,285 |

From this directory use [few_marks.py](few_marks.py) with
the nauty and CaDiCaL installation prefix used in 032g.
The last two columns before CPU time on each line are the
cap flag and candidate count. The script rejects either
being nonzero.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/five-marks.XXXXXXXX")
python3 -B few_marks.py "$w" --build "$prefix" --limit 8
python3 -B few_marks.py "$w" --limit 3 --only \
    81 83 84 85 87 88 89 91 147 148 149 151 220 221 222 281 282 \
    283 284 302 305 307 309 313 315 325 337 338 350 355 357 360 361 362 \
    365 373 375 376 380 381 382 383 387 397 399 400 404 405 417 419 426
~~~
