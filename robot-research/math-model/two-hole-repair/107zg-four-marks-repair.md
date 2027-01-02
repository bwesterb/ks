# Four arbitrary marks leave a repair through nine bases

Take nine distinct real bases in dimension three including
all geometric bases on their union. Mark rays with at most
**four marks**, counting one per occurrence.

**Theorem, computer-assisted.** An independent choice of
unmarked rays meets at least **eight** of the nine bases.

No bound on support size or multiplicities is needed. The
number four is sharp by
[090e](../matching-cuts/090e-five-marks-fail-at-nine.md),
even for marks caused by two compatible choices in a covered
flat family on 29 rays. With at most eight bases,
[090d](../matching-cuts/090d-five-blocked-slots.md)
allows five marks.

Consequently any fixed independent selection S leaving nine
bases unhit extends to meet all but at most one if it marks
at most four slots there. Here a slot is marked if its ray is
perpendicular to a choice in S. The result applies since no
geometric basis on the union of the unhit bases contains a
choice. For example, with thirteen geometric bases take any
two compatible ordinary rays x,y. If k(x) counts bases missing
x with a member perpendicular to x, and r is the multiplicity
of the common perpendicular of x,y, or zero when absent,
**failure to extend requires k(x)+k(y) ≥ 5+r**.

## 1. Only four pairs remain

If a basis contains two or more marks, omit it. There are at
most two marks on the remaining eight bases. Prescribe a
common perpendicular to them at one and use
[027c](../zero-arcs/027c-nine-required.md), including the
external-ray version. With three or fewer marks omit any
basis with a mark, or any basis if there are none. Again
at most two marks remain.

Thus four lists have size two and five size three. The
unmarked rays have total weight 23, counting occurrences.
By [107zf §4](107zf-all-failures-through-eighteen.md)
at least twenty distinct unmarked rays are needed for
failure. So there are at most three occurrences beyond
the first at each ray, **summed over all rays**.

For each available v write w(v) for its weight and q(v)
for the sum of weights at all its available perpendicular
neighbours. In any failure

    q(v) ≥ 2w(v)+2.

Indeed select v and remove the bases containing it. The
number of marks remaining after marking all neighbours is

    4 + q(v) − 2w(v).

The two other slots of each removed basis either already
contributed to the four marks or were counted in q(v).
The remaining bases contain all bases on their union since
no removed basis can occur without v. With at most five
marks, 090d would finish the repair.

## 2. Finite check

Use [vacancies.py](../matching-cuts/vacancies.py) and
[vacancies.cpp](../matching-cuts/vacancies.cpp) as in
[090g](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md).
Keep list lengths 2,2,2,2,3,3,3,3,3 and 20 to 23 available
rays. The only change to the inequalities in the solver
is increasing the lower bound on q(v) by one. For each
collection of rays occupying disjoint sets of lists and
hitting eight or more lists, require a contact unless
the clause is subsumed as in 090g. Forbid unlisted triangles
and four-cycles.

| Available rays | Systems | Selection clauses | Signs | Intervals |
|---:|---:|---:|---:|---:|
| 20 | 66 | 142,731 | 0 | 0 |
| 21 | 16 | 64,546 | 0 | 0 |
| 22 | 3 | 22,788 | 0 | 0 |
| 23 | 1 | 14,256 | 21 | 0 |

All systems returned status 20. The last two columns, which
count geometry cuts, may vary with solver order. In this run
the only sign cuts were on the single diagram with all lists
disjoint.

Use [four_marks.py](four_marks.py) here, with P as in 090g.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/four-marks.XXXXXXXX")
python3 -B four_marks.py --solver "$w/check.cpp"
c++ -O3 -march=native -std=c++20 -I.. -I"$P/include" \
    "$w/check.cpp" "$P/lib/libcadical.a" -o "$w/check"
python3 -B four_marks.py | "$w/check" > "$w/log"
python3 -B four_marks.py --check "$w/log"
~~~
