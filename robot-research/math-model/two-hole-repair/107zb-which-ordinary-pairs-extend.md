# Which ordinary pairs extend at twenty-nine?

Take all thirteen geometric bases and all perpendicularities
of a covered flat system on 29 distinct real rays in dimension
three. Thus every ray occurs once or twice. Call the latter
ordinary. Choose two nonorthogonal ordinary rays. They hit
four bases. In the nine remaining bases mark the rays
perpendicular to one or both choices. Count one mark per
occurrence.

**Theorem, computer-assisted.** If the family is uncolourable,
**every such pair leaving at most five marks** extends to an
independent selection meeting twelve of the thirteen bases.
There is at least one such pair by
[107v](107v-five-marks-at-twenty-nine.md).

This includes the 45 remaining incidence patterns containing
a full basis, a basis of three ordinary rays. The uncolourability
assumption matters. On pattern 360 the explicit example in
[107za](107za-yu-oh-and-a-pentagon.md) has a pair passing the
mark test that reaches only eleven. Its eighteen available
rays give the unique exception in the following lemma.

## 1. Four repeated rays in nine lists

Take nine real bases including all geometric bases on their
union. Mark rays with at most five marks counted as above.
The available list at a basis consists of its unmarked rays.
Assume

* each available ray occurs once or twice,
* exactly four of them occur twice, and
* two twice-used rays can be perpendicular only in a common list.

**Lemma.** An independent choice of available rays meets
at least eight of the nine bases unless there are five marks
and the available lists and contacts are exactly those of
107za §1 up to isomorphism. In that case the maximum is
seven and the available rays are rigid with squared-cosine
field ℚ(√6).

An empty list is harmless by
[090g §2](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md).
First suppose there are five marks, hence 22 slots on
eighteen available rays. Join lists at repeated rays. If
there is no degree-three vertex use 090g. Otherwise the
four edges form a forest since the graph is simple of girth
at least five. There is a unique degree-three vertex.
Its component has three arms of lengths 1,1,1 plus a separate
edge, or arms of lengths 1,1,2. Other vertices are isolated.
The finite check in §3 gives exactly the exception stated.

With fewer marks, pad to five by marking any available rays
of weight one. There are enough since just eight slots belong
to doubled rays. Every padding of a failure still fails.
In the exception all five lists containing repeated rays
have size three. They must therefore already have size
three before padding, and contain seven weight-one rays.
Include one of those in the padding. This rules out the
exception too.

## 2. Applying the lemma

Suppose first we have any uncolourable family through
thirty rays with thirteen geometric bases. If two independent
choices hit four of them and the remaining nine satisfy
the hypotheses of the lemma, the choices extend to twelve.
Indeed no basis hit by the choices can occur on the union of
the remaining nine. The exceptional lists with their contacts
and two actual choices imply a colouring by 107za §§3–4.

Return to the 29-ray theorem. By
[094h](../loose-thirteen/094h-all-ordinary-pairs.md) each
perpendicular pair of ordinary rays lies in a common basis.
Write ζ for the number of ordinary neighbours of the two
choices, counting common neighbours only once. By 107v §1
we have ζ ≤ 5, and exactly 8−ζ available rays occur twice.
Any two of these that are perpendicular must still occur
together, since neither appears in the four hit bases.

* For ζ ≤ 3 use [107x §2](107x-five-duplicated-rays.md).
* For ζ = 4 use the lemma and the preceding paragraph.
* For ζ = 5 use [107z §1](107z-three-repeated-rays.md).

The resulting one-miss choice contains the prescribed pair.
This gives no bound on its size beyond the immediate count
from the bases still to hit.

## 3. Finite check

Tag each vertex by a list length between one and three,
at least its degree, with sum 22. Order the equal-length
arms by their tags, the separate edge by endpoint tags
and the isolated vertices by size. As in
[107x §1](107x-five-duplicated-rays.md), each edge gives a
repeated ray. Fill other slots with distinct new rays.

Use [the checker](../matching-cuts/vacancies.cpp) of
090g §§3–4. In a first pass allowing extra contacts between
two repeated rays, 100 systems closed outright. Rerun the
other two, numbered 45 and 67 in the generator output, with
these extra contacts forbidden. The replay below uses the
latter restriction throughout.

Whenever a Boolean counterexample passes the sign and
interval tests, record its incidence masks and adjacency
masks, then forbid the conjunction of its positive extra
contacts. Thus every real failure has to **contain** a
recorded labelled diagram, up to the symmetries of 090g.

| Arms | Systems | Selection clauses | Recorded diagrams |
|:---|---:|---:|---:|
| 1,1,1 | 49 | 28,368 | 0 |
| 1,1,2 | 53 | 30,269 | 1 |
| Total | 102 | 58,637 | 1 |

All systems returned status 20 after these cuts. The sole
record has the exact list and contact masks of
[six_obstruction.py](six_obstruction.py). By 107za §2,
even prescribing just its positive contacts forces a placement
with exactly those contacts. This accounts for supersets
removed by the cut. In particular no numerical tolerance
enters the identification of the exception.

From this directory use [four_repeats.py](four_repeats.py)
with the CaDiCaL prefix P of 090g.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/four-repeated.XXXXXXXX")
python3 -B four_repeats.py --solver "$w/check.cpp"
c++ -O3 -march=native -std=c++20 -I.. -I"$P/include" \
    "$w/check.cpp" "$P/lib/libcadical.a" -o "$w/check"
python3 -B four_repeats.py | "$w/check" > "$w/log" 2> "$w/left"
python3 -B four_repeats.py --check "$w/log" "$w/left"
python3 -B six_obstruction.py
~~~
