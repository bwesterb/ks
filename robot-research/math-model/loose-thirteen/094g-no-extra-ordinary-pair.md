# All shared perpendicularities come from the paths and cycle

**Theorem, computer-assisted.** Use 29 distinct real rays in
dimension three with all perpendicularities and all thirteen
geometric bases. Suppose that every ray occurs once or twice
and no basis consists entirely of twice-used rays. If the
family is uncolourable, **two twice-used rays are perpendicular
exactly when they belong to a common basis**.

Consequently there remain **15 of the 29 incidence patterns**
with no full basis. Each survivor has exactly three
components of odd order. This is a restriction on the
graph *before* searching for any extra pairs. It also removes
all extra pairs between ordinary rays on those fifteen patterns.

## 1. Choose one maximal pair

Call the twice-used rays ordinary and the rest private. At an
ordinary x let z(x) count its ordinary mates in the two bases.
By hypothesis this is 0, 1 or 2, one or zero at each basis.
An extra pair lies outside a common basis.

Suppose there is an extra pair between ordinary rays. Maximise
the smaller of their z counts, then the larger. If both are two
use [094d](094d-internal-rays.md). Otherwise the possible maxima,
in descending order with the smaller digit first, are

    12, 11, 02, 01, 00.

Break ties by maximising k(x)+k(y), where k at a ray counts
the bases outside its own that contain a neighbour. It is
the sum of r−1 over mates plus the sum of r over extra
neighbours, with r the multiplicity. Indeed a basis off a
ray can contain only one neighbour of the ray.

Use the frame with axes x,y and their missing common normal.
The four old bases and the nine remaining ones are as in
[094f](094f-shared-mates-at-an-extra-pair.md). Because there is no
full basis, a digit two now always means **one ordinary mate
in each old pair**. For i = 1,2 let sᵢ count the sides in
the plane perpendicular to axis i. In this frame

    k(x) = 2+s₁,     k(y) = 2+s₂.

For example, the two old bases on y are touched by y. All
other bases touching the perpendicular plane of x, apart from
its own, are sides in that plane. Both s counts are positive.
A positive z already supplies a side. For z = 0 there must
be a further extra neighbour besides the other axis. Otherwise
delete the axis and its four private mates and colour the rest
with the other axis zero by
[093](../forced-one/093-two-wings-at-twenty-four.md). Choosing the
deleted axis restores both bases.

## 2. Finite check

Use [ranked.py](ranked.py), based on the [094f generator](inside.py)
and [092c solver](../eight-off/residual.py). The frame generator
retains no full basis and at most two isolated bases by
[094](094-two-loose-bases-at-thirteen.md). The search tests the
extra pairs as in 094d with the following additions.

* For any other extra ordinary pair disallow a larger type.
  At equal type impose k sum at most 4+s₁+s₂. At smaller type
  use the ordinary bound 9 as before. The program stores types
  by three times the smaller digit plus the larger. At an end
  whose k increases, lower the other end's cap accordingly.
* On the last four rows also require every ordinary ray with
  z = 0 to have at least two extra neighbours. This follows by
  the deletion just used, for any choice of the sole extra
  neighbour. For each matching of six ordinary rays require a
  clash by [097h](../six-choices/097h-five-at-twenty-nine.md).
  The large first row was checked without these two extra tests.

The k sum at the chosen pair is fixed before deciding any further
contacts. At other pairs the search uses only lower bounds on k
including reserved extra neighbours. No canonical choice between
tied maximisers is needed. The input into each row is independent
of the rows below it.

| Type | Words | Visits | Records | Nodes | Branch rows |
|---:|---:|---:|---:|---:|---:|
| 12 | 88 | 15,135,032 | 4,635,056 | 954,482,131 | 634,317,810 |
| 11 | 152 | 79,627,292 | 14,773,789 | 435,499,207 | 298,361,629 |
| 02 | 94 | 35,538,880 | 6,549,688 | 45,736,560 | 27,763,342 |
| 01 | 280 | 258,359,416 | 25,504,614 | 79,510,989 | 45,340,018 |
| 00 | 148 | 143,851,670 | 6,311,734 | 6,795,499 | 2,335,542 |

The 57,774,881 records gave 1,522,024,386 nodes. No interval
tests and no unresolved cases remained. From this directory use
Python assertions, a C++20 compiler and a shell with pipefail.

~~~sh
set -eo pipefail
export TMPDIR="$HOME/tmp"
w="$TMPDIR/ks-094g"
python3 -B ranked.py build "$w"
for k in 12 11 02 01 00
do
    t=small
    if [ "$k" = 12 ]; then t=large; fi
    python3 -B ranked.py "$k" | "$w/$t/gen" 22029 stream | "$w/$t/run13"
done
~~~

One can partition the words arbitrarily, keeping the image rows
of each word attached. The four smaller searches used 337 such
batches. I checked the input words with multiplicities against
the unsplit lists. The replay makes explicit by an assertion
that neither of the first two planes misses all nine bases.
This means a branch for nine untouched bases in the original
type 12 solver was unreachable.

## 3. What disappears

Every matching in the graph of bases now gives an independent
set of rays. A matching of six is excluded by 097h. Run
`python3 -B ../six-choices/clauses.py` and take the rows labelled
`path`. In the numbering of [flat13](../flat-data/flat13.txt)
the following fourteen patterns therefore disappear entirely.

    90 150 152 223 303 308 310 311 312 314 316 317 318 326

The remaining fifteen have three odd components and matching
number five. Indeed by [094c](094c-three-paths-and-a-cycle.md)
there are three paths and at most one cycle. Each component
can miss just one vertex if odd or none if even. A diagram on
thirteen vertices with at most four components and no matching
of six consequently has exactly three odd components.

This result makes no assertion about extra pairs when there
is a full basis, a ray in at least three bases or a ray outside
every basis.
