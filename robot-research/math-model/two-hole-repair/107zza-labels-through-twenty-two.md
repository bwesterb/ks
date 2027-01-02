# A unit choice with three neighbours through 22 available rays

Use ten real bases in dimension three including all
geometric bases on their union. Mark rays with at most four
marks counted per occurrence. On the available rays left
write w for the number of occurrences, d for degree in
the available perpendicularity graph and q for neighbour
weight.

**Theorem, partly computer-assisted.** Suppose no independent
choice of available rays meets nine bases. At **most 22**
available rays imply

    q(v) ≥ 2w(v)+2                   for every available v.

At 23 available rays the same holds except possibly for v
of weight one with two neighbours, one doubled and one of
weight one. In this case the doubled neighbour belongs
to two all-available triples outside the basis of v.

## 1. Reduction

Use [107zx §1](107zx-three-neighbours-at-ten.md). There
are exactly four marks. The only possible exception to the
inequality is w(v) = 1, q(v) = 3 and d(v) equal to two or
three. Delete v and its neighbours, called the labels.
The remaining H gives the available rays of nine bases
with five marks and no independent eight. If d(v) = 2,
one label x is doubled and the other has weight one.
Both cannot have weight one since q(v) = 3.

In that case restore x to H at weight **one**. If it gives
at most one new triangle then every vertex still has
weight at least its triangle count, by restriction at all
old vertices. Total weight is 23, so
[107zu](107zu-eight-at-twenty-three.md) gives an independent
eight. This must use x. Restore its weight two to get nine.
Thus x must give two triangles, proving the description in
the exceptional case.

Through 22 available rays, or at 23 when d(v) = 3, H has
at most nineteen rays. Every case through eighteen and
graph O on nineteen is covered by 107zx. The remaining
possibilities are the weighted configurations A through E
and G of [107zz](107zz-twelve-obstructions.md).

## 2. Checking the exact neighbours

Use the label checks of [107zx §2](107zx-three-neighbours-at-ten.md#2-checking-the-labels).
This time refine the possible masks of old neighbours by
the equations for the coordinates. If a mask contains at
least two vertices, their common normal gives the label.
Require that normal to be external and take **all** its
old neighbours as the mask. This is one exact test modulo
each irreducible factor of 107zz. Masks of size at most
one are retained without this test.

As in 107zx permit at most two edges inside the mask of
a doubled label, one for a unit label, none if the label
already has a perpendicular partner among the labels. These
are the heavy, light and free masks. Every internal edge
needs both endpoints below their allowed triangle count
in H. In fact heavy and light coincide in every row.

| Graph | Independent sevens | Heavy | Free |
|:---|---:|---:|---:|
| A | 146 | 81 | 74 |
| B | 137 | 79 | 72 |
| C | 154 | 82 | 75 |
| D, first factor | 164 | 75 | 68 |
| D, second factor | 164 | 79 | 72 |
| E | 158 | 81 | 74 |
| G | 122 | 71 | 68 |

For every permitted choice of masks we can take an old
seven and the doubled label if present, or an old seven
and two nonperpendicular unit labels otherwise. For the
latter test the three masks are disjoint, and in the
case of a perpendicular pair y,z their masks are free
with no edge between them. The third label then fits
some seven along with y or z. This gives nine in all
cases, proving the bound.

Use Python with SymPy and assertions. Run
`python3 -B three_labels.py` and
`python3 -B label_geometry.py`. The [second script](label_geometry.py)
uses [nineteen_geometry.py](nineteen_geometry.py) to
filter the masks in [three_labels.py](three_labels.py).
