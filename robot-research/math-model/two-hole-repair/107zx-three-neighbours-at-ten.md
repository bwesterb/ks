# A unit choice with three neighbours at ten lists

Use ten distinct real bases in dimension three including
all geometric bases on their union. Mark rays with at most
four marks, counting one mark per occurrence. List the
unmarked rays in each basis and call them available. Give
each available ray weight w equal to the number of lists
containing it. Write q for the total weight of its available
perpendicular neighbours.

**Theorem, partly computer-assisted.** Suppose no independent
choice of available rays meets nine bases. If there are at
most **21 available rays**, then

    q(v) ≥ 2w(v)+2            for every available v.

Thus at that support size a single ray giving at most one
additional mark, after counting the bases it hits, always
leads to a repair. This can involve changing the first
choice. Without the support bound the same inequality
already holds for all repeated rays by
[107zw](107zw-five-external-rays.md).

The new ingredient concerns each weighted support of
[107zf](107zf-all-failures-through-eighteen.md), and also
the one from [090h](../matching-cuts/090h-three-repeats-fail-on-thirty.md).
If choosing v of weight one and q(v) = 3 would leave one
of those six weighted obstructions, we can still meet nine
bases using other choices.

## 1. Reduction to the local question

Three marks suffice for a repair by
[107zh](107zh-averaging-in-layers.md). Thus take exactly
four, giving total weight 26. The weights on available
rays dominate their geometric basis counts since every
all-available basis is listed. By 107zw the only case to
exclude is w(v) = 1 and q(v) = 3. If v has only one
neighbour, lower one unit at each of the two vertices.
The remaining 24 units admit an independent eight by
the ordinary 45° cap. Restore the weights or adjoin v,
obtaining nine.

Call the two or three available neighbours of v labels.
Select v, remove its basis and mark all label occurrences
in the remaining nine bases. The still available rays H
are the old support without v and the labels. They have
unchanged weights, now totalling 22. In fact no still
available ray could occur in the basis removed. There
are five marks, and all bases on the remaining union are
among these nine since none can contain v.

We cannot find independent weight eight in H since v
could be added. If there were at most 21 available rays
originally, H has at most 18. Hence its weighted graph
is one of the five in 107zf. We check all five below,
including the case of two stars. We include 090h as a
sixth case for use at larger support size.

## 2. Checking the labels

Record each label x by the mask of its neighbours in H.
As in 107zw the masks of distinct labels are disjoint by
uniqueness of the common normal v. Within any mask the
old neighbourhoods must be disjoint as well, since x is
external. For each mask count the edges inside it. These
are disjoint, and each requires a geometric basis through
x. Neither endpoint of such an edge may already be in as
many bases in H as its weight.

Call a mask **heavy** if it satisfies these conditions with
at most two internal edges. A **light** mask is heavy and
has at most one internal edge. A **free** mask has none.

1. With two labels, one is doubled. Check that every heavy
   mask leaves an independent seven in H disjoint from it.
   Thus we take this seven and the doubled label.
2. With three labels, all have weight one. If they are
   independent, try every triple of disjoint light masks.
   Some independent seven in H avoids at least two of
   the masks. Take it and those two labels.
3. Otherwise let y,z be the two perpendicular labels.
   They already lie in a basis with v. Both masks are free,
   and no edge between them is possible by absence of
   squares. Take any disjoint light mask for the remaining
   label x. We seek an independent seven avoiding the mask
   at x and at least one of the two others.

| H | Old sevens | Heavy | Light | Free | Extra tests in case 3 |
|:---|---:|---:|---:|---:|---:|
| Two stars | 54 | 41 | 41 | 38 | 0 |
| First pentagon | 47 | 61 | 60 | 45 | 2 |
| Second pentagon | 45 | 45 | 45 | 37 | 6 |
| Yu–Oh and a pentagon | 84 | 69 | 69 | 54 | 0 |
| Threefold ray | 74 | 72 | 72 | 56 | 0 |
| Nineteen rays of 090h | 134 | 110 | 110 | 88 | 0 |

Only the last column requires geometry beyond the weighted
graphs. Those eight trials would require the neighbours
of x to include one of these triples, in the coordinates
of [project_pair.py](project_pair.py).

    First pentagon       0,8,11     2,10,11
    Second pentagon      2,4,8      2,4,9

Each triple is linearly independent. Indeed the metric
inner product of the common normal of the first two with
the third, in the representatives used there, is −7 on
both first triples and respectively 8+5t, 13+8t on the
other two, where t²+t = 1.

Run `python3 -B three_labels.py`. The [checker](three_labels.py)
uses weight-seven independent sets as bit positions. For
each mask record the sevens it meets. In case 2 intersect
the three sets in pairs and take the union. In case 3
take the set for x together with the intersection for y,z.
A missing bit is the required seven.
