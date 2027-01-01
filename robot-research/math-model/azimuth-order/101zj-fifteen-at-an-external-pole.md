# Fifteen bases at an external pole

**Theorem, computer-assisted.** Let at most thirty distinct
real rays in dimension three form a ray-critical KS family.
Use all geometric bases and perpendicularities. If there are
at least fifteen bases, **every external direction X has at
least seven untouched bases**. These are bases with no ray
in X⊥. Equivalently a plane whose normal is absent meets
at most T−7 of the T bases.

The [hand bound](101zi-seven-at-an-external-pole.md) already
gives this at T ≥ 16 without criticality. To handle T = 15
we use a short rule for scheduling quadrant crossings. Just
**one integer modulo four per untouched basis** determines
the quadrants of all its rays when their order of crossing
is known. The update rule in §3 also works at an internal
pole, where a group can be larger. Here we start the sweep
at an anchor repeated in a group of weight two.

## 1. Counting the horizontal groups

Suppose T = 15. By [057zh](057zh-six-untouched-through-thirty.md)
and 101zi we need only consider exactly six untouched bases R,
at N = 29 or 30 rays, with at least one repeated anchor. Recall
the notation of 101zi. Horizontals are rays in X⊥. A side is a
basis (h,u,v) with h horizontal and u,v active, meaning outside
X⊥. There are nine sides. Their eighteen active options are
distinct. Every ray belongs to a basis by criticality.

Call the rays in R anchors. Form a group at each horizontal,
merging the groups at two perpendicular horizontals. Count
the anchor occurrences among their active neighbours, including
those perpendicular to a horizontal without belonging to one
of its sides. Such an anchor will be called an extra anchor.
Every group has weight at most two, and each remaining anchor
forms a group by itself. A horizontal is called a label of its
group. Count

* e extra anchors,
* p anchors repeated in R, each occurring twice,
* d occurrences in weight-one groups and in adjacent pairs.
  An adjacent pair has one occurrence at each of two labels.

If r₁ counts singleton anchors without a horizontal neighbour,
and group i has hᵢ labels and gᵢ occurrences, 101zi gives

    4 ≤ d ≤ r₁ + Σ_{i with labels} (2hᵢ−gᵢ) = 2(N−27−e).

Thus e ≤ 1 and d ≤ 6. At a paired group, the only way its
contribution to the middle expression can equal its contribution
to d is an adjacent pair. Every other paired group costs at
least two units of slack, and a paired group with no occurrence
costs four. At an unpaired label without extra anchors there
are no extra neighbours at all. By
[046f §1](../winner-backup/046f-both-mates-and-high-rays.md)
it belongs to at least two sides and has at least two shared
mates. Thus it has two different singleton anchors in its sides.

Here are all types with labels. The anchor counts in the third
column concern distinct rays. In the last column subtract the
number of distinct anchors on sides from the number of labels.

| Type | Labels | Anchors | Difference |
|:---|---:|:---|---:|
| U | 1 | two singleton options | −1 |
| P | 2 | one singleton option per label | 0 |
| EXTRA | 1 | a singleton extra | 1 |
| EXTRA_REPEAT | 1 | a repeated extra | 1 |
| EXTRA_MATE | 1 | a singleton extra and a singleton option | 0 |
| SINGLE | 2 | one singleton option | 1 |
| REPEAT | 2 | one repeated option | 1 |
| SAME | 2 | two singleton options at one label | 0 |
| CROSS | 2 | a singleton extra and a singleton option at different labels | 1 |

Through N = 29 only U and P occur. At N = 30 **at most
one group** outside U and P occurs. Indeed one extra anchor
uses the entire slack budget, as does a paired group which
is not adjacent. If there are h labels in total and u
distinct anchors on sides,

    N = 18 + h + (18−p) − u.

Thus the number of U groups is 36−N−p plus the difference
at the exceptional group if present. There are at most three
P groups by d ≤ 6. There must be at least three labels by
[057zk](../large-stars/057zk-two-large-stars.md), since two
cannot carry nine bases. Each carries one to four sides by
[030e](../active-extension/030e-nineteen-companions.md)
and [091m](../cubic-zero/091m-forced-zero-through-twenty-three.md).

## 2. Incidences

Use [external_frames.py](external_frames.py). On the six
vertices R take a simple graph with p edges, one per repeated
anchor. Its degree is at most three, its girth at least five
and 1 ≤ p ≤ 6 by 101zi §4. Keep a least graph under all
permutations. For each group record its type, anchor locations
in R, numbers of sides per label, and whether two options at
one label occur together in the same side. Fill all remaining
slots with distinct private rays. The group data determine
the incidence list up to relabelling. The two labels of a
P group can be exchanged. With exactly one exceptional group,
put it last and give its first label the distinguished role
in the table, using the extra anchor first when present.

Two distinct anchors at one label cannot occur in the same R
basis or in adjacent R bases. Their common perpendicular is the
label, so cannot be a third slot of R or the shared slot between
the bases. When in the same side, these anchors cannot even
occur at distance two in R. The two intervening shared slots
would close a four-cycle. Two anchors on paired labels cannot
belong to one R basis, since perpendicular projections with
nonzero vertical components exclude perpendicularity.

Order the groups by their recorded data in table order,
sorting the two locations when interchangeable. Keep a
lexicographically least list under the graph symmetries.
A prefix with smaller image after reordering can be dropped.
Appending and sorting more rows in the image cannot increase
its first entries. Apply the four-cycle test and require no
extra edge to be in a triangle. At the end every possible
edge on a horizontal is already fixed.

## 3. Scheduling the crossings

Orient active rays toward X and project onto X⊥. Perturb
the directions by group as in 101zi §2 to give the groups
distinct residues modulo 90°. Preserve all strict signs of
dot products and oriented areas of pairs of projections.
Take four generic open quadrants numbered modulo four in
positive order. Each untouched basis B omits exactly one
quadrant m(B), since the three slots have pairwise separations
greater than 90° on the shorter path. Every quadrant is missed
by at least one of the six bases, by the colouring of 101zi §2.

Turn the quadrant boundaries in the positive direction by
90°. Every group crosses once. For each basis, **its next
crossing must be in quadrant m(B)+1**, with m(B) read
immediately before crossing. Indeed a ray moves back one
quadrant and must enter the empty one. Two slots of B cannot
cross together. Their angular separation is strictly greater
than 90°, and antipodal projections would give a horizontal
third member. Thus at a crossing, simultaneously for each
basis with an occurrence in that group,

    record quadrant m(B)+1 for this occurrence,
    increment m(B) modulo four.

In the first instruction record the quadrant immediately
*before* crossing. It is also that ray's quadrant at the
start of the sweep.

Begin just before one repeated anchor crosses, naming its
receiving quadrant zero. Both its bases must miss zero. After
their move zero must still be missed. Hence of the other four
bases one misses each quadrant. Try the 24 possibilities.
Now take the other groups in all orders. Require a repeated
anchor to have equal quadrants in both occurrences. For two
anchors in the same side require opposite quadrants. For two
distinct anchors at the same label allow equal or opposite
quadrants. At paired labels require adjacent quadrants. At
each step keep at least one omission of each quadrant. Free
singleton anchors in the same basis without horizontal
neighbours are interchangeable, so take these in index order.

Use [external_orders.hpp](external_orders.hpp). With g groups
numbered in crossing order starting at zero, represent each
projected direction by

    g × initial quadrant + group index   modulo 4g.

This representation gives all comparisons with integer numbers
of quarter turns. For each horizontal use a direction one
quarter turn after its first assigned anchor. A label with
no anchor is perpendicular to its paired label. At each side
the two options are opposite. If neither is an anchor, they
are interchangeable private slots and can take either order.

## 4. Checking the perpendicular pairs

Use the contact search in
[101m §5](../frame-quartics/101m-four-independent-high-rays.md#5-searching-for-the-other-edges)
on all fifteen bases. At the root require the fixed edges
and forbid every additional edge at a horizontal. Use the
degree and basis tests of that section. Reserve at least
one extra edge at every private ray and every shared ray
with at most one shared mate as in §1. Branch on these
requirements or on the independent selections that need a
further edge in an uncolourable completion.

For each schedule use [external_paths.hpp](external_paths.hpp).
With active representatives oriented as before, projected
separation at most 90° implies positive dot product.
For a pair involving a horizontal the projected dot product
itself gives the sign. Use the signs from the schedule. A
tie before perturbation causes no difficulty. For active
pairs a projected right angle already gives a positive dot
product. For pairs involving a horizontal every perpendicularity
is fixed and the two projections belong to the same group.

For a three-edge walk a,x,y,b without immediate reversal and
with x,y active, use

    a·b = det(a,x,y) det(x,y,b)

for unit representatives. Since x·X > 0 and a,y lie in x⊥,
the first determinant has sign opposite to that of the oriented
area of the projections of a,y on X⊥. Indeed a × y is a nonzero
multiple of x. The second determinant similarly uses the
projections of x,b. Both signs are therefore fixed, even under
the small perturbation. Compare the resulting product with all
other signs for the same endpoints. Returns must give a positive
product. Make these comparisons at each insertion and when
filtering prospective edges.

No branch passed all insertion and reservation tests while
blocking every independent selection. Thus no schedule yielded
an uncolourable completion.

## 5. Replay

Use Bash, Python 3.10 or later and a C++20 compiler with
assertions enabled from this directory. The [build script](build_external.py)
reuses the search of 101m with the new signs and reservations.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/external.XXXXXXXX")
python3 -B build_external.py "$w"
for n in 29 30
do
    python3 -B external_frames.py "$n" | "$w/external_edges"
done
~~~

| N | Incidence lists | Schedules | Roots after signs | Search nodes | Branching nodes | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|
| 29 | 40,483 | 81,836 | 18,890 | 26,704 | 7,728 | 0 |
| 30 | 864,685 | 3,872,270 | 1,151,908 | 2,046,434 | 860,922 | 0 |

Schedules count completed orders at incidence lists passing
the initial degree and basis tests.
