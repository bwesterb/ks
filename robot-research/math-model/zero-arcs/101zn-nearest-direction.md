# Only the descending sides get full weight

**Theorem, using the table of [101zm](101zm-clip-the-activated-gaps.md).**
Let X be an external direction in a real uncolourable family
and suppose exactly six triples are untouched, meaning they
avoid X⊥. As in 101zm call rays in X⊥ horizontal and all
other rays active. Orient the active rays toward X. Write
c(y) = (X·y)² on unit representatives.

* Let d count sides (h,u,v) which descend. This means some
  ray in an untouched triple is perpendicular to the horizontal
  h, has the same directed projection as one of u,v, and
  has strictly greater height c than that option.
* Among these let s count the strong sides. At each option
  x ∈ {u,v}, active neighbours z perpendicular to x must
  give both signs of h·z for the side to be strong.
* Let b count **nondescending** sides at horizontals with
  a perpendicular horizontal also having sides.

Then

    d + s + b ≥ 6.                                                (1)

Thus the extra unit for strength in 101zm must come from
actual descents. The same restriction applies when X is a
member which cannot receive zero and occurs in no required
triple.

Here is a further restriction. Among the b sides count as
ℓ those whose lower option lacks blockers on some flank.
Use either option in a tie. For any nonnegative integers
j ≤ d−s, k ≤ ℓ with j+k ≤ 5,

    4d + 2b − 2j − k ≥ 11.                                      (2)

At equality in (1), if d−s ≤ 3 then ℓ ≤ 1. This follows by
trying j = d−s and k = 2 if possible. Conversely (2) implies
(1) by taking j = d−s when d+s+b ≤ 5.

## 1. Activation without a trigger

In the colouring of 101zm a nondescending side can fail only
if neither of the paired labels is activated by a selected
anchor. The label of the failing side was then chosen by
proximity to the phase. Thus the failure is within 1/4 of
its line, with angles in units of π.

For a fixed row let a,b′ be the angular widths of the two
options. In either direction from the lower option the
failure lies in

    (a,1−b′) ∩ [(0,1/4) ∪ (3/4,1)].

As in 101zm use the empty set if an enlargement hits the
side. Otherwise the length in either direction is

    [min(1/4,1−b′)−a]₊ + [min(1/4,1−a)−b′]₊.

Summed over rows with their weights, this costs at most

    15000233525601 / 4 < C/2,       C = 7502241237718.

Run `python3 -B check_nearest.py` from this directory.
The [checker](check_nearest.py) uses the same table and
integer verification as 101zm. The lower height runs from
zero to 1/2. On each knot interval split wherever either
width passes 1/4 or 3/4. The widths have sum at most one,
so the expression is linear between these points. Check
both ends including one-sided limits at enlargements.
Every possible enlargement threshold is a grid point.

## 2. Simultaneous repairs

Pick j weak descending sides for the repairs of 101zm §2.
Pick k of the indicated ℓ sides, using the lower endpoint
for the repair. On the latter sides the width of the
other endpoint is at least 1/4 in every row, checked at
height 1/2 by monotonicity. Consequently their clipped
intervals lie **entirely in (0,1/4)**, measured from the
repair endpoint.

There are at most five repairs and their conflict graph
is still a forest. For two repairs of the same kind the
reflection comparison of 101zm applies unchanged. For a
mixed pair name the lower-option repair first. In the
notation of that comparison take

    I = (a,1−b′) ∩ [(0,1/4) ∪ (3/4,1)],
    J = (v,1−u) ∩ A,                a ≤ v,   u ≤ b′,

where the second side has widths u,v and A contains
(0,1/4). If x ∈ I and x−f ∈ J for f > 0, then

    0 < x−f < x < 1/4.

Thus both points lie in both clipping sets. The order of
the endpoints again gives x−f ∈ I and x ∈ J. This proves
the required comparison for mixed pairs too.

By the forest argument each picked side costs half its
bound. Consequently

    6L−5P ≤ (d−j/2) C + (b−k/2) C/2.

Since 6L−5P > 2.510 C, multiply by 4/C and use integrality
to obtain (2).
