# How many disjoint rings survive the shortest-turn rule?

In Conway–Kochen 31 and Peres 33 there are **four pairwise disjoint
simple closed paths in frame space**, each cycling the axes using
only shortest turns, for **every** resolution of the 45° ties.
They do not even cross at isolated points. The four paths together
cost strictly more than 720° and we can get them using at most
seven turns per path.

Among rings with distinct pivots, four is also the maximum possible
number using disjoint pivot sets, even allowing crossings. In the
[cubic 39](../base-types/056c-a-rigid-cubic-example.md) example
this latter maximum is five.

These are results for three examples. The general
[two-ring theorem](060f-two-disjoint-rings.md) allows two turns
per ring to use the longer arc. These calculations are one reason
to investigate a stronger theorem with no exceptions.

## 1. Two ways to count disjointness

Use the frame graph and slot convention of [060](060-frame-rings.md).
Use simple rings with **distinct original pivot rays** within each
ring. Also require consecutive changes of pivot to occur at distinct
frames. Do not prescribe the length of the ring. At each tied link
a single matching is used, reversed when traversing the link in the
opposite direction.

First require only disjoint sets of pivots between rings. This
already implies disjoint sets of frames at which the pivot changes.
The following maxima are for **each** tie assignment except where
a split is indicated.

| System | Assignments | Up to five turns | Up to six | Up to seven | Any length |
|---|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | 8 | 3 | 3 | 4 | 4 |
| Peres 33 | 512 | 3 | 3 | 4 | 4 |
| Cubic 39 | 64 | 4 | 4 once, 5 otherwise | 5 | 5 |

For the last column a short cutoff suffices. If k+1 rings are
disjoint and at most k−1 can be pentagons, the shortest k use at
least 5(k−1)+6 pivots. To refute k+1 rings we need test only up
through length n−5(k−1)−6. These cutoffs are 10, 12 and 13 for
k equal to 4, 4 and 5 respectively. We allow all chords of the
pivot polygon consistent with distinct frames, including a chord
between vertices four steps apart.

Now require disjoint pivots and also **no point in common in
continuous frame space**. Up to seven turns a simple ring with
distinct pivots is automatically a simple closed path. Indeed a
chord gives a repeated frame or a four-cycle. Distinct pivot
circles can intersect only at their frame of perpendicularity.
For Conway–Kochen and Peres the first three columns are unchanged,
hence also the optimum without a length restriction.

For cubic 39 the distinction matters. Up to five turns, three
point-disjoint paths are possible in 56 of 64 assignments, and four
are never possible. Up to six turns there are three in every case
and four in 56 cases. Up to seven turns the maximum is four in
every case. We leave open the effect of longer arcs of the polygon
in this last point-disjoint problem, always keeping the turns short.

## 2. Detecting a crossing exactly

At a pivot v with previous and next rays a,b let φ be an oriented
angle from a to b around v in its perpendicular plane. The frame
circle reduces angles modulo 90°. The two matchings A and B have
opposite directions around that circle. The sign of the A turn
is the sign of

    sin(2φ),   hence of   det(v,a,b) (a·b).

Changing the representative of v reverses all signs together.
There is no zero here since the two frames differ. A is shorter
when cos(2φ)>0 and B when cos(2φ)<0.

Every possible meeting point with another path is at the frame of
v and another original ray c perpendicular to it. Include the two
endpoints. For other frames through v, the frame of c lies on the
chosen arc exactly when its shortest turn from the starting frame
has the same sign and is strictly shorter. To compare lengths,
compare cos²(2φ), which strictly decreases with distance on
[0°,45°]. Only signs of polynomials in the given coordinates are
needed, with positive squared norms cleared.

## 3. Reproduction

Run `python3 -B disjoint.py` here with assertions enabled.
The [checker](disjoint.py) uses the exact arithmetic of
[060c](060c-cycling-pentagons.md). It generates polygons up to
cyclic shift and reversal. It skips any consecutive triple of
pivots forming a basis, since this would use a frame twice.
Nonconsecutive edges are disjoint and cannot use the same frame.

For each polygon multiply the permutations A or B from 060c,
keeping the choices with no fixed slot. Store a bit set of the tie
assignments on which each pivot set works, taking a union over all
orders on that set. For the continuous test include all the frames
met by the arcs as well as the pivots in the key.

To pack, take keys in increasing order of pivot count, intersecting
their allowed assignments and retaining only disjoint keys at each
step. If r keys are still needed and the next would use more than
a fraction 1/r of the remaining pivots, stop that branch. The
unions of the resulting assignment sets give the counts above.
