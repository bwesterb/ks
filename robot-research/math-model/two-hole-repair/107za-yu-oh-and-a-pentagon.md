# Yu–Oh and a pentagon force √6 at eighteen available rays

There is a sharp limit to extending
[090g](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md)
to allow a full basis. In a covered flat system on 29 distinct
real rays with thirteen geometric bases, **two ordinary choices
can hit four bases and leave five marks and four available
repeated rays, yet reach only eleven bases**. The example has no
perpendicular pair of ordinary rays outside a common basis.
Its incidence pattern is line 360 of
[flat13](../flat-data/flat13.txt).

**Theorem.** The eighteen available rays in this example are
rigid up to isometry and relabelling. They have squared-cosine
field ℚ(√6). Whenever two independent choices hit four of
thirteen geometric bases and give precisely these nine available
lists with the indicated contacts, **the entire system is
colourable through order thirty**. No flatness assumption is
needed for this last claim.

## 1. The weighted obstruction

Number the rays 0 through 17. The lists of available rays,
one per missed basis, are

    0       1 2       3 4       5 6
    9 12 14       7 8 9       10 11 12       13 14 17       15 16 17.

Weight is the number of lists containing a ray. Thus the axes
9,12,14 and the face diagonal 17 have weight two. Take Yu–Oh
in the following labelling, with all perpendicularities.

| Type | Labels and representatives |
|:---|:---|
| Axes | 9 = (1,0,0), 12 = (0,1,0), 14 = (0,0,1) |
| Faces | 7 = (0,1,−1), 8 = (0,1,1), 10 = (1,0,1), 11 = (1,0,−1), 13 = (1,−1,0), 17 = (1,1,0) |
| Bodies | 0 = (1,−1,1), 1 = (1,1,−1), 3 = (1,1,1), 5 = (−1,1,1) |

The other five rays make a pentagon in the order

    2 – 6 – 4 – 15 – 16 – 2.

The contacts from these five into Yu–Oh are

    2 1       6 5       4 3       15 17       16 17.

An independent set has weight at most seven. Indeed its
Yu–Oh part has weight at most six. Five independent rays in
Yu–Oh require the four bodies and an axis, by
[073d §1](../three-colours/073d-six-among-sixteen.md).
They leave only 15 and 16 of the pentagon, a perpendicular
pair. The other way to get weight six inside Yu–Oh is to
choose four rays including an axis and 17. This allows at
most one further face. Thus body 1 or 3 must be taken, since
17 excludes the other two bodies. The pentagon loses 15,16
and at least one of 2,4, again leaving at most one independent
choice. At weight five or less the pentagon adds at most two.
The four bodies, 9 and 15 attain seven.

## 2. Placement

The thirteen Yu–Oh rays are fixed by their contacts by
[073 §3](../three-colours/073-seventeen-to-need-four.md).
Write 15 = (1,−1,t). A zero last coordinate or zero first
coordinate would repeat 13 or 14. The following cross products
are then forced, using labels for the vectors.

    16 = (t,−t,−2)
     2 = 1 × 16 = (−t−2,2−t,−2t)
     4 = 3 × 15 = (t+1,1−t,−2)
     6 = 2 × 4.

The edge between 5 and 6 gives

    0 = 5 · 6 = 2(t²−4t−2).

Both t = 2±√6 realise the indicated graph exactly. They
are interchanged up to relabelling by the isometry
(a,b,c) ↦ (b,a,−c). Exchange the labels in each of

    (1,3), (2,4), (7,10), (8,11), (9,12), (15,16).

Indeed the other root is −2/t, which exchanges the last
pair after the isometry. All squared cosines lie in ℚ(√6)
and the one between 14 and 15 is t²/(2+t²), irrational.

## 3. Recovering two choices and all five marks

For a fixed pair of independent choices, mark a ray exactly
when it is perpendicular to at least one choice. The three
lists of size two force the three marked normals

    18 = 1 × 2,       19 = 3 × 4,       20 = 5 × 6.

One choice x must block two of these, say i,j. Write k for
the third. At the singleton 0 each choice blocks one mate
since neither choice equals 0. Call the mate blocked by x
the ray p, and the other q. This forces

    x = i × j,       p = 0 × x,       q = 0 × p,       y = q × k.

Here 0 denotes the body diagonal. For each of the three
choices of the unordered pair i,j the resulting rays
0 through 20 together with x,p,q,y are distinct. Denote
these 25 rays by W. In W there are just the nine missed
bases. The only neighbours of x and y are respectively

    i,j,p        and        k,q.

In particular x does not block k and the choice of y is
forced. All assertions follow by dot and cross products,
checked in [six_obstruction.py](six_obstruction.py)
using integer arithmetic with t² = 4t+2.

## 4. All completions through thirty

Four further bases must contain one of the two choices.
Each requires a new ray. Call a basis with one mate in W
a completion. Its new ray is the common normal of the choice
and that mate. The other possibility uses two new rays.

The checker verifies the following facts in all three
placements. Adjoin to W all five possible completion rays,
the common normal d = x × y and the two further rays
x × d and y × d. These eight new rays are distinct from
each other and from W. Each completion ray has only its
two defining neighbours. In these 33 rays d has neighbours
x,y,x × d,y × d. The last two have only their two defining
neighbours.

If a new ray occurs twice it must be d. Its two bases already
require three new rays and the other two bases require at
least two more. At order thirty the list is exhausted, with
two completions and several private rays of degree two.

Otherwise four completions use 29 rays. A possible thirtieth
ray is uncovered and can be dropped. With just three
completions the last basis through a choice uses two new
mates, say at x. Neither mate can contact a completion at x.
Within the plane of x the unique perpendicular partner of
that completion is already in W. Each mate can contact at most
one completion at y by uniqueness of the common perpendicular.
So among three completions at least one still has degree two.

In all cases some private ray of degree two can now be deleted,
leaving at most 29 rays and at most twelve geometric bases.
A colouring exists by
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
Restore the deleted ray using its two mates, then any uncovered
ray at zero.

## 5. The sharp example

For x,y both ordinary at order 29, choose two of the three
possible completions at x, and both at y. This gives nine
labelled possibilities across the three pairs i,j. Six have
pattern 360 and three have pattern 406. The latter is excluded
for uncolourable families by
[094h](../loose-thirteen/094h-all-ordinary-pairs.md).
The checker also gives direct colourings at order 29.

For example use i = 18, j = 19, and take x,p,q,y numbered
21,22,23,24 in this order. The remaining four bases are

    19 21 25       21 22 26       20 24 27       23 24 28.

Each last ray completes the preceding pair. A colouring
selects 0,2,7,12,13,15,19,20,26,28. Insisting
on both 21 and 24 leaves exactly the weighted obstruction
in §1. For the arithmetic checks run

    python3 -B six_obstruction.py
