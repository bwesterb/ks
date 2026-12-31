# A single island generates everything

Take a ray-critical uncolourable family X of at most thirty
distinct real rays in dimension three. Impose all perpendicular
pairs and all geometric bases, and let T count the latter. For
a unit pole p take the selection

    S(p) = {x in X with |p·x| > 1/√2}

using unit representatives. A generic pole missing just one
basis belongs to an island. Call the island generating if its
selection recovers every ray of X by iteratively adding rays
with two known perpendicular neighbours.

**Theorem.** For T ≤ 14 there is a generating island. Thus
with the incidences known, **the selected rays alone determine
all coordinates**, and by [064b](064b-the-field-from-an-island.md)

    ℚ((x·y)² for x,y in X) = ℚ((x·y)² for x,y in S(p)).

There is no extra square root in this statement. The result
concerns every placement and does not assume rigidity. The
existence argument is a short spherical average once we have
the computer-assisted [064e](064e-only-two-exceptions.md).

More precisely, there are many different generating selections.
Areas below are strict lower bounds under uniform spherical
probability, given in **millionths**. The counts in the last
column apply separately to every prescribed ray.

| T | Generating area | Generating islands | Different failures | Generating islands omitting any one ray |
|---:|---:|---:|---:|---:|
| 12 | 451697 | 23 | 4 | 8 |
| 13 | 359829 | 18 | 3 | 5 |
| 14 | 256067 | 13 | 3 | 2 |

In particular one can **meet any two prescribed frames** on
a generating pole, even for external axes. At T = 12 one can
meet three. Also at T = 12 there are two disjoint generating
selections, from perpendicular poles. Their missed bases need
not be prescribed. The range starts at twelve by
[056x](../base-types/056x-twelve-through-thirty.md).

## 1. The short average

Put c = 1/√2, δ = 3c−2. Each individual basis misses with
probability δ, since its three selected events are disjoint
and each has probability 1−c. Every pole misses at least one.
Thus the one-failure area is at least 2−Tδ.

If a one-failure selection does not generate, 064e shows
that the failed basis is loose, meaning all three rays are
private, and has two rays of degree three. Each of these has
a single extra neighbour, which must be selected. Otherwise
that axis itself could be selected to repair the failure.

In coordinates of the failed basis, a neighbour of axis 1 has
form (0,a,b), with both a and b nonzero. Its selection requires
a p₂ and b p₃ to have the same sign since each |pᵢ| ≤ c.
The two fixed neighbours therefore prescribe all coordinate
signs up to global reversal. This confines **all** nongenerating
islands with this failure to the **same one of four equal
sectors** of the failure region. Together their area is at
most δ/4.

Distinct loose bases use disjoint rays. There can be at most
nine, since ten would exhaust thirty rays and leave no others
for another basis. Therefore the generating area is at least

    2 − (14+9/4)δ > 0.0285.

This already proves existence without any of the refined
area estimates below.

## 2. Counting loose bases without assuming flatness

Let L be their number and k = T−L. We show

    L ≤ 6, 5, 4           for T = 12, 13, 14 respectively.        (1)

Make a graph on the k nonloose bases. For each ray in r ≥ 2
bases, take **any tree** on those r vertices. The union is
simple and has

    w = Σ(r−1) = 3T−|X|

edges since every ray is covered.

Every such graph has girth at least five. On a triangle or
square, label each edge by the ray shared by its endpoints.
A cycle of just one label is excluded by the tree. A repeated
label at opposite edges of a square would put all four bases
through that ray, making all labels equal. Collapse consecutive
runs of each label to a single step between the first and last
bases. Two steps are impossible since two bases cannot share
two rays. Three steps would give three distinct mutually
perpendicular shared rays and all three bases would coincide.
Four give a square of rays.

For degrees dᵢ in the graph the two-step count at any vertex
bounds the sum of its neighbours' degrees by k−1. Summing
and applying Cauchy gives

    (2w)² ≤ k Σ dᵢ² ≤ k²(k−1).

With w ≥ 6,9,12 this forces k ≥ 6,8,9 respectively.


It remains to exclude k = 9 and w = 12. Every tree choice
then gives minimum degree at least two, since eight vertices
cannot carry eleven edges. The local two-step bound now
gives maximum degree at most four. At a vertex of degree
four all its neighbours would have degree two, reaching four
different vertices outside the closed neighbourhood. The
remaining four vertices span at most three edges, so at most
4+4+3 = 11 edges in all. Hence every tree choice is subcubic.

If a ray occurs at least three times, consider any one of
its bases. By making the base a leaf in the chosen tree, it
must have at least one incident edge from a different ray.
By making it the centre of a star it can have at most one,
and the ray must occur exactly three times. This holds for
all three bases. Removing them now deletes exactly five
edges, leaving seven on six vertices, impossible. The graph
must therefore come from a flat family. The geometric bound
of [022](../loose/022-flat-realizations.md) at w = 12
requires at least ten nonloose bases, proving (1).

## 3. Areas and prescriptions

Let F = 0.020529465, the strict upper bound for a single
island from [038](../islands/038-sharp-island-area.md).
In fact all islands with one fixed triple of blockers have
combined area at most F, by the same slice argument. As in
§1 two fixed blockers prescribe a sector.

At twelve and thirteen bases every failure of reconstruction
requires three fixed blockers by 064e. At fourteen the possible
attached pentagon gives an axis with extra neighbours beyond
its blocker, but there are still two fixed blockers. In each
slice where a coordinate with a fixed blocker is largest the
area is at most F/3 as in 038. For the third coordinate we
can use the full third of a sector, of area δ/12. Thus an
upper bound U on the total area of nongenerating islands is

    T = 12       6F,
    T = 13       5F,
    T = 14       4(2F/3+δ/12).

Subtract U from the one-failure lower bounds 0.574874,
0.462477, 0.351253 of [039b](../islands/039b-more-bases.md).
This gives the area column. Divide by F for the number of
islands and by δ for the number of different failed bases.
These count distinct selections. Every unselected ray has a
selected neighbour by 064, so the positive cap inequalities
alone describe the island. With consistent signs their
intersection is connected by normalized line segments, as in
[038b](../islands/038b-touching-islands.md). The
generating area also exceeds 2δ in each row and 3δ in the
first. Hence one can avoid the union of the failure regions
of any two frames, or three at twelve bases. For an external
frame we only assert that the same cap selects one of its
axes.

For a prescribed unit ray x use density

    3(1−(x·p)²)/2.

This averages the quadratic densities of
[039e](../islands/039e-every-direction.md) for two
perpendicular directions in x⊥. Every basis still has failure
probability δ and x is selected with probability 1−5c/4.
The density is at most 3/2. Thus the uniform area of
generating islands omitting x is at least

    (2/3)(2−Tδ−(1−5c/4)) − U.

For the three rows these exceed 0.16218, 0.10183 and
0.02841. Divide by F to obtain the last column. For an
external x the assertion counts islands containing a pole
with this omission.

Finally, at T = 12, [039g](../islands/039g-two-perpendicular-poles.md)
gives probability greater than 0.260440 that two perpendicular
random poles each miss just one basis. The probability that
both are generating is therefore greater than

    0.260440 − 2(6F) > 0.01408.

Their selections are disjoint by the sum of squared overlaps.
Thus each of two disjoint open-cap selections separately
determines all coordinates and generates the full field of
squared cosines.
