# A projection test for repairing every basis missed at a ray

Take distinct real rays in dimension three, requiring every
perpendicular pair and a list of orthogonal bases. A selection
S is independent and misses at least one basis. Suppose x
lies in **every** missed basis. In particular S may be any
colouring after deleting x, or x may be any one of the three
axes of the sole missed basis.

Insert x, drop the blockers C = S ∩ x⊥ and retain T = S ∖ C.
We ask for a colouring keeping x and T. This is one particular
repair. Further changes to T can give more possibilities.

**Hand theorem.** Failure is equivalent to a single path from
a retained ray s to a retained ray t, possibly the same ray.
Every step uses a newly missed basis. When C can be oriented
with all mutual products positive, the path can use each such
basis at most once. In particular this holds on every island.
There is an exact signed equation for its ends,

    (s·x)(x·t) + (s·z₁)(z₁·z₂) ⋯ (zₖ·t) = 0,                 (1)

where zᵢ is the unit normal to x and the dropped blocker of
the ith step. A path of length one gives a right angle on
the sphere among three selected rays. Section 3 gives a
quantitative bound for a longer path with equal ends.

This combines the single-blocker equation of
[064](../island-skeleton/064-one-failure-generators.md), the
two-blocker calculation of
[064k](../island-skeleton/064k-signs-after-any-deletion.md)
and the projection arguments of
[056ah](../base-types/056ah-one-full-triple.md) and
[note 3](../../for-math-model/003-third-batch.md).

## 1. The path

The bases left to hit have the form (y,P,Q) with y in C
and x absent. Their two options P,Q are nonorthogonal to x.
They form **disjoint pairs**. Indeed their plane contains x
and one option and determines the other option and y.

A path consists of k ≥ 1 such ordered pairs (Pᵢ,Qᵢ), with

    s ⟂ Q₁,      Pᵢ ⟂ Qᵢ₊₁  for i < k,       Pₖ ⟂ t,

where s,t belong to T. Each link forces the selection Pᵢ
by blocking Qᵢ. Thus any path certifies failure.

Conversely, start with T and repeatedly reach P whenever
a reached ray blocks its mate Q. If two reached options
conflict, concatenate their two reaching paths by running
the second path backwards with the partners interchanged.
This gives a path as displayed. A conflict with T already
has the required form.

To see that no other failure is possible, orient x as
vertical. Represent a ray u not perpendicular to it by
its slope in the horizontal plane,

    a(u) = u/(x·u) − x,

using unit x. Two such rays are perpendicular precisely
when their slopes have product −1. The partner of an
option of slope a has slope −a/|a|². If no reached rays
conflict, keep them and take the shorter slope in each
still unmet pair. Two slopes of length at most one with
product −1 are opposite units, hence are in the same pair.
A reached ray blocking a new choice would have forced its
partner already. This gives the required colouring.

## 2. Equalities and length

Choose a shortest path. Repeating the same forced option
would permit a shortcut. Consecutive pairs cannot have the
same normal y, since in y⊥ a ray has only one perpendicular
line. A link preserving its own option can just be removed.

For step i put zᵢ = x × yᵢ using unit representatives. A
link orthogonally projects the preceding slope onto the
line of zᵢ. Indeed the scalar projection is prescribed
by perpendicularity to Qᵢ. This gives (1) by requiring
the final slope to have product −1 with a(t). Equivalently,
project s successively onto the planes yᵢ⊥, without
normalising. The result is perpendicular to t. At k = 1,

    s·t = (s·y₁)(y₁·t).

The ends in this case must be distinct since s cannot be
perpendicular to both options. Equation (1) alone need
not give a path. All intermediate projections must give
actual options of the system.

In general a shortest path uses at most twice the number
of pairs. With all yᵢ oriented to have positive mutual
products, every zᵢ·zᵢ₊₁ is positive. The signed scalar
coefficients of the projections keep their sign. Thus a
return to a pair could not force its opposite option either.

Consequently on an island with failed basis F and all
geometric bases used, the three shortest lengths satisfy

    k₁+k₂+k₃ ≤ number of bases disjoint from F.

Indeed a contributing basis has just one plane ray in
coordinates of F, namely yᵢ, and two interiors, by 064 §1.
It contributes at only one axis. Through order thirty we
also have kᵢ ≤ T₀−6−r(xᵢ) by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md),
where T₀ counts geometric bases and r counts multiplicity.

## 3. When the path comes back to the same selection

Let S be selected by the open 45° caps of a unit pole p,
with exactly one missed basis F. Set u = |p·x|. Then
0 < u < 1/√2. In x⊥ the unit blockers oriented towards p
are within angle

    β = acos(1/√(2−2u²)) < π/4

of the projected pole. Use the same orientation for the
retained rays. If s = t in (1), put h = |s·x| and let δ
be the angle between the first and last blockers. Then

    0 < δ < 2β,
    h²/(1−h²) ≤ sin²(δ/2) cos(δ/(k−1))^(k−1).                (2)

In fact the two end projections of s onto z₁ and zₖ
must have opposite signs in (1). Its horizontal component
has positive product with all the yᵢ. Thus its direction
is **strictly between** the first and last yᵢ. This also
makes s interior to F. Indeed the blockers of x are
strictly inside the positive quadrant in the other two
coordinates, after reflecting the axes to make p positive.
A zero or opposite sign in those coordinates could not
beat 1/√2.

Let the horizontal direction split δ into a and δ−a.
The magnitudes at the ends multiply to

    (1−h²) sin a sin(δ−a) ≤ (1−h²) sin²(δ/2).

The sum of the unsigned angles of the intervening steps
is at least δ. Concavity of log cos gives (2). In particular

* For k = 2 one has h² ≤ **1/9**, since
  sin²(δ/2) cos δ ≤ 1/8.
* At every k one has h² < (1−2u²)/(3−4u²) ≤ 1/3 by
  dropping the cosine factor. At the strongest axis of F,
  u² ≥ 1/3, hence h² < **1/5**.

One fixed retained ray therefore cannot serve as both ends
at all three axes. For two distinct ends and a useful
angle bound without a cap see note 3 above.

## 4. How often one step works

Run the [path checker](repair_lengths.cpp) from this directory.

    c++ -std=c++20 -O3 repair_lengths.cpp -o /tmp/repairs
    xz -dc ../valuations/real46.g6.xz | /tmp/repairs

On the 21,153 graphs of [069e](../valuations/069e-finiteness-on-the-controls.md),
choose the failed basis in turn and enumerate the independent
selections hitting all the others. Each selection is counted
once since every ray is covered and no member of the failed
basis is selected. Count one row for each selection. Breadth
first search from the retained rays gives these sorted triples
of shortest lengths.

| Triple | Selections |
|:---:|---:|
| 111 | 3,464,826 |
| 112 | 23,199 |
| 113 | 372 |
| 114 | 15 |
| 122 | 94 |
| 123 | 4 |
| Total | 3,488,510 |

In particular **one axis always has a one-step obstruction in
this sample**, and the longest shortest path uses four pairs.
This extends [note 12 §C](../../for-math-model/012-sixteen-of-the-forty.md).
The table tests graphs and does not certify their real placements.

The pattern fails in general. [075b](075b-arbitrarily-long-repairs.md)
gives ray-critical real examples in which **all three lengths
are arbitrarily large**, even on an open island.
