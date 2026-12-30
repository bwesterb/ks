# A base as a coordinate frame, and the forest it leaves

**Theorem.** Fix any base B of a finite ray-critical KS system in
dimension three. Keep the three axes of B and the rays with all
three coordinates nonzero. Call the latter *interior*. Every other
ray can be reconstructed as a common perpendicular of two kept
rays. Moreover, join two interior rays whenever they form a base with
a discarded ray, labelling the edge by the index of the coordinate
plane containing that discarded ray. The labelled graph is a **forest**.
One root per tree determines every interior ray, given the labels.
These conclusions hold over both ℝ and ℂ.

Here ray-critical means that deleting any ray, with its incident
constraints, permits a colouring. Take all orthogonal pairs and all
bases. Every minimum KS set satisfies these assumptions. One may
also add missing geometric constraints to a listed system of minimum
order, since a smaller uncolourable subsystem would still contradict
minimality of the order.

[033b](033b-few-starting-rays.md) combines this construction with
averaging over directions. For the flat cases with 11 through 13
bases it suffices to start with the axes and **nine further rays on
29 rays, ten on 30**. The count concerns geometric generators. It
does not measure the time needed to find the appropriate reconstruction
instructions.

## Getting rid of the planes

A ray in no base can be set to zero. A ray of degree two on a
base can be restored after its deletion, choosing it exactly when
neither neighbour was chosen. Thus every ray has at least three
neighbours. Use B = {e₀,e₁,e₂} as the coordinate axes and let Hᵢ
be the plane perpendicular to eᵢ. A non-axis ray h in Hᵢ has
precisely two nonzero coordinates.

Among the three planes its only possible neighbours are eᵢ and
the single perpendicular to h within Hᵢ. Indeed a non-axis ray
in another plane has exactly one common nonzero coordinate with h.
So h must have an interior neighbour x. Then h is the **unique**
common perpendicular of x and eᵢ. Write this direction as hᵢ(x).
There are at most three such candidates per interior ray, no
matter how many rays were discarded.

Let R be the set of interior rays, r its size. For x among the
axes let k(x) be the number of bases through x and m(x) its
number of neighbours outside those bases. Its degree is
2k(x) + m(x), since a pair belongs to at most one base. The
non-axis plane rays have disjoint plane memberships. Consequently

    r = n − 3 − Σ_{x in B} (2k(x) − 2 + m(x)).

The bases disjoint from B are precisely the interior triples and
the bases with two interior rays and a single non-axis plane ray.
Two orthogonal non-axis plane rays would have to belong to the
same plane and would complete to its axis. Call a base with two
interior rays a *side base*. Counting all bases except those
meeting B leaves

    b = T − 1 − Σ_{x in B} (k(x) − 1)

bases. On R we remember the b triples or labelled pairs.

## The flip and its descent

For an interior unit ray u = (a,b,c) in a side base labelled 0,
the other interior ray is determined. Its phase or sign can be
chosen so that an unnormalised representative is

    u′ = (a − 1/conjugate(a), b, c).

Indeed u′ lies in the span of u and e₀ and is perpendicular to u.
Equivalently it is the common perpendicular of u and h₀(u).
The formulas at 1 and 2 follow by permutation. These are involutions
on rays. In particular two edges at a vertex cannot have the same
label. A pair of interior rays cannot have two labels either, since
its unique completion would be an axis.

For a unit representative put P(u) = |abc| > 0. For a flip at
coordinate i, let p = |uᵢ|². The changed coordinate is multiplied
by −(1−p)/p and the squared norm becomes (1−p)/p. On normalising,

    P(next)/P(u) = √(p/(1−p)).

On a cycle take a vertex with **smallest** P. The two edges out of
it would each require a coordinate of squared modulus at least 1/2.
They use different coordinates, and the third one is nonzero. This
contradicts unit norm, including the case of ties.

Thus the side graph is a forest. In a tree one can start anywhere
and propagate all its rays. Each step computes hᵢ(u) and then
the common perpendicular of u and hᵢ(u). An isolated vertex
counts as one tree. If s of the b bases are side bases, the
number of trees is exactly r−s.

## Connection with the Markov equation

For a unit representative define (X,Y,Z) = (|a|,|b|,|c|)/P(u).
Then

    X² + Y² + Z² = XYZ.

The change at coordinate 0 is exactly X ↦ YZ − X, leaving Y and Z
fixed. This follows by substituting the preceding normalisation
formula. One is exchanging the roots of a quadratic. After dividing
all three variables by three this is the usual Vieta move for
the Markov equation. See [Conrad, Proofs by Descent, §4](https://kconrad.math.uconn.edu/ross2007/descent.pdf#page=7)
for the classical arithmetic setting. Here the coordinates can be
arbitrary positive reals. At a repeated root the absolute values
do not change, but a relative sign flips. The preceding proof
works directly on rays, including that case.

## Exact colouring test on the retained rays

For each i, group the interior rays x by the value of hᵢ(x).
Remember the classes whose plane ray h actually occurs. Distinct
classes in the same plane are mates if their plane rays are
perpendicular. Mates are a partial matching. Within a class remember
all the side edges using its h. Also retain the full orthogonality
graph and all triples on R.

Choose one axis eⱼ. A subset S of R extends to a colouring with this
axis chosen if and only if the following tests pass.

1. S is independent and hits every interior triple.
2. In each class mark h as forced zero if the class meets S. Mark h
   as forced one if a side edge in the class misses S. No class can
   have both marks.
3. In Hⱼ no class is forced one. In either other plane no two mates
   are both forced one or both forced zero.

Indeed the marks are necessary. Conversely assign zero throughout Hⱼ.
In each other plane choose exactly one ray of each mate pair respecting
the marks, and choose a ray without a mate just when forced one. The
first mark prevents all conflicts with S. The second enforces every
unmet side edge. The mate pairs are exactly the bases through an
axis other than the frame itself. There are no conflicts left between
planes. This proves sufficiency.

In particular it is unnecessary to branch on each plane ray separately.
A search can also temporarily include every candidate hᵢ(x). This
gives a necessary test for uncolourability, since a colouring of the
enlargement restricts to the system. For exact order or equivalence
one must keep the actual membership data.

## Saving one starting ray per base

Peel any of the b residual bases having a ray that currently occurs
just once. Erase that ray and base, recording the position. For a
triple, recover the erased ray from its two mates in reverse order.
For a pair, use its edge label and the other endpoint. If stuck, one
may ignore one residual base without erasing a ray and try again.
This only concerns construction. The ignored constraint still has to
hold when testing the system.

If h bases have been ignored, the number of interior starting rays is

    r − b + h = n − 2 − T − D(B) + h,
    D(B) = Σ_{x in B} (m(x) + k(x) − 1).

Thus a frame that has many extra contacts or shared axes is useful.
This identity holds for any chosen erasure sequence. No count of
independent equations or generic degrees of freedom is being assumed.
The remaining rays are obtained explicitly by common perpendiculars.
The list of bases and the neighbours of the axes suffice to specify
all the steps reconstructing interior rays. For a discarded plane ray
not yet constructed, specify one incident interior ray as in the
first section, or enumerate the at most 3r possible plane rays and
select the ones present. No extra pair between two interior rays is
needed for reconstruction. The colouring test still uses all
orthogonalities.
