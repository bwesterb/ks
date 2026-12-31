# Three independent neighbours must survive a partial selection

Use distinct real rays in dimension three, with every perpendicular
pair and T listed bases imposed. A selection S is independent if no
two of its rays are perpendicular. A basis is hit if it meets S.
Let r(y) count bases through y, and k(x) count bases missing x that
contain a ray perpendicular to x. Mates are rays in a common listed
basis. A perpendicular pair outside the bases is extra.

**Result.** In an uncolourable family, select independently so as
to leave at most eight bases unhit. The neighbours of S occurring
in those bases must span all three dimensions. In particular every
pair x,y of ordinary rays on opposite sides of an ordinary mate
satisfies **k(x)+k(y) ≥ 5** when T ≤ 12. Ordinary means occurring
in exactly two bases, and opposite sides means that x and y meet
the common mate in different bases.

The deductions here use the computer-assisted
[eight-basis theorem](../zero-arcs/027c-nine-required.md).
They extend the application in
[012](../nine-bases/012-blocked-span.md) to eight residual bases
and the disjoint pieces in
[056w §4](../base-types/056w-twenty-seven-extra-pairs.md) to pieces
sharing rays. Section 3 applies the count to a cycle on 30 rays.

## 1. Count neighbours only where they can still obstruct a colouring

Let R be the union of unhit bases and H the set of members of R
perpendicular to some member of S. If H were planar, prescribe a
normal to its plane at one on the unhit bases, adjoining it if
necessary. By 027c this is possible. Keep only the selected rays
of R. None lies in H, so adjoining S gives a colouring. Thus H
contains three linearly independent rays. At least two members of
S must contribute, since all neighbours of any one ray are planar.

For every y perpendicular to a ray of S write

    d(y) = number of selected rays perpendicular to y,
    c(y) = number of hit bases containing y.

Then we have the exact accounting identity

    Σ_{x∈S} k(x) = |H| + Σ_y (r(y)d(y) − c(y) − [c(y)<r(y)]).     (1)

Indeed a basis missing x has at most one neighbour of x, since
two determine x. Thus y contributes one count for every selected
neighbour and every basis of y, except when the basis contains
that selected neighbour. This removes c(y) counts. The remaining
indicator counts y in H precisely once. All summands on the right
after |H| are nonnegative.

For example, choose two rays x,y perpendicular to z in different
bases of z. They cannot be perpendicular to each other, since then
their common basis with z would be the unique completion of each
pair. If r(x)+r(y) ≥ T−8, the contribution from z alone gives

    k(x)+k(y) ≥ 3 + 2r(z) − 2 − [r(z)>2].                        (2)

The lower bounds are 5, 6, 8, 10 at multiplicities 2, 3, 4, 5.
For any two bases through an ordinary z, if their other four rays
are ordinary and T ≤ 12, at least one of those two bases has
**both** its other rays of k ≥ 3. Otherwise pick one of k ≤ 2
on each side and apply (2).

## 2. A matching in a flat system

Suppose every covered ray is private (r = 1) or ordinary. Form
the graph of bases with one edge for each ordinary ray, joining
its two bases. For any matching M let V be its endpoints. Write b
for the number of edges inside V outside M, and a for the number
of edges from V to its complement. Assume the rays of M are an
independent selection and 2|M| ≥ T−8. Independence holds for
every matching if no extra pair has two ordinary ends.

Each of the b edges contributes two lost counts to (1). Equivalently
the mates of M contribute 2b+a to the sum of k but only a
neighbours to H. Thus, writing m(x) for the extra degree,

    Σ_{x∈M} k(x) ≥ 3 + 2b,          Σ_{x∈M} m(x) ≥ 3 − a.        (3)

The second inequality counts distinct neighbours directly. Every
neighbour in H other than the a crossing rays must arise from an
extra pair. In particular a perfect matching of a union of
components must have **at least three extra pairs to the rest**,
incident to at least two of its selected rays. This also applies
if some extra pairs have two ordinary ends but none between the
selected rays.

If at most four bases are left, at least one has two or more
members in H, by the hand lemma in
[027e §1](../zero-arcs/027e-propagating-margins.md).
In particular, when H has size three in this case, its rays
cannot all be pairwise nonorthogonal.

## 3. Averaging over a six-cycle on 30 rays

Suppose twelve geometric bases cover 30 rays and their graph
consists of a six-cycle and six isolated bases. If uncolourable,
this system is ray-critical, since deleting a ray leaves at most
eleven bases, excluded by
[056x](../base-types/056x-twelve-through-thirty.md).
Label the cycle bases Bᵢ = {xᵢ,xᵢ₊₁,fᵢ}, cyclically modulo six.
The x's are ordinary, the f's private.

Use each cycle basis in turn as coordinate axes. Of the nine bases
disjoint from it, call a basis a side if it has a ray in one of
the three coordinate planes. **Some cycle basis has at least six
sides, hence at most three disjoint bases entirely in the interior
and at most nineteen distinct interior rays.**

Indeed every extra neighbour of xᵢ belongs to an isolated basis.
Every other ray on the cycle is at graph distance at most three
from xᵢ using mate pairs. A new perpendicularity at distance two
would give a second completion of a mate pair, and at distance
three a four-cycle of rays, impossible by uniqueness of the common
perpendicular. Thus the even and odd alternating matchings are
independent. Each leaves six bases, so by (3)

    M = Σ m(xᵢ) ≥ 6,                L = Σ m(fᵢ) ≥ 6,

where the second bound is by criticality. If a private ray has
no extra neighbour, it can always be restored to a colouring
after its deletion.

Each side has exactly one plane ray. Two in different planes
cannot be perpendicular, and two in one plane would put its
axis in the same basis. At Bᵢ the two rays xᵢ₋₁,xᵢ₊₂ supply one
side each. All extra neighbours of the three axes are private.
In particular fᵢ cannot have an extra pair to any x by the same
short-path argument. So the side count is exactly

    sᵢ = 2 + m(xᵢ) + m(xᵢ₊₁) + m(fᵢ).

If every sᵢ ≤ 5, summing gives 2M+L ≤ 18. Hence M = L = 6,
every sᵢ = 5, and m(fᵢ) = 1 for every i. The successive extra
degrees of the x's sum to two and therefore alternate. Each
alternating matching has sum at least three, so all six degrees
are one.

This equality case violates the winner inequality
[046f §1 (1)](../winner-backup/046f-both-mates-and-high-rays.md).
There are at most M+L+15 = 27 extra pairs E, since each pair
of isolated bases admits at most one contact. Thus the sum d of
private extra degrees is 2E−M ≤ 48. The eighteen isolated slots
have sum d−6, giving H in 046f at least max(0,d−42). All six
ordinary rays have code 11 and each cycle basis saves 132027.
The upper bound is increasing in d, so

    10⁷ ≤ 155524·48 − 129284·6 + 6·535000 − 6·132027
        = 9107286,

a contradiction. This proves sᵢ ≥ 6 somewhere. In those
coordinates the three axes, four mates from the adjacent
bases and sᵢ−2 extra neighbours are all distinct, leaving
at most 30−3−4−4 = 19 interiors.

The point of maximizing a side count is that it also bounds
the unobserved part of every other eligible frame. At a cycle
basis k(xᵢ)+k(xᵢ₊₁)+k(fᵢ) = sᵢ+2. Lower bounds on individual
k's in a partial configuration can be compared with the
chosen maximum before the remaining extra pairs are known.
