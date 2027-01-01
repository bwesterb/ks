# Sharp angle and cap bounds inside ray-critical KS systems

All rays are real in dimension three. A selection is pairwise
nonorthogonal. The diameter of a selection is its largest
projective angle. Count **all geometric bases** here.

**Hand results.** In a ray-critical KS system the sharp
minimum diameter of a selection missing one basis is 60°,
and for two missed bases it is acos μ ≈ 54.58°, where

    27μ³ + 63μ² + μ − 27 = 0,       μ = 0.5795929846… .

For the smallest closed cap that can meet all but k bases
the sharp values are as follows. The radius is in [0,π/4).

| k | Squared sine of minimum radius |
|---:|---:|
| 1 | 1/3 |
| 2 | 1/4 |
| 3 | 0.1958156390… from [088b](../selection-diameter/088b-sharp-three-bases.md) |
| 4 | 0.149033070856… from [088e](../selection-diameter/088e-sharp-four-bases.md) |

These are separate optimisations. In particular at two misses
the cap and diameter assertions use different examples.
There is no upper bound on the number of rays in the question
settled here. The known sharp examples for **extension** can
be made uncolourable without losing the angles. The price
is additional rays and bases. No claim is made for a
minimum-cardinality KS system.

## 1. Keeping an exact lower bound on dot products

Take an initial selection S which cannot be extended to
meet the specified remaining bases. Orient the selected
unit vectors so all pairwise products are at least m,
where 0 < m < 1. We can force them to be selected, adding
bases each met by an enlarged selection preserving the same
bound m. For the new bases and new perpendicularities use
[099](099-forcing-one-inside-any-cap.md) and
[099a §§1–2](099a-a-largest-island.md).

Here is the only change needed in 099a. At each p in S take
the vectors q−mp in p⊥ for q in S with p·q = m. Their
pairwise products are at least m−m² > 0, so they fit
strictly in a quadrant. Choose its two perpendicular unit
directions u,v. Require (p,u,v). Move a small distance
from p in each of these directions on the unit sphere.
The product with every tight q increases to first order.
If both endpoints of a tight pair move, both first-order
terms are positive. All other inequalities have slack.
Thus each pair involving a moved ray has product strictly
greater than m. Force the two moved rays to 1 with
sufficiently small caps. They block v,u, forcing p.

The same construction works for any prescribed **closed
cap** of positive radius below π/4 containing S, if that
is the only constraint to preserve. At a boundary member
use the single tangent vector given by projection of the
pole. At an interior member there are no tight constraints.
Both new marks then lie strictly inside, as do the
attachments. In both versions make generic choices as
in 099a to avoid unintended mixed bases.

We need to know which original bases are missed after
enlarging the selection. If every original basis has
been specified, all further bases are met. Taking a
ray-critical subset can only decrease the number of
misses, since the surviving bases are original triples
of this enlarged system. Any lower bound forcing at
least k misses therefore preserves all k of them.

## 2. Diameter

The lower bounds are [088](../selection-diameter/088-two-missing-bases.md).
For one miss use [099a](099a-a-largest-island.md). For
two use the three equiangular blockers p,q,t and the
two bases in 088 §2, with the original coordinates of
[057zzq §4](../large-stars/057zzq-four-angles.md)
before perturbation. Their dot products equal μ.

These three rays block two slots in each of two disjoint
bases, leaving perpendicular choices. Any geometric basis
not met by them must use only the six slots of the two
bases, so it is one of those two by uniqueness of the
third member. Apply §1 with m = μ. The enlarged selection
misses at most two geometric bases. After passing to a
ray-critical subset it must still miss two since μ > 1/2.
The two-miss theorem then forces equality in the diameter.

## 3. Cap radius

For a fixed unit pole h write height for (h·v)² with v
unit. A selection in a cap of squared sine strictly below
D is compatible with every slot of height at least D by
the projection inequality. Thus the four lower bounds
follow from the corresponding height guarantees in
[027e](../zero-arcs/027e-propagating-margins.md), 088b
and 088e. For two bases, the strict estimates up to 1/4
in 027e also give the endpoint by finiteness of the choices.

For equality take the sharp k bases below. Mark the
projection of h to the perpendicular plane of each
indicated low slot of height D. These marks have height
1−D and are pairwise nonorthogonal. They block the low
slots. The bases cannot all be met retaining the marks.

* For k = 1 use a pole with all three squares 1/3 in
  the basis and block all three slots.
* For k = 2 use orthonormal x,y,z and h = (x+y)/√2.
  Use the bases x,y+z,y−z and y,x+z,x−z. Block the last
  two slots of each, leaving x and y.
* For k = 3 use [088b §3](../selection-diameter/088b-sharp-three-bases.md).
  The four slots of height D force x and then y,z.
* For k = 4 use [088e §4](../selection-diameter/088e-sharp-four-bases.md).
  The five slots of height D force x and then y₁,y₂,
  leaving the last basis blocked.

Section 4 checks that the original slots introduce no
additional missed geometric basis. Any basis involving a
mark is already met. Apply the closed-cap construction of
§1, and pass to a ray-critical subset. Since the successive
squared sines strictly decrease, the preceding lower bound
forces at least k misses even if one selects **all** the
rays in this cap. At k = 1 use uncolourability itself.
This proves attainment at each row.

## 4. Checking for extra triples among the old slots

An additional triple can use at most one member of each
old basis. This settles k ≤ 2. Between disjoint bases
there is at most one perpendicular pair, by uniqueness
of the common perpendicular. If two bases intersect,
every perpendicular pair across them uses their shared
member. Indeed the remaining pairs lie in the same
plane with different perpendicular directions.

For k = 3 call the bases at x,y,z respectively X,Y,Z.
The contacts are x with the normal at y, x with the
normal at z, and y with z. The bases are disjoint.
For example y,z have height (1−(h·n)²)/2 in 088b,
between 0.45 and 0.50 by the formulas there
(0.160 < t₀ < 0.161 and 0.195 < D < 0.196).
Their normals have height between 0.30 and 0.36.
Thus neither end of a stated contact lies in the
opposite basis. The contacts use different members
of Y, so there is no further triple.

For k = 4 use X for the first basis, Yᵢ for the basis
nᵢ,vᵢ,yᵢ and U for u₁,u₂,w in
[088d §4](../selection-diameter/088d-two-uses-of-a-ray.md).
The height lists are

    X      1−2D, D, D
    Yᵢ     uD, D, 1−(1+u)D
    U      (1−D)/2, (1−D)/2, D.

The contacts x with nᵢ and yᵢ with uᵢ are between
disjoint bases. Neither endpoint can be shared by these
height lists with 1.917 < u < 1.918 and 0.149 < D < 0.150.
A triple from X,Yᵢ,U would use two different slots of
Yᵢ. A triple from Y₁,Y₂,U would use two different slots
of U. A triple from X,Y₁,Y₂ would require n₁ perpendicular
to n₂, whereas their projection vectors in 088d have

    a₁ · a₂ = u(u−1)D > 0.

This exhausts the possible additional triples.
