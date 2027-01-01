# A largest possible island occurs in a ray-critical KS system

Use every perpendicularity and every geometric basis of a
finite set of real rays in dimension three. A pole h selects
all rays of absolute overlap greater than c = 1/√2. An
island is a connected open region of constant selection on
which just one basis is missed, with ties excluded.

**Theorem, by hand.** A ray-critical real KS system can have
an island of probability exactly

    1/4 − 3 asin(1/3)/(π√2) = 0.02052946418… .

This is the sharp upper bound in [038](../islands/038-sharp-island-area.md).
The selected rays can simultaneously have **angular diameter
exactly 60°**, the lower bound in [088](../selection-diameter/088-two-missing-bases.md).
The area is relative to uniform probability on the sphere
with antipodes identified.

More generally, the following gives an exact description
of which individual island shapes occur at unrestricted
order, before minimising the ray set.

* Take a basis F and a finite selection S disjoint from F
  containing a blocker for each axis, meaning a ray perpendicular
  to that axis. Require the intersection of the open 45° caps
  at S to be nonempty.
* **Every such intersection is an island in a real KS system**
  with F as its sole missed basis. Further rays can be selected,
  but they do not shrink the intersection at all.

Necessity follows because an unblocked axis could be added
and all other unselected rays are blocked in their own bases.
Thus improving the bound for small systems will require
further information, for instance the cost of making several
islands coexist on the same rays.

## 1. Preserving an entire region of poles

Use a pole in the intersection to orient S. All pairwise
products are positive by the strict angular triangle inequality.
Thus the intersection has one lift

    I = { h on the sphere : h · p > c for every p in S },

and its negative. This lift is geodesically convex. Its
closure K is given by the weak inequalities, by approaching
any point along a geodesic from inside. Every h in I lies in
the open gap of F. Indeed a selected blocker at each axis
forces that axis below threshold by the projection inequality.
Consequently [038e](../islands/038e-diameter.md) gives

    h · h′ ≥ 1/√2       for all h,h′ in K.                       (1)

Here I lies in a single octant of F, so there is no sign
ambiguity in (1).

Start with F and S. For each p in S we will force its
selection. We need auxiliary marks that are selected on
the *whole* of I. In p⊥ consider the unit directions

    w(h) = √2 h − p         for h in K with h · p = c.

Any two have dot product 2h·h′−1 ≥ √2−1 > 0. They therefore
fit in an open quadrant. To see this, measure angles from
one of them in (−π/2,π/2). Their range is strictly below
π/2 by compactness and pairwise positivity. If there are
none, there is no restriction.

Choose orthogonal unit vectors u,v spanning such a quadrant,
so both have strictly positive product with all these w(h).
Require the basis (p,u,v). For each of d = u,v put

    p(d,t) = (p+t d)/√(1+t²).

For all sufficiently small t > 0 we have

    min_{h∈K} h · p(d,t) > c.                                    (2)

Indeed at every active constraint the derivative h·d is
strictly positive. By compactness the same holds uniformly
in a neighbourhood of the active set, while the other
constraints have uniform slack. The construction also works
when the active set is empty.

Force each p(d,t) to 1 by the construction of
[099](099-forcing-one-inside-any-cap.md), taking the caps so
small that (2) holds for every new mark. Since p(u,t) blocks
v and p(v,t) blocks u, the basis (p,u,v) forces p to 1.

## 2. Checking every geometric constraint

There is freedom to rotate u,v in an open interval and
to choose the two small positive values of t independently.
Avoid coincidences and perpendicularities of u,v to the
finitely many earlier rays other than p. For the new marks
avoid such incidences with earlier rays as well, apart from
the intended blocking of v,u respectively. For instance
r · (p+t u) can vanish identically in t only if r is v
as a ray. Do this for all p before attaching the local
constructions. Use [099 §4](099-forcing-one-inside-any-cap.md)
for those attachments.

On the original F and S there is no other geometric basis.
Two rays of S cannot be perpendicular. Two axes of F would
require the third axis as their common normal. The intermediate
additions give only the required (p,u,v) bases, since a
new mark has just one earlier perpendicular neighbour.
All geometric bases of an attachment contain a mark.
These observations check also that the final system has
no unintended basis missed by the given selection.

Every colouring would have to select all p in S, which
blocks F. On the other hand throughout I every mark, old
and new, is selected by the caps. Every other ray is
perpendicular to such a mark and hence strictly below
threshold. Thus I gives a single island with exactly the
claimed shape. It cannot extend past I since its selection
includes S.

## 3. Attaining the area and diameter together

Take F to be the coordinate frame and S the three rays

    (0,1,1)/√2,       (1,0,1)/√2,       (1,1,0)/√2.

Then I is the region x+y, y+z, z+x > 1 on the unit sphere.
Its area is the displayed maximum by 038. To preserve the
diameter as well, in §1 choose u,v to have positive product
also with the other two members of S.

Here is an explicit check for p = (0,1,1)/√2. Take

    u = (1/√2,1/2,−1/2),      v = (1/√2,−1/2,1/2).

They have the desired positive products with the other
two members. On K every coordinate is between 1/3 and
1/√2. For the lower bound, x²+2(1−x)² ≤ 1 follows from
y,z ≥ 1−x. The upper bound follows from y+z ≥ 1.
Thus throughout K

    h·u, h·v ≥ 1/(3√2) − (1/√2−1/3)/2 = (1−1/√2)/6 > 0.

Small rotations are allowed. Use cyclic choices at the other
two members. All original distinct pairs of marks have
product 1/2. Moving one or both inward in the chosen
directions has strictly positive first derivative in each
moving argument. For sufficiently small displacements all
new pairs have product strictly above 1/2, including those
within the same group by continuity. The small caps in
the attachments preserve these strict inequalities.

Finally delete rays while preserving uncolourability until
the system is ray-critical, keeping every remaining geometric
constraint. The restriction of the selection still hits
everything except possibly F, so F must survive. Each axis
must still have a selected blocker. The only such blockers
are the three original ones, since every new mark has
nonzero product with every axis by the generic choices and
sufficiently small caps. Hence all three survive. The pole
region and the 60° diameter are unchanged.

The angles here refer to the **selected rays**. The poles
in the island itself have diameter at most 45° by (1).
