# At four paths every interior has a type

Use the all-plane setting of
[107q](107q-four-paths-for-a-missing-sign.md), at arbitrary
order. Suppose the generating independent choice S misses just
F and its squared-cosine field L is smaller than the full field
K. Write A,B,C for the planes normal to the first, second, third
axis of F. An interior has type AB if it stays fixed when the
two placements are aligned on A and B. Use the same convention
for the other types.

**Theorem, by hand.** At equality m = N−2−s−T = 4 in 107q, **all
interiors have types**. Up to renaming the axes the only remaining
lists of path types are

    AB, AB, AB, AC       or       AB, AB, AC, BC.

In particular the presence of even one untyped interior requires
at least five paths. This leaves both displayed lists open.

## 1. Two contacts on an untyped side

Recall [107p §1](107p-a-missing-sign-forces-paths.md). An untyped
interior belongs to just one side. Neither leaf of that side
has a plane contact besides its own blocker. For a side with
blocker C(c) = (1,c,0), each leaf can have at most one typed
neighbour, necessarily of type AB.

Suppose one leaf is perpendicular to t = (x,y,1) of type AB
and the other to u = (X,Y,1) of type AB. The projections of
t,u to C(c)⊥ are perpendicular, giving

    1 + c² + c²xX + yY − c(xY+yX) = 0.

In the second placement, aligned on AB, just c changes sign.
Consequently

    xY + yX = 0,          1 + c² + c²xX + yY = 0.             (1)

In particular **xy and XY have opposite signs**, even if the
two neighbours are on different paths. Thus a common-sign
alternation on the AB paths leaves at least one leaf available.

A variant handles the outward choice of
[107q §4](107q-four-paths-for-a-missing-sign.md). Suppose one
path of type AB has a B slot with |x| < 1 and we leave that
slot unselected, alternating outwards. If both t and u are
chosen on this path then **|c| < 1**.

Indeed for i < j the positions of t,u on the path, (1) gives
opposite parities and equal absolute ratios |x/y| = |X/Y|. In
the notation uₖ = cosh(d+kt₀)/sinh t₀ of 107p §2 this means

    uᵢ uⱼ = uᵢ₊₁ uⱼ₊₁.

The product formula for hyperbolic cosines gives
d = −(i+j+1)t₀/2. All slots except the central one at index
(i+j+1)/2 have value at least coth t₀ > 1. Thus the small
B slot is central. Reflection about that slot sends (x,y,1)
to (x,−y,1). This holds at its two leaves and propagates by
the deterministic side moves. So X = x and Y = −y. Now
x² > 1+y² by the outward choice of 107q §4, and (1) gives

    c² = (y²−1)/(1+x²) < 1.

## 2. Two typed paths and two untyped sides

All three plane labels must occur on typed sides by 107p §4.
With only two typed paths we can call them AB and AC. Neither
untyped side has label A. Such a side could touch no typed
interior, and each leaf would need a neighbour on the other
untyped side by minimum degree three. This is impossible by
uniqueness of common perpendiculars. Two different sides have
at most one contact across their two disjoint leaf pairs.

Select the first axis. Any old pair in B needs an interior
contact outside AB since both its members must have interior
neighbours and cannot touch the same path. Thus one member
is a blocker of an untyped side. Select that member. It cannot
touch AB because the mate does. Treat C the same way.

The remaining untyped sides in B can have typed contacts only
with AC, and those in C only with AB. We may alternate on each
path independently. If two remaining sides have different
labels, choose mutually compatible leaves first. Each choice
eliminates at most one alternation on its own path. If both
have the same label, each side can match its two leaves to the
two alternations on the relevant path, one leaf available
for each. Indeed if both leaves have contacts there, the
contacts are of opposite parity by (1) with axes permuted.
The two simultaneous choices are disjoint, so at most one
is blocked by the possible contact between sides. With only
one remaining side the same argument suffices.

## 3. Types AB, AB, AC and an untyped side

Write P,Q for the AB paths. The untyped side cannot have label
A since neither leaf would have any further neighbour. Select
the first axis. This takes care of all old pairs in A.

Among old B pairs at most one is split between P,Q by 107p §3.
If an old B pair is not so split, one member must be the blocker
of the untyped side, with no neighbour in P or Q. Indeed the
mate has to touch one of them, so a contact with the other
path would give a split. Select this blocker when present.

On P,Q use 107p §3 or 107q §4 according as the split pair is
absent or present. In the first case choose a common sign of
xy and alternate. In the second case the same is possible
unless we instead alternate outwards from a B slot with
|x| < 1 on one path. Then we are free to choose either
alternation on the other path.

If the untyped side is in B, we can alternate on AC without
any plane choice in C. If the side still needs a leaf, at
least one works by (1).

Suppose therefore the side is in C, with blocker C(c). If
there is an old C pair, select C(c) since its mate touches
AC and hence C(c) cannot. Alternate freely on AC. Without
an old C pair try leaving C(c) unselected. The two leaves of
this side have contacts only with P,Q besides the blocker.
The common-sign choice works by (1). In the outward case,
if even one contact is on the path whose alternation is free,
avoid that neighbour. Thus failure requires both contacts to
be selected on the outward path. Then |c| < 1 by §1. **Select
C(c)**. On AC, normalising the middle coordinate to one, its
slot has value |c| < 1 and hence occurs at most once. Use
107q §2 item 1 there. This finishes the case.

## 4. Types AB, BC, AC and an untyped side

Relabel so the untyped side is in C. Use the arrows between
typed paths from 107q §3. They concern repetitions of the
**same** normal between two paths and do not involve old pairs.

If AB has no arrow out, select the third axis and all plane
normals touching AB. The other typed paths receive at most
one selected slot apiece and the old pairs in A and B are
covered, as in 107q. The untyped side has no selected neighbour
on AB, so either leaf works.

Otherwise take an arrow out of AB, to BC say. In particular
one B normal on AB repeats on BC. Thus BC has no arrow out,
every C slot on BC has value greater than one, and that B
normal gives a slot with |x| < 1 on AB in the normalisation
(x,y,1).

Select the first axis and all plane normals touching BC.
This meets F, all old pairs in A and B and the old pairs in
C touching BC. The AB path uses the outward alternation from
its small B slot. On AC at most one C slot has been selected,
with value less than one by reciprocity with BC.

If some old C pair is still uncovered, one member is the
blocker C(c) of the untyped side and the other touches AC.
Select C(c), which cannot then touch AC. Otherwise if the
untyped side is unmet and both leaves are blocked, §1 gives
|c| < 1. Again select C(c). This causes no conflict.

* A mate of C(c) touching BC would give a C slot there of
  value |c| in coordinates (1,y,z). But every such slot has
  value greater than one.
* A contact of C(c) with AC uses a C slot of value |c| in
  coordinates (x,1,z). There is at most one slot of value
  below one, including any previously selected slot there.

Use 107q §2 item 1 on AC. This finishes all cases with
untyped interiors.

## 5. Four typed paths

Only the distribution AB, AB, AC, AC needs to be excluded.
Select the first axis. Independently use the two-path rule
of §3 on each pair of equal types. It meets all old pairs in
B and C respectively and the two types have no perpendicular
contacts. This proves the theorem.
