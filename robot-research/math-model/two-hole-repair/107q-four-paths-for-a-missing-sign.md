# A missing sign needs at least four paths

Use a ray-critical uncolourable family X of N distinct real
rays with all perpendicularities and all T geometric bases.
Suppose S is independent, misses just the basis F, generates X
by common perpendiculars and has all its s rays in the three
coordinate planes of F. Let K and L be the squared-cosine fields
of X and S.

**Theorem, by hand.** At every order and for every s, if K ≠ L
then all conclusions of
[107p](107p-a-missing-sign-forces-paths.md) hold and

    m = N − 2 − s − T ≥ 4,        s + T ≤ N − 6.

Here m counts the paths of interiors joined by actual side bases.
A normal on such a path is a non-axis plane ray perpendicular
to an interior on the path. Recall that A,B,C denote the three
planes, and an interior of type AB can touch normals only in
A and B. Interiors of distinct types are never perpendicular.

## 1. Six choices are included

The two-sign condition of [107j §1](107j-seven-at-thirteen.md)
gives s ≥ 6. Only the comparison of the two placements in 107p
needs checking for s = 6. Deleting any one axis of F gives a
colouring by S after that deletion, so the extension of L by
the signed triangle products has degree at most two by
[064k](../island-skeleton/064k-signs-after-any-deletion.md).
This is K by generation. Use the same second placement as in 107p.

Suppose some squared blocker coordinate changes. By
[107k §3](107k-an-interior-and-the-field.md) the six blockers
in the first placement are

    A(a) = (0,1,a),     B(b) = (b,0,1),     C(c) = (1,c,0),

with both signs of a,b,c of absolute value z in (0,1). In the
second placement their absolute slopes are all 1/z.

Select the first axis, keep B and C, and drop the two A blockers.
As in 064k §2 the obstruction contains a chain of j+1 sides at
the dropped blockers, with the first leaf blocked by a retained
choice u and the last forced leaf blocked by a retained choice v.
Both u and v belong to B or C since the axis has no interior
neighbour. For the end at A(a) let

    H(u) = (u₃−a u₂)/(u₁ √(1+a²)),

and similarly at the other end using its own blocker. Successive
projections give |H(u) H(v)| ≥ 1 in **both** placements, since
each projection retains the axial coordinate and multiplies the
transverse coordinate by a number of absolute value at most one.
But |H(u)| is 1/(|b|√(1+a²)) at B and |ac|/√(1+a²) at C.
Thus for each endpoint the product of its two absolute ratios
is z/(1+z²) < 1. This is impossible. All squared blocker
coordinates therefore stay fixed, as required in 107p.

## 2. Slots on an alternating path

It remains to exclude m = 3. Use the slots of 107p §2 on a path
of type AB. Scale its vertices to (x,y,1). Each B side occupies
one x slot consisting of its two endpoints with the same x.
An endpoint without a B side gives a one-vertex x slot. Its B
normal might be absent. The B normal of a slot has slope −1/x.
The A slots work the same way using y.

There are three useful facts.

1. If all plane rays are set to zero around a path we may select
   alternating interiors. If exactly one slot has its normal
   selected, leave that slot's vertices unselected and alternate
   outwards in each direction. This covers all its sides, using
   the chosen normal for the side inside the slot if present.
2. On one path the absolute slot values uⱼ = cosh(c+jt)/sinh t
   have one index per slot, of alternating plane labels. Two
   slots of the same plane have product greater than one. If a
   normal repeats, its two slot indices differ by a multiple of
   four since signs at successive slots of that plane alternate.
   They are symmetric about the minimum of the hyperbolic cosine,
   at an integral index of the **same plane**. Every slot of the
   other plane then has value at least cosh(t)/sinh t > 1.
3. On paths of types AB and BC the B slot values are |x/z| and
   |z/x| respectively, writing (x,y,z) before normalisation.
   Thus two slots touching the same B normal have reciprocal
   values. At most one B normal can touch both paths, by the
   product inequality in item 2.

These facts hold for the two-vertex paths too. For a typed path
of length one choose its coordinate order to start at A in the
formula of 107p, or interchange A and B.

## 3. One path of each type

Suppose there is one path of each type AB, BC, CA. Try using
the path of type BC. Select the first axis and **all** the plane
normals touching BC. These choices meet F and all old pairs.
Indeed every plane ray has an interior neighbour, and the two
members of an old pair cannot touch the same path by 107p §2.
So an old pair in B is split between AB and BC, and similarly
in C. There are no conflicts since within a plane every
perpendicular pair would be an old pair.

This meets every side of BC. On AB the only obstruction to
the rule of §2 item 1 is that the single possible common B
normal is repeated on AB. The same applies to AC with C.

Draw an arrow from the path being tried to any other path
with this obstruction. If no path has an arrow out we are done.
Otherwise take a path with an arrow **in**. Its repeated
common normal has slot value greater than one, so the same
normal cannot repeat on the path at the other end. An arrow
out to the third path would need a slot of the other plane
of value less than one by reciprocity. This is excluded by
item 2. Thus trying the path with an arrow in always works.

## 4. Two paths of the same type

By [107p §4](107p-a-missing-sign-forces-paths.md) we can call
these paths P,Q of type AB, with the third path of type AC.
There are no old pairs in C, and at most one in B by 107p §3.
If none, 107p already finishes the proof. Select the first axis.
This disposes of the old pairs in A. On AC simply alternate.

The old pair in B has one member M without a side. Let L₀ be the
other member. Name the paths so that M touches P and L₀ touches
Q. Each touches just the indicated path. Start P at a neighbour
of M, necessarily an endpoint with no B side. Its first side
has label A. Write x₀ for the first x value, a = |x₀| and t > 0
for the parameter of P. The slots at L₀ on Q have x = −1/x₀.

### When a ≤ exp(t)

Select M. It cannot touch both endpoints of P. Indeed in that
case the two equal x slots would have indices 0 and k ≥ 4, so
c = −kt/2 and

    a ≥ cosh(2t)/sinh t > exp(t).

Select the odd-indexed vertices of P, starting the indices at
zero. On Q take the alternating vertices with the **same sign
of xy** as those chosen on P.

Any conflict across the paths must have |xᵢ x′| < 1 with xᵢ
and x′ of opposite signs, as in 107p §3. Since |xᵢ x₀| > 1,
the vertex on Q must use the slot of L₀. Otherwise also
|x′/x₀| > 1 by the product inequality on Q. Hence xᵢ has
the same sign as x₀ and |xᵢ| < a. The first possible odd i
is three. Now

    cosh(c+(i+1)t) < cosh c,

so c < −(i+1)t/2 ≤ −2t. Again a > exp(t), impossible.

### When a > exp(t)

Select L₀ instead. Its x slot on Q has value 1/a < 1 and
therefore occurs just once. Use the outward alternation of
§2 item 1. For a vertex (x,y,1) put

    D = |x|/√(1+y²).

On each arm the first chosen vertex has D ≥ a, since a step
at A changes x to −(1+y²)/x. The chosen values of D only
increase along the arm. Indeed in the outward direction their
squares are successive ratios uⱼ₊₂/uⱼ starting with the index
of the slot and stepping by two. They increase by strict log
convexity of the hyperbolic cosine. The same argument applies
after reversing the indexing on the other arm.

On P every D is greater than exp(−t), since D² is a ratio
of two u values with indices differing by two. Consequently
no chosen vertex of Q can be perpendicular to any vertex of
P. Perpendicularity would require DD′ ≤ 1 by Cauchy–Schwarz
on the last two coordinates. The chosen vertices of Q are
also mutually compatible, and we can alternate freely on P.

## 5. An untyped side

The two typed paths must have different types AB and AC.
The remaining side cannot have label A since its untyped
leaves would have degree two, by 107p §1. Take it to have
label B. There is no old pair in C. Any old pair in B needs
one of its two members to have an interior contact outside
AB. The only possibility is the blocker of the untyped side.
Thus there is at most one such pair. If it exists, select
that blocker together with the first axis. The blocker has
no contact with AB since its mate touches AB, and none with
AC by type. Alternating on both paths finishes. Without that
old pair use 107p §4 directly. This proves m ≥ 4.
