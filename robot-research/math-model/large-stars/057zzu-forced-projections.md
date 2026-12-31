# The projections of forced ones, and the sharp coplanar bound

Let G be the large group in an exceptional matching partition
of [072c](../rigid-pieces/072c-splitting-rigid-pieces.md)
in a real uncolourable system of **minimum cardinality**.
Thus G is colourable and six more rays suffice for a
contradiction. Write F for all forced ones of G and Z
for **all** its forced zeros. Use unit representatives
and orient F so all mutual inner products are positive,
as in [057zzq](057zzq-four-angles.md).

**Two consequences, by hand.**

* Project any member of F onto the perpendicular plane
  of any member of Z. The resulting direction together
  with F is still in an open cap of radius 45°. More
  precisely every triple among them has perimeter less
  than π using the acute angles.
* If the four forced ones at the boundary are coplanar,
  two of them have inner product **strictly below 1/3**.
  The constant is sharp for the contact geometry with
  positive mutual inner products.

## 1. Adding at most five rays

For q in F and h in Z the ray

    X = q − (q · h)h

is nonzero. We can force X at one at the cost of at most
two new rays. Adjoin the common perpendicular of h and q,
which is forced zero since q is selected. Complete the
basis with h and that perpendicular. The third slot X
must be one. If X already equals q there is nothing to add.

The extended system must still be colourable. There
cannot be any perpendicular pair among the forced ones.
Nor can there be a triple admitting perpendicular contacts
to the three slots of one basis. Otherwise adding that
basis gives a contradiction on at most |G|+5 rays.
The result follows by [057zzq §5](057zzq-four-angles.md).
The cap can depend on the projection. No simultaneous
addition of all the projections is assumed.

In particular, for p,q in F and h in Z,

    p · q > (p · h)(q · h).

Indeed orient X by the displayed formula so q · X > 0.
The product of the three inner products among p,q,X is
positive by the triple criterion, so p · X is positive.
The inequality also holds for coincident projected rays
by that choice of orientation.

More generally if two members of Z are perpendicular we
may add their completion for one ray. Thus **any two**
such completions together with F still satisfy the same
cap and perimeter restrictions. We can add at most two
rays before testing the single extra basis.

## 2. A phase restriction at every basis

Take p,q in F with 0 < a = p · q ≤ 1/3 and a basis
(p,h,k) in G. Define

    b = min((q · h)²,(q · k)²),        Y = a²+b.

Then

    Y² − (1−3a²)Y + a² > 0.                                    (1)

Indeed take h with the larger squared component of q
and let x be the unit projection of q onto h⊥. Its
inner products with p,q are a/√Y and √Y. The single-basis
test on p,q,x gives

    3a² + a²/Y + Y > 1,

as claimed. The same test applies to **each** zero h
perpendicular to p, with Y = 1−(q · h)² even if k
is absent.

For example, if a ≤ 3/10, then

    b < (1−5a²−sqrt((1−a²)(1−9a²)))/2
      = 8a⁴/(1−5a²+sqrt((1−a²)(1−9a²))).

Indeed the upper root in (1) is at least (1+a²)/2
since 1−10a²−7a⁴ ≥ 0 in this range, and Y cannot
exceed that value by the choice of h. Thus Y lies below
the lower root. In particular one of the two absolute
components is less than 3a², since the denominator in
the last expression exceeds 8/9 for a ≤ 3/10.

## 3. Four coplanar directions

For the second consequence write the four boundary
directions p,q,s,t in the order of the contact bases

    (x,u,v),          (y,w,z),

where x ⟂ y and p,q,s,t are perpendicular to u,v,w,z
respectively. Since they are coplanar and have positive
mutual inner products, the four oriented directions
lie in an arc of length 2β < π/2. Use the shortest such
arc, of midpoint H.

Let p,q be separated by 2α with midpoint M, so

    p = M cos α + D sin α,        q = M cos α − D sin α

for a unit vector D perpendicular to M. By the contact
basis,

    cos(2α) = p · q = (p · x)(q · x)
            = (M · x)² cos² α − (D · x)² sin² α.

Thus x makes an acute angle at most δ(α) with M, where

    δ(α) = arcsin(tan α).

Its acute angle to H is at most β−α + δ(α), which
is at most δ(β). The inequality is strict unless
α = β since δ has derivative greater than one on
(0,π/4). Apply the same argument to y from s,t.
At most one of the pairs can consist of the two
extremes of the arc, since the four directions are
distinct. Thus

    π/2 = angle(x,y) < 2δ(β).

It follows that tan β > 1/√2, so the extreme pair has
inner product cos(2β) < 1/3.

To see sharpness for the geometry alone take the four
directions at signed angles ±β and ±γ in a plane around
H, with β just above arctan(1/√2) and γ chosen so
δ(β)+δ(γ) = π/2. Choose x and y by tilting H to
opposite sides of that plane by δ(β) and δ(γ). They
are perpendicular. The displayed product identities
hold with equality in the bound on the midpoint angle.
Therefore the perpendicular projections of the first
pair to x⊥ give the two remaining slots there, and
likewise at y. As β decreases to the threshold, the
smallest overlap approaches 1/3.
