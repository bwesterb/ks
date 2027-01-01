# Contacts of a forced slot with the box diagonals and their mates

Continue [101j](101j-box-mates.md) and [101k](101k-box-paths.md).
Write dᵢ,dⱼ,dₖ,dₗ for the diagonals of the rectangular box,
with unit representatives summing to zero. Use the same letters
p,q,r after relabelling, so

    p = dᵢ·dⱼ = dₖ·dₗ,    q = dᵢ·dₖ = dⱼ·dₗ,    r = dᵢ·dₗ = dⱼ·dₖ.

They are nonzero. As before a,b,c are the squared half-side
lengths with sum one and p = 2a−1, q = 2b−1, r = 2c−1.
Put

    mᵢⱼ = dᵢ × dⱼ,           wᵢⱼ = dⱼ − p dᵢ,

using the appropriate overlap for other indices. Thus wᵢⱼ
is the other mate at dᵢ of the common normal mᵢⱼ. Call
the twelve w rays **fixed mates**. They are distinct since
wᵢⱼ is perpendicular to just dᵢ among the four diagonals,
and for fixed i the three common normals are distinct.

**Hand theorem.** Suppose a level basis away from the four
diagonals leaves a single available ray U. Write its blocked
rays as hᵢ,hⱼ with hᵢ perpendicular to dᵢ, hⱼ perpendicular
to dⱼ. Then

1. **None** of the three basis rays is perpendicular to
   **any** of the six common normals.
2. Neither hᵢ nor hⱼ can be perpendicular to any fixed mate
   whose two indices include i or j.
3. U is perpendicular to **at most one** fixed mate. If it
   is wₛₜ, then s is neither i nor j. When p,q,r are all
   negative there is no such perpendicularity.
4. If a second such basis uses the same blocking labels i,j,
   its blocker at dᵢ cannot be the perpendicular partner
   of hᵢ. The same holds at dⱼ.

There is no bound on the number of rays. All statements apply
whether or not the auxiliary directions occur in the system.

## 1. Incidences forced by the labels

By 101j each h is perpendicular to just one diagonal and is
neither a common normal nor a fixed mate. A residual blocker h
with label i, even one in a basis with two available rays, is
nonperpendicular to every wₜᵢ. Indeed

    h·wₜᵢ = −(dₜ·dᵢ)(h·dₜ) ≠ 0.

The same applies to wᵢₜ by h·wᵢₜ = h·dₜ. The assertion
about being no fixed mate requires a singleton basis.

For a singleton basis put Dₛ = U·dₛ. We have

    DᵢDⱼ = p,       DₖDₗ = qr,       Σ Dₛ = 0,      0 < |Dₛ| < 1

as in 101j §4. If U were perpendicular to mᵢₜ or wᵢₜ, the
common perpendicular to U and dᵢ would be that ray, contradicting
the facts about hᵢ. Likewise for label j. To rule out U
perpendicular to mₖₗ, use the coordinates of 101j with i,j
first. We have U = (X,Y,Z) with YZ = BC > 0, whereas
mₖₗ is proportional to (0,C,B).

Next, hᵢ cannot be perpendicular to mᵢₜ since this would give
hᵢ = wᵢₜ as rays. It cannot be perpendicular to mⱼₜ or wⱼₜ
since that would give hⱼ equal to that ray, as the common
perpendicular of dⱼ,hᵢ. If hᵢ were perpendicular to mₖₗ,
it would lie in the span of dₖ,dₗ and hence be proportional
to r dₖ−q dₗ. This gives rDₖ = qDₗ, so Dₖ,Dₗ are q,r
up to a common sign. Then Dᵢ+Dⱼ = ±(1+p) and DᵢDⱼ = p,
forcing a scalar product of absolute value one. This proves
part 1.

## 2. A fixed mate with second label j

It remains for part 2 to exclude hᵢ perpendicular to wₖⱼ,
up to swapping labels. Write w = dⱼ−r dₖ, with

    w·w = w·dⱼ = s = 1−r²,        w·dᵢ = v = p−qr,
    w·dₖ = 0,                     w·dₗ = q−rp.

Since both dᵢ,w would be in the plane of the basis
perpendicular to hᵢ, write U proportional to dᵢ+t w. The
coefficient of dᵢ can be taken as one because U is
nonperpendicular to dₖ. Also t ≠ 0 since U differs from dᵢ.

Now DᵢDⱼ = p and DₖDₗ = qr become

    (1+tv)(p+ts) = p(1+2tv+t²s),
    r+t(q−rp)    = r(1+2tv+t²s).

Thus s−pv = tsqr and q−rp−2rv = trs. But

    s−pv − q(q−rp−2rv)
      = 1−p²−q²−r² + 4pqr − 2q²r²
      = 16abc + 2qr(p−qr)
      = 8bc(1−4bc) > 0.

Here the middle step uses the Gram determinant of three
diagonals, and p−qr = −4bc. This is the desired contradiction.

## 3. At most one fixed mate at U

By §1 a contact can only be at a fixed mate with first
index k or l. There is at most one at each first index,
by uniqueness of the common perpendicular of U and the
corresponding diagonal. A contact at wₖₗ requires
Dₗ = pDₖ. A second contact at wₗₖ would contradict
|p| < 1. One at wₗᵢ would give Dᵢ = rDₗ = rpDₖ, then
Dⱼ = 1/(rDₖ), also impossible. This covers the case of
a contact internal to k,l after interchanging indices.

It remains to consider wₖᵢ with wₗⱼ or wₗᵢ. The former
requires Dᵢ = qDₖ and Dⱼ = qDₗ. Since q ≠ −1 we would
have Dₖ+Dₗ = 0. Thus qr < 0 and p = q²(qr) > qr, contrary
to p−qr = −4bc.

For wₖᵢ with wₗᵢ we have Dᵢ = qDₖ = rDₗ.
Thus Dᵢ = ±qr and, with the same sign, Dₖ = ±r, Dₗ = ±q.
The sum condition gives

    0 = qr(qr+q+r)+p = 4bc(qr−1),

impossible. Finally when all three overlaps are negative,
wₖₗ would require pDₖ² = qr, and wₖᵢ would require
q(1+q)Dₖ² = −p−q²r by the sum condition. Both are excluded
by signs. This proves part 3.

For comparison, **any** available ray away from the diagonals
is perpendicular to at most two fixed mates. Write it as
(Ax,By,Cz). The four mates of the first coordinate direction
have equations

    (b+c)x = ±by ±cz

for a perpendicularity. If xyz ≠ 0, at most one of the four
sign choices works. Nor can it work when |x| is maximal,
since that would require equal absolute values of all three
coordinates after rescaling, giving a diagonal. Apply this
cyclically. If just x vanishes, the equation displayed would
make the ray blocked. Of the other two coordinate groups
only the one of smaller absolute rescaled coordinate can
work, with at most two sign choices. The coordinate axes
themselves meet no fixed mates perpendicularly.

## 4. Reusing an unordered pair of labels

If there are two singleton rays U,V with the same labels,
they differ by [101k](101k-box-paths.md). By (5) of 101j
we can write V = (−X,Y,Z) and

    X² = a − (b−c)²/(a+bc) < a,

since b = c allows no such singleton. Thus

    U·V = 1−2X² > −p = (dᵢ·U)(dᵢ·V).

Perpendicular blockers at dᵢ would make the projections
of U,V there perpendicular, requiring equality. This proves
part 4.
