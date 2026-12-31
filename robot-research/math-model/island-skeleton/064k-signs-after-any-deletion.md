# The signs on any deletion colouring cost at most one square root

Let X be a finite uncolourable family of real rays in dimension
three with all perpendicularities and all geometric bases. Suppose
deleting v admits a colouring, and let S be **any** of its sets
of ones. Use unit representatives and put

    c(x,y) = (x·y)²,          t(x,y,z) = (x·y)(y·z)(z·x),
    L = ℚ(c(x,y) for x,y in S),       E = L(t(x,y,z) for x,y,z in S).

**Theorem, by hand.** At every order **[E:L] ≤ 2**. If v has
only one neighbour in S then **E = L**. Neither ray-criticality
away from v nor any restriction on the multiplicity of v is needed.

This concerns the signs on S. The separate question of generating
the rest of X is addressed by [064j](064j-twelve-from-any-deletion.md).
The new argument uses a chain of projections between two planes to
exclude the extremal examples of [049l](../fields/049l-signs-on-an-independent-set.md).

## 1. The number of blockers

Call members of S perpendicular to v its blockers. There is at
least one, since otherwise we can restore v at one. With at least
three blockers there is a coplanar triple in S. Its t value is
in L by its zero Gram determinant, and 049l gives [E:L] ≤ 2.

Suppose the only blocker is a. Select v and drop a. The only
bases still unhit are through a and avoid v. If each has a
leaf compatible with S minus a, choose one in each. Leaves in
different pairs in a single plane cannot be perpendicular, so
this would colour X. Thus some pair has both leaves blocked by
other members b,d of S. In particular b,d are distinct and

    b·d = (b·a)(a·d).

Now [064i §1](064i-one-square-root.md) applies. If E differs
from L, S lies in the union of the three coordinate planes of
one orthonormal frame, with no axis in S. By its §2 the axis
triple must be present and missed. Indeed the octant selection
there meets every basis hit by S, and can meet every missed basis
through v unless v is an axis and the axis triple occurs. All
bases avoiding the axes are now side bases with a selected plane
member, since they avoid v. The two-sign argument of the same
section requires side bases on both signs in the plane normal
to v. Thus at least two members of S are perpendicular to v, a
contradiction. This proves E = L.

We can assume there are exactly two blockers a,b.

## 2. A necessary projection equation

Select v and drop a,b. The bases left to hit are pairs of
leaves at a or b. All avoid v, so the two stars are disjoint.
They must be impossible to fill in the presence of the retained
rays S minus {a,b}.

Use the path argument of [056br](../base-types/056br-two-stars.md).
Contacts between leaves in opposite stars form a matching.
On the pairs these give paths and cycles. A leaf blocked by a
retained ray forces the other leaf in the same pair. A contact
from that choice forces the choice in the next pair, and so on.
Failure implies a chain starting at a block by some c in the
retained set and ending with a forced leaf blocked by some d
there, possibly d = c. Indeed on a path the choices can point
left up to a cut and right after the cut. Infeasibility means
a forced right followed by a forced left or both at one pair.
On a cycle it means both directions are forced.

Interchange a,b if necessary to start at a. The first forced
leaf is the projection of c onto a⊥. Each contact projects the
forced ray onto the next plane, because it is perpendicular to
the other leaf there. All projections are nonzero since c and
each leaf have nonzero component on v. Write j for the number
of contacts, allowing zero. The last projection is perpendicular
to d.

Use the abbreviations

    p = a·b > 0,    P = p²,    D = 1−P,    q = P^⌊j/2⌋,
    u = a·c,        w = b·c,   s = a·d,    t = b·d,    z = c·d.

Here t without arguments means a single dot product. The unit
transverse directions in the two planes are

    A = (b−pa)/√D,        B = (a−pb)/√D,        A·B = −p.

Projection preserves the component along v and multiplies the
transverse component by −p. Multiply the last perpendicularity
by D, using

    D(c·v)(d·v) = D z − us − wt + p(ut+ws).

If j is even, add q(w−pu)(t−ps) to the right side. If odd, add
−pq(w−pu)(s−pt). Thus one of these equations holds.

    Even    0 = D z − (1−Pq)us − (1−q)wt + p(1−q)(ut+ws).
    Odd     0 = D z − (1−Pq)(us+wt) + p[(1−Pq)ut + (1−q)ws].     (1)

## 3. Failure at degree four would use a single label

Suppose [E:L] = 4. By 049l no triangle of distinct members of S
has its t value in L. Label each triangle by the square class
over L of the square of its t value. All labels are nonzero.
Terms belonging to distinct square classes cannot cancel each
other, by 049l §1.

If c = d we must have odd j since a retained ray can hit at
most one leaf in a given star. In the odd equation all terms
are in L except

    [2−(1+P)q] p u w.

The coefficient is positive, contradicting the nonzero label
on abc. Hence c and d are distinct.

Write X,Y,Z for the labels on abc, abd, acd respectively.
After division by us in (1), the terms have the following labels.

| Term before division | us | wt | p ut | p ws | z |
|---|---:|---:|---:|---:|---:|
| Label after division | 0 | X+Y | Y | X | Z |

The coefficient of us is nonzero. Its cancellation requires
X = Y, and the term in z then requires Z = X. The label on
bcd is the sum of the other three, hence also X. Thus all
four triangles on these four rays have **the same label**.
There has to be another ray in S for the degree to be four.

## 4. The geometry of five or six rays at degree four

Here is a useful refinement of 049l §4. In any independent
family with degree four and at least five members, all members
lie among **three pairs**, which in orthonormal coordinates
have the form

    (0,1,±r),      (±r,0,1),      (1,±r,0),       0 < r < 1,      (2)

up to reflection and interchange of coordinates. We give the
argument to fix which four-sets can occur in §3.

Take rays 1,2,3,4 as in 049l §4, with all four squared cross
overlaps between {1,2} and {3,4} equal to h. Write f for the
unit dot product of 3,4. Then f² ≠ h and f is outside L. The
projections of 1,2 to the plane of 3,4 lie on perpendicular angle
bisectors, by 049l (2). Every extra ray is the reflection of
1 or 2 in that plane. Say 2 has a reflection present, and
orient 3,4 to give equal dot products with 2. The dot product
of 2 with its reflected unit vector is

    4h/(1+f) − 1.

Its square belongs to L, so replacing f by −f must negate this
expression, since it changes it. Adding the two expressions gives
4h = 1−f². The squared lengths of the projections of 1,2 are
therefore (1+f)/2 and (1−f)/2 in some order. Those of their
normal components are the complementary values. The same two
numbers are the squared components of 3,4 along the bisectors.
Taking the two bisectors and the plane normal as axes proves
(2), including any missing reflection by completion.

In (2) put

    H = r²/(1+r²)²,        F = (1−r²)/(1+r²),      F² = 1−4H.

Cross pairs have squared overlap H and partners have squared
overlap F². A triangle containing a full pair has the label
of F², and one using all three pairs the label of H. The
labels differ, since otherwise the entire extension would
have degree at most two. Thus the four rays of §3 consist of
**two full pairs**.

## 5. Neither parity works on two pairs

Choose signs in the two pairs so that the coordinate common
to both planes is positive. All cross dot products are then
√H and the within-pair dot products are F and −F in some
order. We may exchange the roles of the pairs. If a,b are
partners we can also change the sign of one to ensure p > 0.
In every case |us| = |wt|.

For even j the label-zero part of the divided equation
requires (1−Pq)us + (1−q)wt = 0. This is impossible since
1−Pq > 1−q ≥ 0. For odd j the same comparison gives
us + wt = 0. Thus a,b cannot be partners, since in that case
us and wt have the same sign.

Hence P = H and z = p. If c is the partner of a, then
w = s = p and u = −t = ±F. The odd right hand side in (1)
divided by p is

    D − (1−Pq)F² + (1−q)P = 4P(1−Pq) > 0.

If instead c is the partner of b, then u = t = p and
w = −s = ±F. The corresponding result is

    D + (1−Pq)P − (1−q)F² = (1−q)4P + q(1−P²) > 0.

Both contradict (1). This excludes degree four, completing the
proof by the general bound of 049l.
