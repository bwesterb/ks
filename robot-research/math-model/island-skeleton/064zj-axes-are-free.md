# The axes are free when only their blockers are dropped

**Hand theorem.** Fix a real orthogonal triple F in dimension
three and any finite collection of required bases, imposing
all perpendicularities. Suppose we set a set of centres Z to
zero. Call the other two slots in a listed basis through a
centre its leaves. Prescribe independent ones S, disjoint
from the centres, meeting every required basis except possibly
F and those through the centres.

Assume that

* every centre is perpendicular to exactly one axis of F,
* some axis f of F is nonorthogonal to every member of S.

If we can fill the bases through Z keeping S, we can also
meet F. This works even if many centres block the same axis.

In particular, given an independent selection meeting all
but F, **drop any subset of the blockers freeing at least
one axis**. Keep the remaining selections. It suffices to
fill the dropped stars, without prescribing any axis in
advance.

## 1. One exchange

Take a filling. Retain S and the chosen leaves, discarding
other choices. We are done if an axis is selected.

Otherwise consider a chosen leaf Y perpendicular to f.
If Y is at a centre U blocking another axis g then both
Y and g are common perpendiculars of U,f. These two rays
U,f are distinct since U blocks exactly one axis. Thus
Y would be g, impossible.

So every such Y is at a centre U blocking f. In the plane
U⊥ the only possible partner of Y is f. Consequently
**every required pair containing Y through any dropped
centre also contains f**. Replace all these Y by f. The
result remains independent and meets every required basis.

In this formulation the axis f may itself have many
blockers among Z. Its new partners can all be discarded
at once. If another axis was selected at the start we
keep that axis instead.

## 2. Consequences for one miss

Let A,B,C be unique blockers of the three axes of a missed
basis F in an uncolourable system. We get two consequences
at every size.

* For any two of A,B,C, just retaining the rest of the
  original selection already gives an obstruction on the
  two dropped stars. In [064zh §3](064zh-exact-extension-by-projection.md)
  the endpoints of the necessary zero product are both
  original choices. No slope involving a proposed axis
  enters the test. The strict sufficient inequalities of
  [064m §2](064m-five-for-one-miss.md) can also be used
  with just these choices.
* Dropping A,B,C together must fail even with just the
  interior selections prescribed. For example, with five
  selections, if the three centres alone admit a filling
  with all three zero, then there must be an available
  projection word in 064zh §1 from one of the two interiors
  to a perpendicular to one of the two. The endpoints
  may be equal. Whenever [064zf](064zf-three-projections-suffice.md)
  applies, one can test three-star sectors using only the
  two interiors.

The two-centre conclusion is exact for actual lists of
bases. For example if the propagation from the original
choices forces a leaf perpendicular to an axis f at A,
a last projection to A can be omitted from that test
since f belongs to A⊥. A last projection to B forces
the axis at B itself.

## 3. Including interior centres

Allow some dropped centres D to be interior, meaning
nonorthogonal to every axis. Write I for the axes
nonorthogonal to all prescriptions in S.

In a filling with no axis chosen, f in I can still be
inserted by §1 provided no selected leaf is

    H(D,f) = D × f

at an interior centre D. Indeed this is the only ray in
D⊥ blocking f. Conversely, in an uncolourable system,
in **each** filling and for **each** f in I, some dropped
interior must have this particular leaf selected. In
particular, if only one interior D is dropped and a filling exists, then every
such leaf is forced and each of the bases

    D,    H(D,f),    P_D f

must be listed. Here P_D is orthogonal projection to D⊥.
For different f these bases are different. The common
normals are distinct since D is interior, and are mutually
nonorthogonal by the cross product identity.

This exception really occurs with one blocker and one
interior. Use coordinate axes for F and take

    A = (0,1,2),   B = (1,0,2),   C = (1,2,0),
    D = (1,1,1),   E = (1,2,1).

These five rays are independent. Require F and the two
additional bases

    A,  (−1,2,−1),  (5,2,−1),
    D,  (0,1,−1),   (2,−1,−1).

Drop A,D retaining B,C,E. The two middle leaves together
fill the stars. Even the strict two-star test succeeds.
Using common normal along (−1,2,−1) and transverses along
(5,2,−1) and (3,0,−3), the slopes of B,C,E are

    (−1,3,4)/√5       and       (1,1,0)/√3.

But with D at zero the leaf (0,1,−1) is forced by B.
It equals H(D,f) for the first axis f, which was the
only axis available. Thus the original prescriptions
cannot be kept with these two centres zero and F met.
The whole list is colourable by choosing A,D and the
second axis.
