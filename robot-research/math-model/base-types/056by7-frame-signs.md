# Dot-product signs around a cycle of contacting frames

These are necessary conditions for real three-dimensional
orthogonal representations. They apply to partial graphs and
in many cases to formal slots which may represent the same
ray. The main test is linear elimination over the two-element
field. It needs no numerical lower bound on a nonzero angle.

Orient each vector once and use unit representatives. Keep
a sign S(u,v) for each inner product and a sign o(F) for the
determinant of each ordered orthogonal frame. Use S(u,u) = +1.
Where u·v vanishes, its sign variable may take either value.
Record required zeros separately. All sign equations below
use nonzero entries, with a stated convention for the last
propagation test.

The frame sign patterns and determinant product on triangles
already appear in
[057e §1](../frame-cliques/057e-seven-dense-frames.md).
Below we use a cofactor formula to retain the orientation
variables under linear elimination, including on partial
graphs, and combine it with path and projection tests.

## 1. Parity along contacts

Suppose frames F = (i,a,b), G = (j,c,d) have disjoint ray sets
and i ⟂ j. By the common-perpendicular rule, this is their only
contact. Write M for the orthogonal matrix of inner products,
with rows indexed by F and columns by G.

**Contact law.**

    o(F) o(G) = −S(i,c) S(a,j) S(b,d).                         (1)

Indeed the cofactor of M(b,d) is −M(i,c)M(a,j) and is also
det(M) M(b,d). All factors here are nonzero. We can cyclically
permute either frame to place the contact first, preserving
its determinant.

Thus on any walk of contacts of disjoint consecutive frames,
the product of the right sides is the product of the endpoint
orientations. On a closed walk of length k this gives

    Π contacts S(i,c) S(a,j) S(b,d) = (−1)^k.

The slots used for the contact may change at each step.
The frames need only be disjoint **at that contact**.

Orthogonality of rows i and a also gives

    S(a,c) S(a,d) S(i,c) S(i,d) = −1.

Use the same identity with b for a, and with the roles of the
two frames exchanged. Encoding positive by zero and negative
by one makes these, (1), and the walk constraints linear.
The walk constraints follow automatically if the orientation
variables are kept during elimination.

## 2. Partial frames and paths

Suppose i ⟂ j and w ⟂ i, v ⟂ j. Require w distinct from j
as a ray and v distinct from i. For a unit common normal h
to i,j,

    w·v = (w·h)(v·h) ≠ 0.

This is immediate in coordinates i,j,h. If h occurs in a
listed frame (i,j,h), apply the identity directly to signs.
It also works for w = v.

When h is absent, use the same path with two choices w,a
at the i end and v,c at the j end, all satisfying the same
distinctness conditions. Eliminating the normal gives

    S(w,v) S(a,c) S(a,v) S(w,c) = +1.                         (2)

For example a,c can be the cyclic followers of the contact
slots in the two disjoint frames of §1. Extra neighbours
w,v need not have their own listed frame. Use (2) only when
the stated distinctions are known.

## 3. Projected orders as input

For a fixed direction Z write [u,v] for the sign of
det(u,v,Z), also the oriented area sign of the projections
onto Z⊥. In an ordered orthogonal frame (u,v,w),

    [u,v] = o(u,v,w) S(w,Z)          if w·Z ≠ 0.             (3)

This links signs observed in different projections by a
common orientation variable. If projected directions are
reported after reorienting towards Z, multiply their area
sign by S(u,Z) S(v,Z) to return to the original orientation,
provided those two components are nonzero.

There is also a local test before building the linear
system. Use F,G of §1, here with all six representatives
oriented towards Z and with strictly positive Z components.
From expansion of j in F,

    [a,j] = S(b,j) [a,b].

The determinants are nonzero. Similarly
[i,c] = S(i,d) [d,c]. The three-edge rule of
[057zd §3](../azimuth-order/057zd-five-untouched-bases.md)
gives

    S(a,c) = [a,j] [i,c].

Apply this also with the other choices of slot besides
i or j. A negative inferred sign requires projected angular
separation strictly greater than 90°, since the positive
Z components must be overcome. The same strict separation
holds at the actual contact i,j.

## 4. Propagating through an orthant

Consider an orthogonal frame F and two vectors x,y each
known distinct from all its three axes as rays. Their
supports in F have size at least two, so they intersect.

    x·y = Σ over f in F of (x·f)(y·f).

If the signs of both factors are known at every term
without a required zero, and their products all have the
same sign, then x·y is nonzero with that sign. This works
even if some factors with assigned signs are actually
zero. At least one term is genuinely nonzero by the
support condition. A required zero at x,y would contradict
this rule.

Thus after elimination one can gather all constant signs,
propagate the orthant rule through every frame, and test
the new equations for consistency again. Early termination
only weakens the test. The rules require no assumption that
all geometric bases are listed.
