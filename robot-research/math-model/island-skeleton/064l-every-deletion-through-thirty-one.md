# All the ones of any deletion determine the field up to one square root

Let X be a ray-critical uncolourable family of at most 31 distinct
real rays in dimension three. Keep all perpendicular pairs and all
geometric bases. Delete **any** v, take **any** colouring of the
remainder and call its set of ones S. For unit representatives put

    c(x,y) = (x·y)²,             t(x,y,z) = (x·y)(y·z)(z·x),
    L = ℚ(c(x,y) on S),          E = L(t(x,y,z) on S),
    F = ℚ(c(x,y) on X).

**Theorem.** S spans three-space. S and v generate all of X by
taking common perpendiculars present in X. Moreover

    [F:L] ≤ 2.

There are **at most two labelled completions with the actual rays
of S fixed**. When the deleted ray has two or more neighbours in S,
there is just one. In general we have the following alternatives.

* If S generates X, then F = E. A square root, if needed, comes
  from a sign on S.
* Otherwise E = L. The only possible extension comes from finding
  v by a **binary quadratic** over L. A nonsquare discriminant gives
  exactly two completions fixing S, and both have the required graph.

Consequently any smallest real system with a unique labelled
placement up to isometry has **F = L for every such choice**.
In general, if F has finite odd degree over ℚ, the same equality
holds. In particular if one selection has rational internal squared
cosines, F is rational or real quadratic.

The new input is the computer-assisted
[059e](../pair-components/059e-twenty-through-thirty-one.md).
No restriction on basis multiplicity, number of missed bases,
orientation of S or maximality of S is needed.

## 1. Generation

Let R be the closure of S and v. It meets every basis. If it is
proper, [064j](064j-twelve-from-any-deletion.md) gives |R| ≥ 12
by hand, while 059e gives at least twenty outside rays. This is
impossible through order 31.

Call members of S perpendicular to a ray its blockers. The deleted
ray v has at least one blocker, or else setting it to one would
colour X. All missed bases contain v. If v has two blockers it is
generated immediately.

If S generates, it spans. Starting in a plane one could only add
its normal and other rays in the plane, a colourable set. If S
does not generate, v has a unique blocker a. The argument in
[064k §1](064k-signs-after-any-deletion.md) gives a basis through a
whose two leaves are blocked by two other members of S. Those
members and a span by [064h §1](064h-a-small-field-without-a-cap.md).
So in all cases we can use coordinates in a basis chosen from S.

## 2. Signs or a missing axis

By [064k](064k-signs-after-any-deletion.md) we have [E:L] ≤ 2,
and E = L when v has only one blocker. Also E ⊆ F by
[049b §2](../fields/049b-the-field-of-squared-cosines.md).
Use [064h §1](064h-a-small-field-without-a-cap.md) to represent S
with its metric over E. Taking a common perpendicular uses linear
equations over the field of the given rays and metric. Thus if
S generates, F = E and fixing S determines all labelled rays.

Suppose S does not generate. At least one missed basis B has
**both mates of v blocked**. Otherwise set v to zero and choose an
unblocked mate in every missed basis. Distinct pairs in the same
plane v⊥ have no perpendicularities between them. These choices
would extend S to a colouring, a contradiction.

In any such B each mate has just one blocker. Indeed two blockers
would generate that mate, then generate v from the mate and a.
The mate differs from a since B is missed. Thus the axes of B have
three single blockers, say a,b,d respectively. These are distinct,
since a common blocker of two axes would be the third axis.

Use the actual representatives A,C,D of the three blockers in
the L-coordinates of S. For a candidate f for v, the second axis
is perpendicular to f and C. The third is along the projection
of C onto f⊥. It follows that

    f ∈ A⊥,        (f·C)(f·D) − (C·D)(f·f) = 0.                 (1)

The quadratic is nonzero at the common perpendicular of A,C,
since C·D ≠ 0. So v has at most two choices. Once chosen, the
generation from §1 is deterministic. This bounds the number of
completions with S fixed, even before testing the other edges.

Let Δ be the discriminant of (1) in any L-basis of A⊥. Then

    F = L(√Δ).

Indeed (1) and generation give one inclusion. For the other,
the coordinates of the actual root are in F by
[064i §3](064i-one-square-root.md), using that S spans and
E = L. Thus the discriminant is a square in F. This proof includes
a double root and a root at infinity. If the three blockers are
independent one can use the simpler radicand from 064h §4,

    (1−p−q−r)² − 4pqr,        p,q,r the three squared cosines.

## 3. When the ambiguity is genuine

For nonsquare Δ in §2 the nontrivial automorphism of F over L
fixes the positive definite metric and every labelled ray of S
in these coordinates. Apply it to all projective representatives.
The new root of (1) differs from v. Zero and nonzero inner products
are preserved, as are distinct rays. Hence the second completion
exists. The two labelled configurations have different squared
cosines because those generate F.

If several fully blocked missed bases are available, a nonsquare
Δ requires **all their quadratics on A⊥ to be proportional**.
They then share both roots. Two nonproportional forms already
prove F = L.

In the first case F = E, a quadratic extension also gives a second
labelled placement by [049d](../fields/049d-real-embeddings-and-one-generator.md).
Here the placement of S itself must change up to isometry, since
its signed triangle products generate E over L. These two phenomena
explain the assertion about labelled uniqueness. Neither requires
that F be algebraic over ℚ.
