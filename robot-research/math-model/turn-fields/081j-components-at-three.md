# Connected unit rays fix the C turns

Assume only that A is connected in the rank-four rational
setting of [081h](081h-two-forests.md). In particular we make
no assumption on how many C rays touch A. Take the graph
induced by **C and W**, including extra pairs.

**Theorem, by hand.** At every C pivot the denominator of
4 cos² θ−2 is a positive power of three. Up to inversion and
sign every doubled phase is a power of

    (1+2√−2)/3.

Each component on C and W has its own orthonormal coordinates
in which its representatives of squared lengths 2 and 3 lie
in ℤ[1/3]³. In these coordinates every A neighbour in the
original system is a coordinate axis. Every C with such a
neighbour is a face diagonal. Include also the D members of
WCD bases of this component with squared length six, still in
ℤ[1/3]³.

The local coordinates for two components need not be the same.
This proves part of the denominator restriction of
[081i](081i-connected-unit-rays.md) with its entire second
hypothesis removed.

## 1. How a component meets A

Call an A,C frame a contact. An ACC basis counts as one.
For any prime q ≡ 5 modulo 24 dividing the B label, all the
contact frames of a single C,W component have distance zero
from one another at q. Indeed its C and W transitions are
integral by 081h.

The unique path between two distinct such frames through the
A row therefore uses only 45° turns. One turn is impossible,
since it would compare two C rays, with squared cosine a
rational square. Three or more are impossible by the same
test on two A rays. Thus we get two turns, with an intermediate
AA frame. In particular at the contacts the A rays are
distinct and pairwise perpendicular, and the contacts are
at distance zero from one another at **every odd prime**.
In the intermediate coordinate frame the contacted C rays
are face diagonals, as in 081i. With three contacts the
three A rays give a single basis. With one contact put its
A ray on an axis and its C ray on a face diagonal, putting
the other C on the complementary diagonal if present.

## 2. A prime different from three would give a colouring

Suppose a prime p > 3 divides a trace denominator at C.
By rank one, all transitions at C have positive length at p.
At W they are integral. Between two C pivots separated by
one W pivot the two lengths add, since the C rays at W have
squared cosine 1/4, with 1−1/4 a unit at p. This uses exactly
the rank-one matrix calculation of [081h §2](081h-two-forests.md)
for D,W, now with C in place of D. Consecutive C pivots
also add by [080](080-integral-turns-in-every-ring.md).

Hence the C,W graph is a **forest**. In fact there are no
triangles within it by the allowed basis types, so a cycle
would give a ring with at least one positive step and no
cancellation. Also each component has **at most one contact**
with A. Two distinct contact frames joined through C,W would
give a path of positive length between them, contradicting §1.
For the path one can use the incidence graph, taking just
C,W and their incident frames. An ACC basis subdivides the
edge joining its C members. Any path between different
contacts has a C pivot.

Now select all rays of one index on A and B, as in
[081c](081c-equality-at-five-classes.md), and put every D at
zero. This meets AAA and ABB and respects pairs there. In a
C,W tree the remaining internal constraints are at most one
per edge, with exactly one required on each W,C edge of a
WCD basis. A component with no contact can be two-coloured
along all its edges. For a single extra A,C pair prescribe
zero on its C and proceed the same way. For an ACC contact
delete its CC edge. Give the two ends both zero if A was
selected, otherwise give one of them one and the other zero.
They belong to different trees, so extend separately along
edges. This gives a colouring, a contradiction.

At two the norm-one phase in ℚ(√−2) has integral trace since
the extension is ramified. At three the positive exponent is
guaranteed by 081h. For the phase formula, the displayed
generator has norm one and trace denominator three. Align the
sign of the valuation above three by inversion. Dividing by
the appropriate power of the generator gives a phase with
integral trace at all primes, hence a root of unity. Only
±1 occur here. This is the C calculation of
[110f §1](../arithmetic-cells/110f-twelve-pentagons.md).

## 3. Local coordinates

Start with any contacted frame in the coordinates of §1.
With no contact, start at a WCD basis using a body diagonal
and a perpendicular face diagonal. Such a basis exists if
there is W, and a C with no A neighbour must also be covered
by WCD. In every case the starting unit frame has coordinates
integral in an extension of each valuation at p > 3.
All transitions through the component preserve this, by §2
and the W turns. This includes reaching all its WCD bases.

The representatives are rational in the chosen coordinates.
For §1 the unit axes of an AA frame are rational. At a single
contact one can put a rational unit A and a rational C
of squared length two in the indicated positions by the
orthogonal map matching them and their cross product. The
same construction works for W,C when there is no contact.
All representatives of the prescribed lengths are integral
at two by the primitive-vector argument of
[110e §1](../arithmetic-cells/110e-intrinsic-primes.md).
Thus all denominators use only three.

This places each such component in the explicit tree of
[110b](../arithmetic-cells/110b-powers-of-three.md). It
does not by itself control the B,D pairs or the contacts
through D between different components.
