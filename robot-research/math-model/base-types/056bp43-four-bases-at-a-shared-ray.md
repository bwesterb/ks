# Four further bases at two bases sharing a ray

Let A,B be distinct orthonormal bases of real rays in
dimension three sharing the ray X. A contact across two
disjoint bases means a perpendicular pair with one member
in each. It is unique if present.

Take a family of further bases C disjoint from A and B
and from one another. Require every C to contact both A
and B, and every two of the further bases to be in contact.
Say C **uses X** if one of its members is perpendicular to X.
It then contacts both A and B by the same perpendicular pair.

**Theorem, hand proof.** At most **four** of the further
bases avoid using X. Suppose also that no orthogonal triple
consists of a member of A or B other than X and one ray
from each of two further bases.

* If four avoid using X the arrangement of these six bases
  is unique up to relabelling and an orthogonal map. In X⊥
  the two perpendicular pairs have nearest squared cosine
  **9/10**, and the two targets in A and B of each further
  basis have squared cosine **1/10**.
* In that case no further disjoint basis can be in contact
  with all six, even allowing extra triples with the new basis.
  Thus if there are five or more further bases,
  **at most three** can avoid using X.

The extra hypothesis is automatic if the four mates of X
in A and B occur only once each among all geometric bases.
It is also automatic in a list without transverse triples.
For example, among seven bases whose sole missing contact
is an intersection at X, at least **two** contacts have
repeated witnesses even allowing transverse triples away
from the four mates.
This conclusion uses no classification of sign matrices.
Under the stronger hypothesis excluding all transverse
triples, [057e](../frame-cliques/057e-seven-dense-frames.md)
and [057g](../frame-cliques/057g-four-more-bases.md) already
give the unique seven-base pattern and three repeated
witnesses at X. The six-base result above determines a
different rigid arrangement and explains directly why
it cannot extend to such a seven.

## 1. An eight-cycle of signs

Consider only bases avoiding use of X. Let a,b be the rays
of A,B supplying the two contacts, with unit orientations
chosen once for all. Write X also for a unit vector on X.
The rays in C hit by a and b are different, since otherwise
their common normal X would occur in C. Write the two
rays of C as

    X × a + t X,     X × b + s X.

Both coefficients exist and are nonzero. A horizontal or
vertical ray here would coincide with a ray of A or B.
Perpendicularity gives

    t s = −a·b.

Join the four signed labels (a, sign t) on the A side
to the four (b, sign s) on the B side according to this
equation. There are two neighbours per vertex. This is
one eight-cycle since the product of the four signs of
the entries in the two-by-two transition matrix in X⊥ is
negative. Following the four choices of (a,b) around their
square reverses the initial sign.

**Two bases in contact cannot use the same signed label.**
To see this on the A side choose the first axis on a, the
third on X, and the rays of B in the first two coordinates
proportional to (1,h) and (−h,1), where h > 0. Put the
B target of the first basis first, reflecting an axis if
necessary. This may change both signs on the A side together.
Up to scaling the first basis has columns

    P(t) = (0,1,t),
    Q(t) = (−h t,t,−1),
    R(t) = (−1−t²,−h t²,h t).

If the second basis has the same B target it has the same
form with parameter u. When t u > 0 the three diagonal
dot products are positive and every off-diagonal zero
would require t = u. But that gives a common ray P(t).

With the other target the second basis has P(u) and

    Q′(u) = (u,h u,−h),     R′(u) = (−h(1+u²),u²,−u).

Again any zero involving P requires t = u. The other
four products, writing D = 1+h², are

    h,                t(h²+D u²)+u,
    −u(1+D t²)−h² t,  h(1+t²+u²−tu).

None vanishes for t u > 0. Interchanging A,B proves the
claim on the other side.

The bases must therefore give a matching in the eight-cycle.
This proves the upper bound four, without the extra hypothesis.
More generally, without assuming contacts between the further
bases, those using any one signed label form a set of pairwise
missing contacts.

## 2. Equality

A perfect matching of the eight-cycle uses opposite choices
of (a,b) in the two-by-two table, both signs for each choice.
After relabelling, two bases have the form P,Q,R just given.
The other two have the same form rotated by 90° in the first
two coordinates. Take their parameters in alternating order

    x, y, −z, −w,       x,y,z,w > 0.

The bases at x and −z must contact by their R rays.
The other off-diagonal contacts require equal parameters.
A contact between their P rays would give a triple with a,
and between their Q rays a triple with b, precisely the
extra hypothesis. The same applies to y and −w. Thus
for both opposite pairs, here written (x,z),

    (1+x²)(1+z²) = h² xz (1−xz).                             (1)

In particular 1/D < xz < 1 and similarly for yw.

Now consider consecutive entries in the cyclic list of
**magnitudes** x,y,z,w. The matrix of dot products from
the unrotated basis at t to the rotated one at u is

    t u               −h u−t               h t u−1−u²
    h t−u              1                  −t(1+D u²)−h u
    1+t²+h t u         u(1+D t²)−h t       h(t²−u²+h t u).

For t,u of equal signs read the magnitudes in that order.
For opposite signs reverse the order. The zero needed in
this matrix therefore gives one of the following three
possibilities on every consecutive pair (x,y), read cyclically.
Put U(y) = y + 1/y.

    I       y ≥ h x
    II      h x = U(y)
    III     y = h x/(1+D x²).

The first includes the positive solution of y²−hxy−x² = 0.

### Propagating the three possibilities

Equation (1) is equivalent to

    h² x = (1+D x²) z + (1+x²)/z.                              (2)

After a step III this gives

    z < h y = z + (1+x²)/((1+D x²) z) < U(z).

Thus the next step is again III. After a step I we have
h y ≥ h² x > U(z) by (2), also forcing III. Going round
the circle leaves only four steps II or four steps III.

For four steps II subtract opposite equations.

    h(x−z) = (y−w)(1−1/(yw)),
    h(y−w) = (z−x)(1−1/(xz)).

Both parenthesized factors on the right are negative,
so x = z and y = w. Then h x y = 1+x² = 1+y², giving
equal magnitudes throughout.

For four steps III replace every magnitude t by
1/(√D t) and reverse the circle. This gives four steps II.
Both new opposite products are again less than one by (1),
so all magnitudes are equal here as well.

Let m be the common **squared** magnitude. In case II,
h = (1+m)/m, so (1) gives m = 1/2 and h = 3. In case III,
m = (h−1)/(1+h²). Substitution into (1) gives
(h−3)(h²+1) = 0, so h = 3 and m = 1/5. Interchanging A
and B takes this back to m = 1/2 by |ts| = 1/√10.
This proves the rigidity and the angle assertions.

## 3. An explicit example and no seventh basis

For integral coordinates use the metric diag(2,2,1).
Keep the coordinate axes as A. Take B through the third
axis X with its other rays (1,3,0) and (−3,1,0). The four
further bases are the two triples

    (0,1,ε),     (−3ε,ε,−2),     (−1,−1,2ε),     ε = ±1,

and their two rotations by 90° in the first two coordinates.
These are the solutions of §2. Direct products verify all
contacts and no transverse triple. In particular this
attains four.

A seventh basis contacting all six and disjoint from them
would use X by §1. Write its horizontal ray as (−v,u,0)
and the two other rays as (u,v,t) and (u,v,t′), with

    t t′ = −2(u²+v²).

Both u,v are nonzero by disjointness. A horizontal hit on
one of the four triples requires either an already occupied
horizontal ray or v = ±u, by the displayed coordinates.

First suppose v ≠ ±u. To hit both unrotated triples, t,t′
must meet the following set and its negative.

    L = {−2v, −3u+v, u+v}.

If one slot hits both, two entries sum to zero. This requires
v = −3u or v = u. Otherwise the product of two entries of L,
possibly equal, must be 2(u²+v²). Trying the three squares
and three products gives v/u in {1,−1,−7,1/2}.
For example the mixed product (−2v)(−3u+v) gives
(u−v)(u−2v) = 0. The other mixed products give positive
definite quadratic forms.

Thus v/u belongs to {1,−1,−7,1/2,−3}. The rotated triples
require −u/v in the same set. These are compatible only
at v = ±u, contrary to the assumption.

Finally a rotation reduces the diagonal possibilities to
u = v = 1. The horizontal ray misses the rotated triples,
whose slope sets are {2,−4,0} and {−2,4,0}. With t t′ = −4
this forces {t,t′} = {2,−2}. Both rays already occur in
the unrotated triples, contradicting disjointness.
