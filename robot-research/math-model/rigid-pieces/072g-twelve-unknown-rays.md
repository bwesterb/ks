# Finishing a minimum system with at most twelve unknown rays

Take a **minimum-cardinality** real KS system X in dimension three,
using its full perpendicularity graph. Thus n ≤ 31 by the
[integer example](../../experiments/local-minimality/ck31.txt).
Fix a field K inside ℝ. We allow a positive definite metric with
entries in K. A K-ray has a nonzero representative over K.
Count projective coordinates, never the lengths of unit vectors.

**Completion theorem, computer-assisted.** Suppose all but at most
k ≤ 12 rays are over K. Keep those K-rays fixed. Arbitrarily close
to this placement there is a placement with exactly the same graph
over an extension of K of degree at most the following number.

| k | 0–2 | 3–4 | 5–7 | 8 | 9–11 | 12 |
|---|---:|---:|---:|---:|---:|---:|
| Degree | 1 | 2 | 4 | 8 | 16 | **32** |

The bound applies to the **original placement itself** with just
one possible exception. The exception requires two bases joined
by a single extra perpendicular pair. Their four other slots each
have one contact with the remaining rays, and every such contact
outside the six is **forced to one on the remaining rays**. The
two bases can be varied keeping that remainder fixed. Even then
the projective coordinates of X have transcendence degree at most
one over K. This exception requires n ≥ 30.

**Motion test.** In any continuous motion preserving the right
angles of X, in any moving frame, a connected component of the
varying rays has at least **thirteen** members or is precisely
such a six. There can be at most one such six. Here use the
original edges and include the original placement in the motion.
The assertion also applies to subintervals on which the full
graph stays the same.

**Intrinsic field.** Let S be *any* subset of at least seven rays
omitting at most twelve. Let L be the field of squared cosines
within S and F the one for X. Then

* the transcendence degree of F over L is at most one,
* outside the exception **[F:L] ≤ 64**,
* even in the exception one may retain S exactly, with the
  same graph on X, and achieve the same degree bound for the
  resulting field.

Indeed [070a §4](../gram-modules/070a-hitting-odd-cycles.md)
places S with metric over an extension of L of degree at most
two. If S contains a simple cycle longer than three, §3 there
saves that factor two. These statements require no choice of a
particular island, cut or generating set. In particular any
nineteen rays suffice at order 31.

## 1. Keep enlarging the field

Write U for a connected component of the non-K rays and R for
its complement in X. Only the neighbours of U in R have to be
K-rays. Other components will remain fixed when we vary U.
Mark a vertex of U if it has a neighbour in R. There is then
exactly one such neighbour, since two K-neighbours determine
a K-ray. Call it the contact. Several marks can have one contact.

All vertices have degree at least three, and every vertex lies
in a basis, by restoration after deletion. Thus the internal
minimum degree is at least two, all internal degree-two vertices
are marked and |U| ≥ 3. There are at least three marks by
[051](../connectivity/051-cuts-and-types.md). Indeed a cut of
at most two edges contradicts connectivity after deleting one
vertex and one edge. Here R has more than one vertex, in the
small component cases of interest, since n ≥ 20 already by
[057zzg](../large-stars/057zzg-always-assign-zero-on-23.md).
There is no four-cycle since any two rays have just one common
perpendicular.

We use the following reductions whenever they apply. In each
one, adjoin the indicated coordinates to K and start over on
the smaller set of unknowns.

1. With **every vertex marked**, the whole component has degree
   at most two by [049h](../fields/049h-linear-relations.md).
   With **one unmarked vertex**, the degree is at most four by
   [072d](072d-one-ray-off-the-planes.md). In the latter case
   at least five vertices disappear. The unmarked vertex needs
   three neighbours, and minimum internal degree two on four
   vertices would give a four-cycle.
2. With **a wholly marked internal basis**, its three members
   together have degree at most two. To see this, each lies
   in its fixed contact plane. Along an edge the two plane
   parameters are related by a projective isomorphism over K
   by 049h §1. Propagate from one member to the other two.
   Their remaining perpendicularity gives a quadratic equation.
   It cannot be an identity, since then three linear homogeneous
   representatives on the parameter line would be pairwise
   perpendicular at every real parameter. Their determinant
   would be a nowhere-zero homogeneous cubic on the circle.

From now on U has at least two unmarked vertices, and every
internal basis has an unmarked vertex. Every unmarked vertex
is in an internal basis. Any basis meeting both U and R uses
two marks and their common contact, since no vertex of U
has two neighbours in R. Its edge in U has no common internal
neighbour. All these crossing bases give a **matching** covering
every vertex outside the internal bases. A marked vertex has
only one possible mate with its contact.

## 2. Which marks have to be blocked?

A colouring of R blocks the marks whose contacts are selected.
Consider every mask of blocked marks, requiring just that both
ends of a crossing pair have the same bit. Additional equalities
between contacts are deliberately relaxed. Call a mask **bad**
if there is no independent selection in U avoiding the mask
and meeting

* every internal basis,
* every crossing pair with both bits clear.

Every colouring of R must give a bad mask. Conversely every
vertex of U must be essential for at least one bad mask. Indeed
colour X after deleting this vertex. Its restriction to R gives
a bad mask which can be repaired in U with the vertex absent
and the bases containing it dropped. We retain all other pairs
and basis requirements.

The following tests on the family of bad masks are necessary,
with m = |U|.

* For m ≥ 8, no mark occurs in every bad mask. The contact can
  be zero on R of size ≤ 23 by
  [057zzg](../large-stars/057zzg-always-assign-zero-on-23.md).
* For m = 12, every mark occurs in some bad mask, and every two
  marks are simultaneously absent in some bad mask. R has size
  at most 19, so use [051e](../connectivity/051e-integer-forced-zero.md)
  and [051c](../connectivity/051c-sharp-two-zeros.md) for distinct
  contacts. For a common contact use 057zzg again.
* For m = 11, take any two marks i,j with a common neighbour in U.
  Their contacts are distinct by absence of four-cycles.
  They cannot both be absent throughout, by
  [051s](../connectivity/051s-at-most-one-zero.md).
  Nor can a third mark h have **both** pairs {h,i} and {h,j}
  meeting every bad mask. Each such pair would forbid 00
  in R. Its contacts are different since a single one cannot
  be forced. This gives two distinct forbidden pairs on at
  most twenty rays, contrary to
  [051f](../connectivity/051f-two-zero-equality.md).

## 3. A degree count for a single starting mark

Give a starting mark a homogeneous representative of degree
one, using a K-basis of its contact plane and projective
parameter [s:t]. The external contacts have degree zero.
Whenever a vertex has two available neighbours give it their
common normal, of degree at most the sum of their degrees.
This means cross product followed by inverse metric. Decrease
the stored degrees whenever a cheaper construction becomes
available. Every finite value comes with a construction by
these steps, nonzero at the original parameter by distinctness.

If all members of U have been obtained, take d to be the
maximum sum of the final degrees on the ends of an internal
edge. **The component field has degree at most d over K.**
Indeed all internal right angles now have equations of degree
at most d and the external contacts are linear in individual
representatives, also of degree at most d. At least one of
these equations is a nonidentity. Otherwise cancel common
factors in each homogeneous representative and let the starting
mark run over its whole projective line, keeping R fixed. The
vectors can be taken nowhere zero on the real parameter line
since a real projective zero gives a common linear factor.
The equations continue across all exceptional points.

A collision would contradict minimum cardinality since the
smaller image would be uncolourable. Thus the starting ray,
which has three neighbours, describes a closed loop with
reversed sign, impossible by [072e](072e-orienting-every-ray.md).
The parameter satisfies the asserted degree bound, as do
all projective coordinates together.

## 4. Small graph check

From this directory run with a C++20 compiler and assertions.

    g++ -O3 -std=c++20 -DKS_INTERIORS=12 -DKS_MINIMUM_TWO ../interior/generate.cpp -o /tmp/shapes
    g++ -O3 -std=c++20 components.cpp -o /tmp/components
    /tmp/shapes | /tmp/components

The [generator](../interior/generate.cpp) grows all square-free
graphs by adding a vertex of minimum degree. Deleting a
minimum-degree vertex supplies the reverse step. It keeps one
copy per key, which encodes an actual vertex ordering, so
different isomorphism types cannot coalesce. It outputs graphs
of minimum degree at least two at every order through twelve.
The use of minimum degree concerns the **new** graph only.
All smaller layers include lower degrees.

The [check](components.cpp) takes the connected ones, lists the
internal triples, tries every matching of edges outside those
triples covering the remaining vertices, then every set of marks
as in §1. It branches on an available vertex in a remaining
unhit basis or pair, forbidding that vertex's neighbours. As
a shortcut it first blocks every mark outside the crossing
pairs. For a fixed pattern on crossing pairs this can only
make extension harder. Hence if there is any bad mask with
such a pattern, the maximally blocked mask is bad too.

Here are counts by order. The second column includes the
disconnected graphs. The third counts graph, matching and mark
choices after §1, the fourth those passing all of §2. The
next four columns are counts in the fourth column according to
the best d of §3. The last column needs the separate arguments
in §5. No other degree bounds occur.

| m | Graphs | Markings | Pass | 3 | 4 | 5 | 6 | Left |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 5 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 6 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 1 |
| 7 | 10 | 12 | 1 | 0 | 1 | 0 | 0 | 0 |
| 8 | 30 | 105 | 0 | 0 | 0 | 0 | 0 | 0 |
| 9 | 116 | 834 | 1 | 0 | 0 | 0 | 0 | 1 |
| 10 | 546 | 9410 | 25 | 11 | 13 | 0 | 0 | 1 |
| 11 | 3162 | 92862 | 24 | 13 | 8 | 2 | 1 | 0 |
| 12 | 22849 | 1224209 | 390 | 81 | 273 | 26 | 9 | 1 |

The output rows give m, graph6, mark mask, each crossing pair
as a mask, then a vertical bar and all bad masks. Bit i is
vertex i, numbered from zero.

## 5. The four remaining markings

All the conic calculations of [072f](072f-three-conics.md)
apply with our metric. For their polynomial identities one can
first use a real isometry to the standard metric. For constructions
over K replace cross products by normals as in §3.

**Twelve, K@Q?WkiST@WB.** A hexagon in order 6,7,9,11,10,8
has third slots 5,3,1,0,2,4. The crossing pairs 05,14,23
would give all three opposite contacts, impossible by
[060m](../holonomy/060m-opposite-slots.md).

**Ten, IG?Gc?]wW.** Vertices 8 and 9 are perpendicular.
Through each there are two bases with marked leaves. By
072f §1 the first axis is on two different conics, giving
degree at most four. The second lies on its own nonsingular
conic and on the line perpendicular to the first, so needs
at most a further quadratic. Each leaf is recovered from
its axis and its contact. The total degree is at most eight.

**Nine, H@Q@aUF.** Vertices 6,7,8 form a basis, with further
bases on them using marked pairs 23,14,05 respectively.
A mask is bad precisely when two or more of these pairs
are fully blocked. The contacts within one pair are distinct
by uniqueness of the common perpendicular. If two pairs
shared a contact then giving it zero in R would unblock both,
impossible. Thus all six contacts are distinct.

Here we make the degree bound in 072f explicit. Parametrize
the first two axes as X(s),Y(t) as in that proof. With C the
third conic and the cross product interpreted as a normal,
the equations

    P = X(s)·Y(t) = 0,       Q = C(X(s) × Y(t)) = 0

have separate degrees (2,2) and at most (4,4). The
parametrizations are defined over K, and each parameter is
the slope of a marked leaf. Use charts finite at this solution.
By 072f §3, P does not divide Q. No factor of P is univariate,
since the three coordinates of each parametrization are a
basis of binary quadratics.

Choose an irreducible factor H of P vanishing at the solution.
If H divides Q, it is linear in at least one of s,t, say t.
The coefficient of t cannot vanish at the solution, by
coprimality with the constant term over K[s]. Thus t is a
rational function of s, and so are all nine rays. For the third
axis take the common normal, and recover the last two leaves
by their contacts. All expressions are defined at our parameter,
so they are defined generically. The orthogonality identities
hold throughout this rational family. As in §3, the initial
leaf would reverse on a closed loop. This is impossible.

Thus H and Q are coprime. Their resultant in t is nonzero
and has degree at most 2·4+4·2 = 16 in s, by expanding the
Sylvester determinant. The specialization H(s,t) at the given
s is not identically zero by primitivity. For clarity, write
p for the minimal polynomial of this s and e for the degree
of t over K(s). The resultant is divisible by p to **at least
power e**. Modulo p the two polynomials in t have a common
factor of degree e, namely the minimal polynomial of t.
The combinations represented by the Sylvester matrix all
vanish modulo that factor, so its rank drops by at least e.
Row reduction modulo p and lifting the operations gives the
divisibility by pᵉ, since the determinant of the operations
is prime to p. This also handles a drop in leading degrees.
Consequently [K(s,t):K] ≤ 16. The axes and leaves are
recovered over this field.

**Six, EKYW.** The bases are 124,035 with the extra pair 45.
All four marks 0,1,2,3 must be blocked. R therefore forces
all four contacts to one, so |R| ≥ 24 by 057zzg.
Apply the [binary quartic of 057zzr](../large-stars/057zzr-two-bases-over-a-field.md).
Its proof only requires different contacts *within* each
of the two pairs. Between pairs a contact may repeat. Indeed
the conic of each axis is formed using only its own pair of
contacts. Orthogonality of the axes is the only remaining
condition on the two conics. Any solution with coincident
labels would still be uncolourable because all four marks are
blocked, and is excluded by minimum cardinality.

It follows that any isolated solution has degree at most two,
and solutions of degree at most two are dense among the others.
In the latter case one conic parameter can be chosen in K and
then only a quadratic equation on the other conic remains.
Taking that first parameter as given, even an arbitrary original
solution costs at most a quadratic beyond it.

Two disjoint components of this form cannot occur. There are
no edges between them. Delete both, leaving at most 19 rays.
Give one contact of each zero simultaneously by 051c if they
are distinct and by 057zzg if they coincide. Both components can then be restored.

## 6. Multiplying the costs

Process any applicable reduction, postponing the six in §5
until the end. Enlarging K can only shrink the set still to
do. If some members of a postponed component are now known,
apply the earlier reductions to whatever remains. An extra
unknown never needs to be introduced.

The possibilities, listed as (at least this many rays removed,
at most this degree), are covered by

    (3,2), (5,4), (7,4), (9,16), (10,8), (11,6), (12,6).

This includes the final six with cost (6,2) for the placement
one can choose. Starting at 1 for k = 0 and taking the maximum
product for total size at most k gives

    1, 1, 1, 2, 2, 4, 4, 4, 8, 16, 16, 16, 32.

Approximation is used only for the last, non-isolated six.
It preserves the exact graph in a sufficiently small neighbourhood
since the original nonzero inner products must stay nonzero.
A non-isolated six really does allow a motion by the quartic
description of 057zzr. All other steps used the original
projective coordinates.

## 7. Continuous motions

First the exceptional six, if present, is unique even as a
pattern in the original graph. Call a basis loose if all its
rays have degree three. Its rays are private, and two loose
bases have at most one contact. Indeed two edges would give
a four-cycle. There cannot be a path of three loose bases.
Delete all three and give zero to the outside contact of
the remaining slot of the middle basis, possible on at most
22 rays by 057zzg. In each end basis choose the slot touching
the middle basis, and in the middle choose its remaining slot.
This colours the whole graph. So two different pairs of
touching loose bases could neither overlap nor be joined by an
edge. They are then excluded by the two-component argument
at the end of §5.

Now take a connected component U of varying rays with at most
twelve members. Outside neighbours of U are stationary. Take
the countable field generated by their coordinate ratios
and the metric, then include all real elements algebraic over
it. Call the resulting countable field K. For **each** varying
ray x in U choose a time when x is outside K, possible by
continuity and nonconstancy. Use the connected component
of x among the non-K rays at that time. It is contained in U.

For this application keep using the original graph, even if
additional right angles appear at isolated times. The graph
and colouring tests of §§1–4 use only that graph. All the
geometric constructions still apply to the prescribed edges.
The no-collision property holds for every placement of those
edges, and all degree reductions on these rays would put them
in K. Hence x must belong to the six of §5. By uniqueness,
this is the same six for every x. Since it is contained in U,
equality holds. This proof does not assume that all the rays
which vary do so at once.
