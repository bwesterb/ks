# Three pairs of marks and a thirteenth unknown ray

**Geometric lemma, by hand.** In each of three planes with
normals defined over K, specify one ray or a perpendicular pair
of rays. Suppose all the specified rays are distinct and outside K.
If every two groups have a perpendicular contact, all the rays
of the three groups together have degree at most **two** over K.

**Application, computer-assisted.** In the completion theorem of
[072g](072g-twelve-unknown-rays.md), **thirteen unknown rays still
cost at most degree 32**. This includes the same qualification
about the original placement in case of a moving pair of loose
bases. Any other moving component needs at least fourteen rays.

## 1. Three planes

Allow a positive definite metric over K. A plane is a vector
plane through the origin. If two contacting groups use the same
plane, a contact with a pair there would identify one of the
other group's rays with a member of that pair. The only other
possibility is that the two groups are singletons. Their rays
are then a perpendicular pair. The third group must have two
rays, each perpendicular to a different singleton, since the
common normal of the singletons is over K. This makes a
four-cycle, impossible. Thus the planes are different.

Write p,q,r for unit normals, with the normalization used only
for calculations. Each two normals have nonzero dot product.
Otherwise the orthogonality equation between those planes
would factor into two linear equations over K, one of which
would put its ray over K. More precisely the restricted
bilinear pairing has rank one. The equations along each edge
therefore give projective isomorphisms over K as in
[049h §1](../fields/049h-linear-relations.md).

Choose one contact between each two groups. Go round the three
groups. At a group we either use the same slot twice or change
to its perpendicular mate. Two repetitions and one change would
make a four-cycle. Three repetitions would give an orthogonal
triple of three marked rays of degree at most two together,
by the cubic determinant argument of 072g §1. Any unused mates
are recovered with their K-normals. In the application to 072g
this last case has already been removed.

Suppose then that at most one group repeats. Call its normal p
if there is a repetition. Put Πₚ for orthogonal projection onto
p⊥, and likewise at q,r. The return map to the first plane is
projective. Its fixed point at the actual slot gives a nonzero
quadratic equation unless the map is the identity. We show
that identity is impossible.

For clarity, track the incoming ray at each group. When we
change slots, the next incoming ray is the projection of
the present incoming ray onto the next plane. Indeed it must
be perpendicular to the present outgoing ray, and the normal
of the next plane determines it. Thus the full product with
three changes is represented by

    L = Πₚ Πᵣ Π_q  on p⊥.

With a repetition at p, first apply a quarter turn J of p⊥
to compensate for staying on the same slot. The product is
then represented by LJ. Both maps are defined projectively
over K since one can omit all normalizations.

With a repetition an identity would give L proportional to J.
Take a unit x perpendicular to p and q. Then

    x·Lx = |Πᵣx|² > 0,

since r is not perpendicular to p. This excludes the quarter
turn. With three changes an identity would give L = λI. Each
projection between the two-dimensional planes has norm one
and absolute determinant the absolute dot product of the
normals, strictly less than one. Thus |λ| < 1. On the same x,

    (1−λ)x = (r·x) Πₚr.

So Πₚr is perpendicular to q and q·r = (p·q)(p·r).
The identity property holds cyclically by conjugating by the
invertible projection between planes. We obtain also
p·r = (q·r)(q·p), impossible since p·r is nonzero and
|p·q| < 1. This proves the lemma.

## 2. Applying the lemma

Use the notation of 072g. Suppose a connected component U of
the non-K rays has thirteen members. In addition to the earlier
reductions, perform either of the following whenever possible.

* An unmarked vertex at the centre of two bases with marked
  leaves gives five rays over an extension of degree at most
  four, by [072f §1](072f-three-conics.md).
* Regard each crossing pair as one group and each remaining
  mark as a singleton. Join groups when some two of their
  members are perpendicular. A triangle of groups puts at
  least five rays over an extension of degree at most two.
  Indeed the normals of the groups are the contacts with
  the rest of the system, so §1 applies. At most one group
  repeats a slot, since an internal basis of marks would
  already have been removed.

In either case at most eight unknown rays remain. Apply 072g
at the new field. The product of costs is at most 4·8 = 32.

Run the extended [checker](components.cpp) from this directory.

    g++ -O3 -std=c++20 -DKS_INTERIORS=13 -DKS_MINIMUM_TWO ../interior/generate.cpp -o /tmp/shapes13
    g++ -O3 -std=c++20 -DKS_COMPONENTS=14 components.cpp -o /tmp/components14
    /tmp/shapes13 | /tmp/components14

The new reductions are enabled only from thirteen on, so the
earlier output is unchanged. For thirteen vertices there are
200,139 graphs including disconnected graphs. There are
1,711,098 graph/matching choices reaching the marking stage.
After the two additional reductions 12,993,438 markings need
the tests of 072g §2. Exactly 305 pass. All are generated
from one mark and the contacts. Here are the degree bounds
from 072g §3, as reported by the checker.

| Degree bound | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|
| Markings | 23 | 230 | 36 | 12 | 4 |

There is no leftover case. With at most thirteen unknown rays
in total, earlier reductions also cost at most 32 together.
Adjoining three rays in degree two leaves at most ten, costing
at most sixteen. Adjoining at least five in degree four costs
at most 4·8. The only earlier component potentially costing
sixteen has size nine, leaving at most four rays in degree
at most two. The other products are bounded directly by the
table of 072g. The motion argument of 072g §7 now applies
through thirteen as well.
