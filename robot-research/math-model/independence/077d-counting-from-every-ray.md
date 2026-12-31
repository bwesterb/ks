# Counting independent selections from every ray

Take n distinct real rays in dimension three, each belonging to at
least one geometric basis. Let m count perpendicular pairs and α be
the largest number of mutually nonorthogonal rays. Write d and r for
degree and number of bases at a ray. An extra neighbour is one
perpendicular to the ray but in no basis with it.

Call a ray u exceptional here if

* r(u) = 1 and p = d(u)−2 is between three and six,
* on its p extra neighbours, joining two at distance **at most
  45°** gives a matching of exactly p−3 edges, plus isolates.

All these neighbours lie on the same projective circle. The angular
distance is the smaller angle between unoriented lines. Let D count
these exceptional rays.

**Theorem.** We have

    n(α−1) ≥ 8m − 12n − 2D.                                     (1)

In particular suppose thirty covered rays have no independent ten.
By [077b](077b-seventy-four-right-angles.md) and
[077c](077c-eighty-right-angles.md) the only remaining possibilities
are as follows.

| m | 75 | 76 | 77 | 78 | 79 |
|---|---:|---:|---:|---:|---:|
| D at least | 0 | 4 | 8 | 12 | 16 |

Each exceptional ray has an angular gap **strictly larger than
45° in a half containing at least three gaps**, contributing more
than 861 millionths of slack to the winner estimate of 077b.
There are additional positive terms in (1). In particular when
m = 75 and D = 0, the selections constructed below must have size
nine at **every** ray and no enlargement is possible at any one.

## 1. Independent selections on the planes through a pole

Take a ray x as pole and include x. For each u perpendicular to x,
the plane u⊥ contains x. Call the other rays there the arm at u.
Arms at distinct u have no ray in common. A ray of an arm at
distance t from x can be written

    cos(t) x + sin(t) a,

with a a unit vector perpendicular to both x and u. For distinct
arms at u,v the two unit vectors satisfy |a·b| = |u·v| < 1.
Thus **any rays within 45° on different arms are compatible**.

On one arm the only conflicts are disjoint perpendicular pairs.
In the whole circle u⊥ there are r(u) such pairs and p extra
neighbours. If x belongs to a pair omit this pair from consideration.
From each remaining pair take a ray nearest x, breaking ties either
way. Include every extra neighbour other than x within 45° of x.
Call the number obtained on this arm b(u,x). This gives

    1 + Σ_{u ~ x} b(u,x) ≤ α.                                  (2)

The use of closed angular intervals here is significant. The
only possible conflicts at equality were resolved within a single
arm.

## 2. Interchanging the counts

Now fix u and vary x among its neighbours. Write r = r(u),
d = d(u), p = d−2r. Let B be the number of pairs of the p
extra neighbours at distance at most 45°. Write J for the
number of choices of one extra neighbour and one perpendicular
pair in u⊥ with the extra neighbour at 45° to both pair members.
Then

    Σ_{x ~ u} b(u,x) = 4 C(r,2) + 2rp + 2B + J.               (3)

Two perpendicular pairs give four choices of pole, each receiving
one ray of the opposite pair. A pair and a single give one in
each direction, plus one in the tie case. Two singles contribute
twice when close.

Subtract 4d−12 from (3). The result is

    2(r−2)(d−r−3) + 2B + J.                                    (4)

For r ≥ 2 it is nonnegative, since d ≥ 2r. At r = 1 the
expression is 2(B−p+2)+J. Among p points on a circle of
length 180° at most three can be mutually farther apart than
45°. Deleting one endpoint of every close pair therefore gives
B ≥ p−3. Equality forces all B edges to be disjoint, since
two edges meeting at a vertex could be covered by one deletion.
Hence equality also implies 3 ≤ p ≤ 6.

Thus (4) is nonnegative except possibly at the D specified rays
and always at least −2. Summing (2) and (3) proves (1).

At an exceptional ray the p points form three groups, each a
singleton or a close pair. A close pair is consecutive on the
circle, since a third point on its shorter arc would have two
close neighbours. The three gaps between successive groups are
all greater than 45°. Inserting the two members of the unique
perpendicular pair can split at most two of these gaps. The
untouched gap has two extra neighbours at its ends, so it lies
in a half with at least three gaps. If there are four or more,
use the affine slack from 077b. For three, concavity gives a
strict lower bound on the slack of

    G(3) − f(45°) − 2 f(22.5°)
        = (2G(3) − G(2) − G(4))/2 > 0.000861,

using the four-gap check in [077](077-ten-on-thirty.md).

## 3. Extra terms, including a wider choice on each arm

One may add to the right of (1) the sum of (4) corrected by
adding 2 at each exceptional ray. These terms are nonnegative.
One may **also** add Σₓ max(Rₓ,Lₓ), as follows.

* For Rₓ take the rays other than x within 45° having no common
  perpendicular with x in the family. For each perpendicular pair
  among them retain just one, and count the remaining rays. All
  conflicts are disjoint pairs on the boundary. Indeed a conflict
  forces both angles to be 45° and the two projections to x⊥ to
  point in opposite directions. A conflict with an arm would put
  the new ray on that same arm, impossible by definition.
* For each neighbour u of x put
  c(u,x) = max_{v ~ x, v ≠ u} |u·v|. In the arm at u include
  additional extra neighbours at distances t with

      t > 45°,        c(u,x) tan² t < 1,         t < 90°.

  Lₓ counts the total number added in this way. Within an
  arm they cannot cause conflicts since they have no mate
  there. Across distinct arms the two bounds on the tangents
  give |u·v| tan t tan s < 1 as required. This argument also
  covers an arm on which no enlargement was made.

For example, if u is at least 30° from all other neighbours of x,
its arm can be used up to arctan(1/√cos 30°), about 47.06°.

## 4. The weighted version for a KS test

Use the construction at x from §1 or §3, giving a ray y
weight r(y), or its multiplicity in a specified list of T
required bases. In an uncolourable family **the total weight
at each x is at most T−1**. The weight counts the number of
required bases hit, exactly.

For an arm with cutoff as in §3 take the largest available
weight in each pair and keep every available single. In the
smaller construction with the remote rays use cutoff 45°.
The weight test also works for arbitrary nonnegative weights
with T−1 replaced by the corresponding independence bound.
This permits use of the same angles to impose both the
cardinality and basis restrictions on a proposed configuration.
