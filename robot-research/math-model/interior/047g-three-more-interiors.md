# Fifteen interiors containing one of three specified sets

Call a ray interior if none of its coordinates in the given frame
vanishes. A side is a pair of perpendicular interiors whose span
contains an axis. The normal need not be present.

**Theorem, computer-assisted.** Fix an orthonormal frame in real
dimension three. Consider ray-critical uncolourable systems with
exactly fifteen interiors. If these include the twelve interiors of
[Conway–Kochen 31 or Peres 33](047b-twelve-forces-conway-kochen-or-peres.md)
or the thirteen of [Integer 34](047c-thirteen-interiors.md), the
following list is complete, up to permutations and reflections of
the frame. All other rays may initially have arbitrary real coordinates.

| Specified interiors | Rays | Pairs | Bases | Sides |
|:---|---:|---:|---:|---:|
| Conway–Kochen | 33 | 76 | 18 | 10 |
| Conway–Kochen | 35 | 80 | 20 | 11 |
| Integer 34 | 35 | 82 | 19 | 10 |
| Peres | No system | | | |

In particular a system on **at most 30 rays** containing one of
these interior sets needs **at least sixteen interiors** to be
uncolourable. Indeed a critical subset with at most fourteen is
excluded by [047f](047f-fourteen-interiors.md). At fifteen a
critical subset must retain all the interiors.

Here are ordinary integer coordinates for the changes from the
specified examples. All vectors represent rays.

* Start with [Conway–Kochen](../../experiments/local-minimality/ck31.txt).
  For the 33 remove (0,1,2), (0,2,−1). Add (1,−2,−3), (1,5,−3),
  (2,1,−1), (3,0,1).
* The first 35 is the [eleven-side example](eleven_side_35.txt)
  of [095c](../frame-skeleton/095c-four-trees-and-fifteen-interiors.md).
* For the other 35 remove (0,2,1), (0,1,−2) from Integer 34.
  Add (1,3,2), (1,3,−5), (3,−1,0).

These three graphs occur respectively on lines 78, 103 and 113
of the [control file](../valuations/069e-finiteness-on-the-controls.md),
using one-based line numbers. The classification is relative to
the specified frame.

## 1. Completing known interiors

Use all geometric bases and pairs. Keep the coordinate frame
fixed, even if an axis is absent. Write C for the specified
interiors and O for their completion as in
[047e](047e-two-more-interiors.md). This adds the three axes and
the two rays x × a and (x × a) × a for each interior x and axis a.
The set P = O ∖ C consists of the old plane rays, including axes.
In the three cases O is the corresponding critical system.

By criticality some p in P is missing. Every ray present is on
a basis and has degree at least three. As in 047e a non-axis
plane ray can see only its axis and plane mate among plane rays.
Hence all plane rays present belong to the completion of the
fifteen interiors. A plane ray outside O has no neighbour in C
and its plane mate also lies outside O. A basis cannot consist
of one interior and two plane rays.

We count contacts in a specified reference set, even if some of
its plane rays are absent. First consider the thirteen interiors
of Integer 34, or the case of twelve where **some** extra interior
x has at least two contacts in O. In the latter case x is the
common perpendicular of two members of O. Try each such new
interior up to the signed permutations preserving C. Adjoin x
to C and recomplete. In either case we now have thirteen known
interiors with completion Q, containing O. There are two more
interiors y,z.

## 2. Finite choices for y,z

Use [047e §2](047e-two-more-interiors.md) with Q in place of
its old set. The argument there that lists the finite choices
does not use criticality of Q. A basis through just one of y,z
requires that ray to complete an edge of Q. If they share a
basis and its third ray h is in Q, they each have at least two
contacts in Q. If h is outside Q, it is on a plane, say a⊥,
and is the only possible plane ray outside Q. When y has at
least two contacts in Q, try y from this finite list and then
h = y × a and z = y × h, requiring z to have a contact in Q.
Use both orders.

This leaves a shared basis with h outside Q and with y,z having
just one contact each in Q, say u,v. The axis a must be present
by the degree of h. The three rays a,u,v are distinct. Neither u nor v is an
axis. If u = v this would be the common normal h, outside Q.
The checker finds a colouring of Q ∖ {p} in every case. The
existence of an uncolourable extension requires a,u,v to be
**forced to one in every such colouring**. Indeed if any one
is zero, set the corresponding member of h,y,z to one, the
other two to zero, and restrict to the rays present. These
are the only old neighbours of h,y,z respectively.

For each such forced triple put h = (1,t) in plane coordinates
in a⊥, with t finite and nonzero. Up to scale y = u × h and
z = v × h, so

    (u·h)(v·h) − (u·v)(h·h) = 0.

Each polynomial tested is nonzero of degree at most two.
After excluding axes, h in Q, and non-interior y,z, every
remaining solution has **two and three contacts** in Q, in
some order. Thus this case adds nothing. No polynomial test
over the Peres field is needed since it gives no forced triple.

| Original | Choices for x | Representatives | Cases Q,p with a forced triple | Sets of fifteen tested |
|:---|---:|---:|---:|---:|
| Conway–Kochen | 116 | 29 | 2 | 8,790 |
| Peres | 184 | 10 | 0 | 4,006 |
| Integer 34 | already thirteen | 1 | 6 | 249 |

The last column counts distinct sets after taking the union
over the chosen representatives, before removing any further
symmetries.

## 3. Three extras with at most one contact each

It remains to consider the two twelve-interior examples when
each extra has at most one neighbour in O. Every extra must
share a basis with another extra. A plane ray outside O on a
basis either completes such a pair or occurs together with
its axis and plane mate. In the latter case each mate needs an
extra interior neighbour, and the two neighbours must differ.
Their projections into the plane are then perpendicular.

Two perpendicular interiors cannot have perpendicular projections
in any coordinate plane, since the omitted coordinate product
is nonzero. In particular, if the three extras form a basis,
no new plane ray is possible. The three need one contact each
in O by degree. These contacts are distinct, since two members
of the basis have only the third as common perpendicular.
The checker finds at most one forced one on O ∖ {p}. Choose
a member whose contact can be zero and select it. This colours
the extension.

Otherwise there are exactly two bases

    x,y,h       x,z,j

through pairs of extras. A third would force x,y,z themselves
to be a basis. Each of h,j is either old or a new plane ray.
Neither can be part of a new plane-mate pair since it touches
x and x is perpendicular to both y and z. Any additional new
plane-mate pair can only be supported by y,z.

If the unique possible old neighbour of x is missing or can
be zero, select x and set y,z to zero. Set any new h,j to zero.
Any additional plane-mate pairs can be coloured independently
according to their axis since all their interior neighbours
are zero. Thus x needs an old neighbour M forced to one.

This never occurs for Peres. For Conway–Kochen there are eight
possibilities for p and in each M is an interior. If one of
h,j is old it must be M. The other is new and its axis can be
zero since only M is forced. Select this new plane ray, set
all three extras to zero and extend over the remaining new
plane-mate pairs as before.

We are left with both h,j new, say in planes a⊥, b⊥. Their
axes differ since both are perpendicular to x. In coordinates
with a,b first, put x = (X,Y,Z). Then

    y = (−Y²−Z², XY, XZ),     z = (XY, −X²−Z², YZ).

The three projected dot products of y,z are −X³Y, −XY³ and
−XY(X²+Y²+2Z²). Hence there are no additional new plane rays.
Also h is not perpendicular to z, since otherwise x,z would
have two common perpendiculars. The same applies to j and y.

If the third axis could be selected in O ∖ {p}, choose h,j
and set all extras to zero. In each of the eight cases p is
a non-axis and exactly two axes can be selected. They must be
a,b. When a is selected, if y's old neighbour could be zero,
select y and j and set x,z,h to zero. Thus y must touch a
forced one conditional on selecting a. Likewise for z and b.

In the original coordinates normalize x₂ = 1 and x₃ = t.
The equation x·M = 0 fixes x₁ linearly in t. Compute
y = x × (x × a), z = x × (x × b). For each p the two lists
of conditional forced ones have sizes nine and eleven. For
all 8 × 9 × 11 choices of contacts u,v the two quadratics

    y·u = z·v = 0

have no common real root giving an interior x. This completes
the cases with few contacts.

## 4. Checking the finite list

For each set of fifteen in §2, complete it and test colourability
with just p omitted, for every p in P. Only eight sets for
Conway–Kochen and sixty for Integer 34 can remain uncolourable.
Use [the plane subset search of 095c](eleven_sides.py) on
each, retaining only plane sets omitting at least one member
of P. The counts before identifying signed permutations are

| Original | Plane rays | All interiors essential | Some interior redundant |
|:---|---:|---:|---:|
| Conway–Kochen | 18 | 2 | 0 |
| Conway–Kochen | 19 | 0 | 3 |
| Conway–Kochen | 20 | 3 | 0 |
| Integer 34 | 19 | 0 | 60 |
| Integer 34 | 20 | 3 | 0 |

Run `python3 -B three_extras.py` with SymPy and assertions enabled.
The [checker](three_extras.py) uses the arithmetic over ℚ(√2)
of [recover13.py](recover13.py). For the polynomial cases,
factor over ℚ and test vanishing by reduction modulo the
irreducible factors having real roots. The proof does not
require a search bound on heights or degrees of possible
coordinates.
