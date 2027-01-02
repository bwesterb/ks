# Seven arbitrary real additions to the completed Yu–Oh configuration

Fix any orthonormal coordinates in real three-space. Let Z be the
thirteen Yu–Oh rays, represented by the nonzero sign triples in
{−1,0,1}³ up to reversal, together with the twelve signed coordinate
permutations of (1,1,2). There are 25 rays in Z. Let P consist of
the **24 poles** obtained by signed permutations of (3,1,1) and
(5,2,2), up to reversal.

**Theorem, computer-assisted with exact integers.** Add any seven
real rays to Z. At least one open 45° cap with pole in P hits
every geometric basis. This gives a 010 colouring with all
perpendicularities imposed. The same holds for any family whose
required bases use at most seven rays outside Z.

This is sharp. Eight additions can give an actual KS system.
Take the signed permutations of (0,1,2) outside the xy-plane.
This is B in [049y](../fields/049y-classification-through-thirty-three.md)
and the third row of [109f](109f-height-four.md).

The new assertion is the existence of an ordinary cap, with a
fixed list of poles. Colourability alone also follows in this range
from [049zn](../fields/049zn-ten-active-positions.md) for sets
through 31 and from the argument below through 32. The additions
can have any real coordinates, regardless of the integer box of
109f.

**A separate conclusion.** For *any three real bases*, in arbitrary
positions, some pole of P hits all three. Thus one may add three
arbitrary bases to the basis list of Z, regardless of the number of
rays they cost, provided other new bases are optional.

## 1. Counting rejected poles

A ray x hits a pole v if 2(x·v)² > (x·x)(v·v). A basis rejects v
if none of its members hits v. Count distinct rejected poles in
unions. The old set Z is closed under completing perpendicular
pairs and every old basis rejects zero poles, by direct calculation.

There are two kinds of new bases. A **mixed** basis consists of an
old ray p and two new rays. An **outside** basis has three new
rays. On the new rays draw an edge for each mixed basis, with p
as its label. Count just the components containing edges.

Here are the small geometric facts used below. Their proofs and
exact checks are in §§3–5.

1. An arbitrary basis rejects at most **nine** poles. No three
   arbitrary bases jointly reject all 24.
2. A mixed basis rejects at most **eight**. All mixed bases in one
   component together reject a subset of the poles rejected by
   some single basis through Z.
3. An outside basis and a mixed basis sharing a new ray reject at
   most **eleven** together.
4. An outside basis and two mixed bases attached at different
   members of that outside basis reject at most **fourteen** together.

In particular, writing g for the number of outside bases and c for
the number of mixed components, we are done if g+c ≤ 3. This
compression works just for the rejected poles in P. It does not
replace a component by one constraint in the colouring problem.

## 2. Spending the seven new rays

A four-cycle of perpendicularities on distinct rays is impossible,
by uniqueness of the common normal. A triangle of perpendicularities
is itself a basis. Consequently up to four outside bases form a
forest in the bipartite incidence graph of rays and bases. A cycle
of two bases would repeat a pair, one of three would force the three
shared rays to be a basis and collapse the bases, and one of four
would give a four-cycle of perpendicularities. Thus g ≤ 3, since
four bases already use at least nine rays. Also c ≤ 3.

**Three outside bases.** To fit in seven rays their incidence graph
is connected, a star or a path of bases. No mixed edge is possible.
Two different rays of this union are at graph distance at most
three along outside bases. At distance two their common normal is
new and at distance three a further edge gives a four-cycle. At
distance one the pair already has its third ray.

**One outside basis.** Only c = 3 needs work. Component sizes are
2,2,2 or 2,2,3. A component of size two can contain only one slot
of the outside basis. So can one of size three. Two slots in a
two-edge path would have its middle ray as their common normal,
forcing it to be the third slot and making a mixed edge impossible.
Hence at least two components of size two meet the outside basis
at different slots. By facts 2 and 4 we lose at most 14+8 = 22.

**Two outside bases A,B intersecting at x.** They occupy five rays.
No mixed edge is internal to their union, since x is the common
normal of slots from different arms. At most two new rays remain.
If c ≥ 2, each component must use exactly one of these. Neither
remaining ray can be joined to two members of the union. Two
members of one basis would force its third, and two from different
arms would force x. Hence the components are single edges.
If their attachment points lie in one outside basis, use facts 1
and 4 for a loss of at most 14+9. Otherwise pair each edge with
its own outside basis for at most 11+11.

**Two disjoint outside bases A,B.** There is at most one mixed edge
between them, by the same uniqueness and four-cycle arguments.
Only one new ray w may remain. For c ≥ 2 the cross edge must form
one component. The other attaches w to at most one slot of each
basis. With one attachment we can pair each outside basis with a
different edge, losing at most 11+11.

Two attachments are impossible by a short finite check. Call them
wa and wb, labelled p and q, with a in A and b in B. The labels
are distinct since the mate of w at any one label is unique.
Then

    w = p × q,    a = p × w,    b = q × w

as lines. For the cross edge at label r its endpoints have to be
a × r and b × r. There are 120 unordered choices of p,q with w
outside Z. For each of the 25 labels r these endpoints either
fail to be perpendicular or the two completed bases and w fail to
give seven distinct new rays. This is the last loop in checks()
in the [replay](seven_real.py).

These cases exhaust g+c ≥ 4, proving the theorem.

## 3. Mixed components

Any vertex on two mixed edges lies in the fixed set D of rays
outside Z that are common normals of two old rays. Here D has 72 members.
For each v in D and each old p perpendicular to v the only possible
neighbour at that label is v × p. Start with each singleton in D.
Repeatedly attach one of these neighbours from any member of D
already present. This finds every mixed component on at least
three rays since all vertices of degree at least two are in D.

| Size | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Sets reached | 162 | 120 | 48 | 24 | 6 | 0 |

For each set take the union of the rejections from all its mixed
edges. In every case this is contained in the rejections of one of
the bases (p,v,v × p) used to generate the table. The dominating
basis need not itself have been present. A single isolated edge,
even in a completely free position, is already one basis.

## 4. Checking the rotations at old rays

It suffices by symmetry to take the first old label p to be one
of (0,0,1), (0,1,1), (1,1,1), (1,1,2). Choose a nonzero primitive
integer vector a perpendicular to p and put b = p × a. A new ray
perpendicular to p has a representative

    x = a + t b   or   b + t a,       −1 ≤ t ≤ 1.

In both cases |x|² ≥ 1. Its mixed basis is (p,x,x × p).
For fact 3 the arbitrary second basis through x can be written

    (x, p + s(x × p), x × p − s |x|² p),      −1 ≤ s ≤ 1.

Indeed swapping the last two replaces a nonzero s by −1/(s|x|²),
and an infinite slope by zero. For fact 4, with second mixed
label q, the other slot of the outside basis is y = x × q, and
its third slot x × y. The two labels must be distinct since
otherwise the third slot is old. They cannot be perpendicular by
the four-cycle obstruction.

Bisect each interval, testing strict hits on the whole cell.
A vector polynomial of degree at most two on a segment is a
nonnegative combination of its three quadratic Bernstein controls.
For a cross product of two linear vectors with respective endpoints
x,z and c,e, use

    x × c,   (x × e + z × c)/2,   z × e.

For |x|² the middle control is x·z. An additional linear parameter
just requires controls at its two ends. If **all** controls are in
the same oriented open cap about a pole, their convex combinations
are there by the triangle inequality. The code checks this on
either sheet with integer arithmetic, clearing positive denominators.
Only these certified hits can remove a pole from the possible
rejections. For a union we take the bitwise union of the remaining
masks. Subdivide until its size proves the desired bound.

The single, adjacent and two-attachment tests visit 40, 1,460
and 880 cells respectively. This proves the numerical estimates
in facts 2–4 including all boundary cases.

## 5. Arbitrary bases

Use rotations and regard the rows as the basis. Represent a
rotation by a unit quaternion. Permuting and signing the rows
with determinant +1, choose a representative of largest absolute
scalar part. Make this part positive and scale it to one. Each
of the other three coordinates then has absolute value at most
√2−1, by comparison with the quarter-turn in either sense about
the corresponding coordinate axis. Conjugation by signed coordinate
rotations preserves P and allows the remaining coordinates to be
ordered as

    1/2 ≥ x ≥ y ≥ |z|.

Indeed sort the absolute values, choose the first two signs and
use the last sign to obtain determinant +1. Conjugation acts on
the vector part by this rotation.

At depth d write s = 2ᵈ. Use cubes centred at (x,y,z)/s of
half-width 1/s, now with integer x,y,z. The two initial cubes
at depth two have centres (1,1,±1)/4. Discard boxes violating
the indicated order, retaining ties. The centre quaternion
(s,x,y,z) has squared norm n. Let R be its rotation matrix
multiplied by n, with integer entries.

The unit quaternion in the cube differs from the normalised centre
by at most √3/s. Indeed before normalisation with scalar part one
both lengths are at least one, so normalising cannot increase
distance. Hence the image of a pole v differs by at most
2√3 |v|/s, by expanding the two quaternion conjugations. For
m = |v|², if any row r of R satisfies

    |r·v| > n ( √(m/2) + √(12m)/s ),

the basis hits v on the whole cube. Both radicals are rounded up
to multiples of 2⁻²⁰.

First keep subdividing cubes with at least eight possible
rejections through depth ten. No resulting mask has more than
nine. Restore all signed coordinate images and keep maximal
masks. There are 42 of size eight and 28 of size nine.

If three bases reject all 24, the two largest masks must each
have size at least eight. Their union has size at least fifteen.
Take the maximal possible unions of two of our masks subject to
that bound, then complement them. This gives 267 targets, with
36, 24, 111 and 96 of sizes six through nine respectively. A
third basis must reject every pole of one target. Repeat the
cube subdivision, keeping a cube just when its possible rejections
contain some target. The target family is invariant under the
same symmetries. All cubes disappear before depth twelve, proving
fact 1.

Run the [checker](seven_real.py) with assertions enabled.

    python3 -B seven_real.py

Only the Python standard library is needed. The two quaternion
passes visit 47,040 and 2,562 boxes respectively.
