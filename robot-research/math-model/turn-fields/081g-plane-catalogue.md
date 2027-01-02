# A coordinate-plane condition leaves only three critical families

Use rational rays in a single orthonormal frame. As in
[081c](081c-equality-at-five-classes.md) write A,B,C,D,W for
the five *groups* defined by primitive squared length modulo 8,
respectively 1,5,2,6,3. There may be several square classes in
a group. Impose all geometric perpendicular pairs and bases.
Rational angles below are rational multiples of π.

**Theorem.** Take a ray-critical uncolourable family. Suppose

1. every A is a coordinate axis and every C is in a coordinate
   plane,
2. at each W the angles between neighbours are rational, and
3. there is no BDD basis.

Then there are **at least 31 rays**, with equality only for
[Conway–Kochen](../../experiments/local-minimality/ck31.txt).
Through 33 the only other possibility is the 33-ray family in
the table below. In fact the family at *any* order is contained
in an explicit catalogue of 121 rays.

**Five-label case, all orders.** If the B rays have a single
square class, the family is contained in the 37-ray set G of
[110](../arithmetic-cells/110-five-adic-cells.md). The complete
list up to signed permutation is as follows. For brevity give
the rays omitted from G.

| Order | Bases | Copies | Omitted rays |
|---:|---:|---:|---|
| 31 | 17 | 6 | (2,1,0), (1,−2,±1), (1,−2,0), (2,1,±1) |
| 33 | 20 | 3 | (1,0,±2), (2,0,±1) |
| 34 | 19 | 8 | (1,−2,1), (1,−1,−2), (2,1,1) |

In particular for **minimum rational turn rank four** the last
two hypotheses and the single B class are automatic by
[081d](081d-equality-at-four-angles.md). The plane condition then
suffices. One intrinsic way to ensure it is that the A rays are
pairwise perpendicular and every C has an A neighbour. Use
[049i](../fields/049i-rational-placements.md) and complete the
rational unit representatives of the A rays to a rational frame.
The groups are unchanged since the square classes are unchanged.

There is no bound on denominators. The proof uses the angle
hypothesis only at W.

## 1. Which rays can transmit a constraint?

The parity rules of 081c §1 give basis types AAA, ABB, ACC and
WCD after excluding BDD. Every ray belongs to a basis and has
degree at least three. In particular every B lies in a coordinate
plane, from ABB. Every D and W occurs in WCD. A W has only C,D
neighbours. Its primitive coordinates are all odd. A D has two
odd coordinates and one twice an odd number, so it too is off all
coordinate planes.

C and D have an index, the even coordinate. Perpendicular C,D
must have the same index by reduction modulo two. Hence every D
has **exactly one** C neighbour. It is the only possible line in
that coordinate plane perpendicular to D. Each D therefore has
a unique WCD basis. Call its W the home of D.

A W with two C neighbours must be a body diagonal. There is at
most one C neighbour per coordinate plane, and
[081e](081e-rational-pentagons.md) forces both C rays to be face
diagonals. Their common perpendicular has three equal coordinate
magnitudes. At any body diagonal W, every C neighbour is a face
diagonal and each D with this home has absolute coordinates
1,1,2 up to order. Call these W and their home D rays central.

We next show that only one further step away from the central
rays can matter.

## 2. Why propagation stops at 73

A noncentral W has exactly one C neighbour, in its unique WCD
basis. Suppose W also meets a central D. Write d = (2,1,1) by
signed permutation. Its angle with the plane neighbour c of W
is rational. It cannot be 90°, since d already has a unique C
neighbour at its central home.

For a rational angle with rational squared cosine, twice the
cosine of twice the angle is a rational algebraic integer in
[−2,2]. The nontrivial squared cosines are therefore 1/4, 1/2,
3/4. The square class of the squared cosine is the product of
the labels of d and c. As their primitive squared lengths are
6 and 2 modulo eight, the order at two is even and the odd part
is 3 modulo four. Thus only **3/4** works. In particular c has
class 2. Scale it rationally to

    c·c = 2,       d·c = 3.

The missing coordinate cannot be first. Take it second and
write c = (x,0,z). Then 2x+z = 3 and x²+z² = 2 give just
(1,1) and (7/5,1/5). The first gives a body diagonal. The
second gives the following rays by cross products.

    C = (7,0,1),     W = (1,5,−7),     D′ = (1,−10,−7).

Here D′ is the unique D with this noncentral home. It has **no
other W neighbour**. Indeed any such neighbour has a plane C′
at its basis. As above, the angle with d′ must have squared
cosine 3/4 and we can scale c′ to

    c′·c′ = 2,      d′·c′ = 15.

Deleting the missing coordinate j of c′, the squared determinant
in the remaining plane is

    2(150 − d′ⱼ²) − 225 = 75 − 2d′ⱼ².

The three possibilities are **73, −125, −23**. None is a
rational square.

## 3. Delete everything farther out

Keep the central W and D. Also keep each noncentral W adjacent
to a central D, together with the D at its sole basis. Keep all
A,B,C. If anything was removed, colour the remainder by criticality.

Set the removed D rays to zero. Each removed W has just one
C neighbour and no retained D neighbour, by the definition
of the retained W and §2. Give it one exactly when its C gets
zero. These bits respect every pair and restore every missing
WCD basis. The other basis types were untouched. This contradicts
uncolourability, so nothing was removed.

A nonaxial ray in a coordinate plane has at most one axis
neighbour and at most one other nonaxial plane neighbour.
Consequently every C touches W or D and every B touches D.
By the unique C neighbour rule the C rays have all been listed.
For B intersect the normal plane of a listed D with a
coordinate plane.
The B ray is determined by the two remaining entries of D,
exchanged with one sign changed. Retain only norms 5 modulo eight.

The complete catalogue is therefore given by the signed
permutations of

| Group | Representatives |
|---|---|
| A | (0,0,1) |
| B | (0,1,2), (0,1,10), (0,7,10) |
| C | (0,1,1), (0,1,7) |
| D | (1,1,2), (1,7,10) |
| W | (1,1,1), (1,5,7) |

The two possible D shapes both have square class 6. Hence no
two D rays are perpendicular, by 081c §1.

## 4. A single cap and the last finite checks

If no B of norm 5 is present, the open 45° cap at **(3,1,1)**
hits every remaining basis of this catalogue, checked by integer
dot products below. Thus a B of norm 5 is necessary. With a single
B class, the other B shapes, of norms 101 and 149, are absent.
The D′ of §2 can then have no B neighbour. It has only one W
and one C neighbour and no D neighbour, contradicting degree
three. This removes every noncentral W as well. The remaining
rays lie in G.

Run `python3 -B plane_catalogue.py` here. The
[checker](plane_catalogue.py) uses the [cell library](../arithmetic-cells/cells.py).
It verifies the cap test and all the following counts.

* In G recursively shrink an uncolourable set to a ray-minimal
  one by single deletions. Every other ray-minimal subset must
  delete a first ray of that core. Branch on it while retaining
  its predecessors. The **17** results across all orders give the
  three orbits in the table.
* In the 121-ray catalogue there are 288 perpendicular pairs
  and 64 bases. For each primitive pole of height at most ten,
  form the clause of all bases missed by its open 45° cap, as in
  [109f](../one-pole/109f-height-four.md). Discard supersets.
  A counterexample must contain a whole basis in each of the
  **294** remaining clauses.
* Branch on the first such basis in a shortest remaining clause
  and insert its three rays. Respect earlier exclusions of bases
  and stop above 33 rays. In **538 calls** there are six leaves
  of size 31, twelve of size 32 and 24 of size 33. Each leaf
  contains one of the critical subsets of G. Every ray-critical
  uncolourable set through 33 is therefore itself one of those
  subsets.
