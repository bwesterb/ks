# Switching off two stars of arbitrary size

**Theorem, hand proof.** Take two disjoint stars of real rays in
dimension three. A star is a finite collection of distinct
orthogonal triples through one centre. Write X,Y for the two
centres. Impose every perpendicular pair and the displayed
triples. Take any two rays f,g outside the stars, as alternatives.

**If the angle between f and g is at least the angle between
X and Y, one of f,g can be selected with X = Y = 0.** Angles
between rays use the smaller angle. There is no bound on
the number of triples through either centre.

In particular, given one further basis F disjoint from both
stars, **at most one slot of F fails to permit X = Y = 0**.
Thus an independent choice outside the two stars and F can
be extended over all these bases if no selected ray hits a
leaf and at least two slots at F are still available. The
centres may themselves be blocked.

We give an exact obstruction formula and realise every order
in the formula. The method is alternating orthogonal projection,
related to the projection chains of
[056ah](056ah-one-full-triple.md). There are only two projection
planes here, so all products are explicit.

## 1. The contact graph

Each basis supplies a pair of leaves, the slots other than its
centre. With both centres zero choose one leaf per pair.
Leaves in different pairs of one star cannot be perpendicular.
The contacts between the two sets of leaves form a matching.
Indeed a leaf perpendicular to two leaves at Y would equal Y.
Likewise an outside ray f can hit at most one leaf of each star.
Here a hit or contact means perpendicularity.

If X and Y are perpendicular, their leaf sets have no contacts.
In the frame of X,Y and their common perpendicular, the inner
product across the sets is the product of the third coordinates.
Neither coordinate can vanish since the centres do not belong
to each other's stars. Hence any f works.

Otherwise choose unit representatives with p = X·Y in (0,1).
Join two pairs for each contact between their leaves. Two
disjoint bases have at most one contact, by uniqueness of the
common perpendicular. The resulting graph of pairs is bipartite
with maximum degree two.

Prescribe f at one. When f hits a leaf the other member of its
pair is forced. From any choice follow its contact if one exists,
forcing the other member of the next pair and continuing.
These implications travel along paths or around cycles as
the contacts at a pair use distinct leaves.

In a path, choosing the leaf towards the right forces the next
choice to the right, and likewise to the left. At the ends the
leaf with no contact points outwards. Thus any one prescription
is possible. Two fail precisely if the one on the left points
right and the one on the right points left. In a cycle there
are exactly two solutions, choosing either all clockwise or
all counterclockwise, so again any one prescription is possible.

Failure therefore requires f to hit a leaf at each star.
Moreover the forced choice at X must propagate to the **leaf
hit by f** at Y. This gives a simple path of pairs, alternating
X,Y, which uses m pairs of each star for some m ≥ 1.

## 2. A discrete obstruction formula

Let H be a unit common normal to X,Y, and U,V unit vectors
respectively in the planes X⊥,Y⊥, perpendicular to H, with
U·V = p. For a unit representative of f put

    c = f·H,        s = f·U,        t = f·V.

The first forced leaf is the projection cH+sU of f onto X⊥.
Indeed f is perpendicular to the other leaf in that pair.
Each propagation step is projection onto the next plane, for
the same reason. Projection preserves the H component and
multiplies the other coefficient by p. The last leaf along
the failed path is therefore proportional to

    cH + p^(2m−1) s V.

It is perpendicular to f. Consequently **failure requires**

    c² + p^(2m−1) st = 0,          1 ≤ m ≤ min(r(X),r(Y)),       (1)

where r counts bases in a star. In particular c is nonzero.
Otherwise s or t vanishes too, giving f = X or Y.

Conversely, for given X,Y,f with (1), stars of exactly m
bases each can realise the failure. Take the 2m successive
projections just described. For each, include the basis given
by the corresponding centre, the projected ray and the other
leaf perpendicular to these two. The last projected leaf
conflicts with f. The selected f would force every projection
in sequence, so no extension is possible.

These stars are disjoint, with f outside them. Indeed c,s,t
are nonzero. In either plane the successive projections there
have distinct slopes, and none are perpendicular to one another
since the inner products are positive. Neither the projections
nor their mates lie on H, the only ray common to both planes.
Further f cannot be a leaf. If f lies in X⊥ then t = ps,
contradicting (1), and similarly at Y.

Since 0 < p < 1 and c ≠ 0, the order m in (1) is unique when
it exists. Thus the formula also gives the minimum number of
bases at **each** centre needed for a failure at these given
rays.

## 3. A sharp separation bound

Use the orthonormal frame of the two bisectors E,D and H,
choosing signs so that

    X = bE + aD,       Y = bE − aD,
    a² = (1−p)/2,      b² = (1+p)/2,      a,b > 0.

Then take U = −aE+bD and V = aE+bD. In (1) substitute

    st = b²(f·D)² − a²(f·E)² = b²(1−c²) − (f·E)².

It follows that

    (f·E)² = b² + (p^(1−2m) − b²)c² > b².                      (2)

Thus every failed prescription lies **strictly within half
the X,Y angle of their acute bisector**. Two failures are
strictly closer together than X and Y by the triangle
inequality for angles. This proves the theorem.

The factor one half is sharp already at m = 1. In (2)
take positive c tending to zero, choose the positive
E component and complete to a unit vector with either sign
of the D component. These are possible for small c since b < 1.
Equation (1) holds, so these failures are realisable by §2.
For fixed X,Y the two near-extreme constructions can even
be included together, since none of their leaves is on H
and their prescribed outside rays have nonzero overlap with
each centre.

## 4. A test on three targets at nine bases

Here is a use with [056bh §2](056bh-cubic-arrows.md).
Take nine geometric bases imposing at least two ones on
three pairwise nonorthogonal targets X,Y,Z. Suppose their
stars are disjoint, each with two bases, and their leaves
occur only once. Suppose the other three bases form a
two-base star through W and a disjoint basis F. Assume W
is nonorthogonal to X,Y,Z.

Then **W hits a leaf in at least one target star**. If it
hits leaves in just one target star, say at Z, then
**W and Z hit two different slots of F**.

Indeed no two targets have a common perpendicular in the
nine bases. Otherwise [027c](../zero-arcs/027c-nine-required.md)
would let us prescribe this perpendicular at one on the
other eight, contradicting the hypothesis. Thus Z misses
all leaves at X,Y.

If W misses all leaves at X,Y, select W and Z. Unless
they block two distinct slots of F, apply the theorem with
the remaining two choices there. This would give X = Y = 0.
The claim for just one hit follows.

If W misses all three sets of leaves, the same argument
for each target forces W to hit one member of F and each
target to hit one of the other two. Some two targets then
have a common perpendicular in F, a contradiction.

For example this test applies to a predecessor triangle
on three bases as in 056bh when the residual order is 23
and all three witnesses have residual multiplicity two
and private neighbours. Indeed there are exactly four
repetitions among the nine bases. Three are at the
witnesses, leaving precisely W and F outside their stars.
