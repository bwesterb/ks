# At least 31 at minimum rational rank with one connected set of unit rays

Use a ray-critical uncolourable family of distinct real rays,
all perpendicularities and all geometric bases. Suppose the
squared cosines are rational and the turn rank over ℚ modulo π
is four. Use the labels of [081d](081d-equality-at-four-angles.md)
and the two forests of [081h](081h-two-forests.md).

**Theorem.** Suppose the graph of perpendicularities on A
is connected and every C has an A neighbour. Then there are
**at least 31 rays**, with equality only Conway–Kochen up to
a common isometry. The geometric reduction is by hand and the
last step uses [110](../arithmetic-cells/110-five-adic-cells.md).

Here A and C mean rays of squared lengths 1 and 2 after
rational rescaling. The A rays can be linked by arbitrarily
long paths of right angles. They need not be assumed pairwise
perpendicular as in the intrinsic condition of
[081g](081g-plane-catalogue.md).

The second hypothesis can be weakened. In **each** component
of the graph on D and W it suffices to have **one W with two
C neighbours which themselves have A neighbours**. This last
form allows some C rays having no A neighbour at all.

## 1. A local statement without connectivity

Recall the labels A,B,C,D,W with squared lengths 1,a,2,6,3.
A row in 081h is a component of A or of D and W. A column is
a component of B or of C. Include in each component the frames
touching its rays, as in that note, using a dummy third slot
at each extra pair.

Suppose two rows, one of A and one of D,W, have the following
contacts.

1. In the latter row a ray w of W has two different C neighbours,
   each perpendicular to a ray of the specified A row.
2. Some B column meets both rows. Equivalently, starting at an
   A,B contact to the first row, one can follow zero or more
   perpendicularities within B to a B,D contact to the second row.

**Local conclusion.** Then a = 5, and there is a common
orthonormal frame in which representatives of the stated
lengths lie in **ℤ[1/15]³**. In particular
[110f](../arithmetic-cells/110f-twelve-pentagons.md) applies.
The contacts need not be nearby and we do not assume any
pentagon avoiding W.

## 2. A forced coordinate frame

Choose q ≡ 5 modulo 24 dividing a, as in 081h. In the
denominator tree at q the two A,C contact frames are at
the same point. Go from one to the other through their C
pivots and w, all integral there. The A pivots at the two
contacts are distinct. Otherwise both they and w would be
common normals of the two C rays.

Follow instead the unique path in the A row. By additivity in
081h each transition has length zero, hence is 45°. No three
successive pivots are possible, since a turn at the middle
one would compare two A neighbours, with squared cosine a
rational square. Thus there are exactly two pivots. Call their
common frame F. Its two A rays give perpendicular coordinate
axes, which we complete by their common normal, whether present
or not. The 45° turns make the two C neighbours face diagonals
in different coordinate planes. Their common normal w is a
body diagonal.

In F all D neighbours of w have absolute coordinates 1,1,2
in some order. Indeed in the plane normal to w, the six lines
at multiples of 30° from a given C neighbour are exactly the
three face diagonals and their perpendiculars in that plane.
The rational-turn property at W and the square classes in
[081f §1](081f-three-pentagon-shapes.md) put the D neighbours
on the latter three lines.

The squared cosine between w and either of the two original
coordinate axes is 1/3. At C the reference trace therefore
has denominator 3, so every C trace has denominator supported
at three by rank one. Also the five rays give a W C A A C
pentagon.

## 3. No prime greater than five can move either row

Fix a prime p > 5. Call a label moving if it has a transition
of positive length in the tree at p. All distances in this
section use [111](../frame-tree/111-denominator-distances.md),
so lengths are half the denominator exponents of 081h.

At a moving label every nontorsion transition has positive
length by rank one. At A only 45° can be torsion. At B,D none
can be. At C,W every transition has zero length at p by §2.
For a path in any single row or column the positive lengths
still **add**. For A and B the proof of 081h works unchanged.
For D,W it uses just 1/4 distinct from 1 modulo p at a W
between two D pivots.

Let G,H be the two ends of the passage in the B column, G on
the A row, H on the D,W row. Thus G contains a ray y of A and
H contains a ray d of D. The passage from G to H changes
pivot through B only.

Follow the A row from F to G. Let L be the distance travelled.
If A moves, the **first and last steps are positive**. Internal
frames contain two A rays. An A turn comparing two A rays has
squared cosine of class 1, and an A turn comparing A with B has
class a. Neither permits 45°. Thus all steps are positive in
this case. The first pivot is a coordinate axis e in F and the
last is y.

In the D,W row take the path from w to H. Its first frame K
contains w and a D neighbour d₀. By §2 this frame is at the
point of F at p, since its unit transition entries have
denominators supported at two and three in squared form.
Write R for the distance from K to H. If D moves, the first
and last steps are positive, with pivots d₀ and d respectively.
Indeed H is a B,D extra pair, so the path has at least one
D pivot.

The distance between G and H is **L+R**. This is immediate
if one distance is zero. Otherwise the two paths from the
point of F cannot overlap in positive length. Their first
segments belong to the ray paths of e and d₀. Such an overlap
requires positive order of one minus their squared cosine by
[111 §2](../frame-tree/111-denominator-distances.md). But that
squared cosine is 1/6 or 4/6, impossible at p > 5.

Suppose L+R > 0. The path from G to H in the B column then
has positive length, so **every** step there has positive
length. In particular

    dist(G,H) = dist(S(y), S(d)),

where S denotes the ray path in 111. Indeed the B pivot of
the first step is perpendicular to y. Their paths intersect
at just the point of G. Similarly at H for d and the last
B pivot. In a tree this makes G,H the nearest points of the
two ray paths.

But S(y) also contains the point *before* G on the A path,
and S(d) contains the point before H on the D,W path.
Going via F from those two points saves the last step on
each side whose distance is positive. This gives distance
strictly below L+R, a contradiction.

Thus A and D do not move, and G,H coincide. B cannot move
either, since the nonempty B passage would have strictly
positive length.

## 4. Clearing the other primes

Every prime dividing a must occur in an A trace denominator.
Compare an A neighbour of class a with one of class 1 or 2
at a common A pivot, guaranteed by
[081c §3](081c-equality-at-five-classes.md). At each such
prime both the squared cosine and its complement have odd
order and hence negative order. By §3 and a ≡ 5 modulo 24
squarefree, we obtain a = 5.

All frame transitions are integral at every p > 5. The graph
of frames joined at original rays is connected, since a
disconnected system could be coloured component by component
by criticality. Thus all squared cosines are integral at those
primes by multiplication of transition matrices. The criterion
of [110e §1](../arithmetic-cells/110e-intrinsic-primes.md)
gives the claimed simultaneous representatives in ℤ[1/15]³,
proving the local conclusion.

Now suppose A is connected and every D,W row has some w with
two C neighbours touching A. By 081c there is a B,D extra
pair and its B member belongs to an ABB basis. The row of
this D and the single A row give the local configuration,
even using just one B pivot.

At three, normalise one A representative to level zero using
[110e §§2–3](../arithmetic-cells/110e-intrinsic-primes.md).
An A ray has nonsplit length at three. Thus level zero
propagates through all of A and to every C touching it.
In each D,W row take the specified w. The two C neighbours
are already integral at three and their dot product is ±1.
Their cross product has squared length three and gives w
up to sign, so w has level zero. Now D and W are singular
at three, so level zero propagates throughout that row.
Every B and C is covered by ABB, ACC or WCD. This clears
three throughout. The single-prime theorem
[110](../arithmetic-cells/110-five-adic-cells.md) gives the
bound and equality statement.

Finally, if every C has an A neighbour, the required w exists
in every D,W row even before proving a = 5. Otherwise each W
in one such row has just one C neighbour, since it is in
a WCD basis. Delete this row and colour the remainder. Restore
each D of the row at zero and each W at the complement of its
unique C neighbour. This respects every pair and basis,
a contradiction. This proves the stated sufficient condition.
