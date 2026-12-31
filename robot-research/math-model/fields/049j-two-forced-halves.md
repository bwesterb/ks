# Two forced 45° angles give integer coordinates and labelled rigidity

Use distinct real rays in dimension three. The graph prescribes
perpendicularities, and extra perpendicularities may occur in a
placement. Write c(i,j) for the squared cosine. The following
tests use just the graph. They can apply to colourable subgraphs.

**Criterion.** Mark pairs which must have c = 1/2 by either
rule in §§1–2. Suppose there is a path x,a,b,y of three edges
such that x,b and a,y are marked. Close its four vertices by
adding any vertex with two neighbours already present. The whole
closure has **integer homogeneous coordinates in a common frame**
and is **rigid with labels fixed**. Thus if the four vertices
generate the graph, it has at most one placement up to isometry.
An integer calculation decides existence.

Indeed send a,b to e₁,e₂. The marks let us choose signs so
the representatives of x,y are

    x = (0,1,1),     y = (1,0,1).

Each further vertex is the cross product of its two known
neighbours. Check for zero vectors, repeated directions and
all required edges. If the full perpendicularity graph was
specified, check the nonedges too. All calculations can use
primitive integer triples. The two measured quantities in
[049f §1](049f-local-squared-cosines.md) have both been fixed
by the graph itself. The starting edge ab need not be in a
triangle.

The test by reflections alone works on **49 of the 50**
real controls from [the interval experiments](../../experiments/interval-test/README.md).
In each of these 49, it gives an integer placement with exactly
the stated graph. The remaining graph is Peres 33. It has many
such marks but the four vertices always stop short. Section 3
uses the same marks to recover its two real placements by hand.

## 1. Two triples over three projected lines

Here is a rule on ten distinct vertices. Use a pole v with
three neighbours h₁,h₂,h₃. Take two disjoint triples A and B,
each a triangle, with aᵢ and bᵢ both adjacent to hᵢ. Then the
three pairs of rays aᵢ,bᵢ are **reflected in the plane v⊥**.
In particular if aᵢ,bᵢ are adjacent, mark both v,aᵢ and v,bᵢ.

To prove this, use unit v. The two rays with index i project
to the same direction in v⊥, the direction perpendicular to
hᵢ there. No ray of either triple is horizontal. Otherwise
the other two project along the same line, whereas their
horizontal normals are distinct. Choose a common nonzero vector
wᵢ on each projection. Represent the two triples by

    wᵢ + tᵢ v,      wᵢ + sᵢ v.

For each i ≠ j, orthogonality gives

    tᵢ tⱼ = −wᵢ·wⱼ = sᵢ sⱼ ≠ 0.

The three ratios sᵢ/tᵢ therefore have all pair products one.
They are all −1 since the two triples are different. If the two
rays with index i are perpendicular, then tᵢ² = |wᵢ|² as required.

In particular a single projected triple at v with its three
specified neighbours has at most one different mate. Two
different triples over the same three directions cannot have
even one ray in common. A partial search may reject a third
triple, reject two meeting ones, and add or compare the reflected
positions as soon as the first triple and pole are known.

The rule generalizes to a connected nonbipartite graph in
place of the triangle. Require two copies with corresponding
projections parallel and nonzero and with every height nonzero.
The ratios multiply to one along each edge. An odd cycle and
connectedness give the two common signs, hence equality or
reflection. This is a relative version of the height recovery
in [049g §2](049g-turning-two-axes.md).

## 2. Equality elimination on products of sines

Use the [products of sines](../../writeup/embeddability.md#4-products-of-sines)
from the earlier embeddability tests. There the target was a
contradiction by inequalities. Here we retain equality information
on graphs with actual placements. For the endpoints of every
simple three-edge path i,a,b,j write

    Xᵢⱼ = −log c(i,j),      Yᵢⱼ = −log(1−c(i,j)),
    Xᵢⱼ = Yᵢᵦ + Yₐⱼ.

Allow Y on all distinct pairs, and take it to be zero on
edges. In fact only pairs with a common neighbour are needed.
The formula for X follows by taking a,b as the first two axes
of a frame. Both end rays have nonzero third component by
distinctness, including in a placement with extra edges.

Choose one expression for each X. Differences with its other
expressions give homogeneous linear relations in Y. Whenever
they imply **Xᵢⱼ = Yᵢⱼ**, mark the pair. This needs just integer
elimination. The function log is never evaluated.

One can also propagate rational values beyond 1/2. Keep any
newly known logarithms of rationals as sums of integer multiples
of prime logarithms. If elimination gives Xᵢⱼ−Yᵢⱼ as such an
integer sum, the ratio c/(1−c) is known rational, so c is as
well. Known rational values of c or 1−c give both logs too.
A generating path with two rational marks strictly between zero
and one already gives a rational squared-cosine field by 049f §1.
The tests here only need the halves.

**Minimum order.** A partial integer block can suffice for field
control. Suppose the path closure R meets every geometric basis
in a ray-critical uncolourable set on at most 31 rays. If the
closure has at least n−13 vertices, it is the full graph by
[051s](../connectivity/051s-at-most-one-zero.md), so the
integer rigidity conclusion holds. Even if R is smaller,
at **minimum cardinality** all projective coordinates then lie
in one real field of degree at most two in the chosen frame.
Indeed every outside ray lies in the rational plane perpendicular
to its known mate. Apply 051s and
[049h](049h-linear-relations.md) to all the rational rays.
These conclusions require R to meet every basis.

## 3. Recovering Peres from the graph

The count of two real placements was already known, see
[the rigidity notes](../../writeup/literature.md#rigidity-and-families).
Here is a short graph proof, allowing extra edges a priori. Give
the labels names from the [standard coordinates](../../experiments/local-minimality/peres33.txt).
For distinct indices i,j,k and signs s,t, write

    Eᵢ          = eᵢ,
    Dᵢ(s)       = eⱼ + s eₖ,
    Bᵢ(s,t)     = √2 eᵢ + s eⱼ + t eₖ,
    Pᵢⱼ(s)      = eᵢ − s √2 eⱼ.

On B, read s,t in the order j,k currently being used. There
are 3, 6, 12 and 12 labels respectively. All edges used below
are checked by substitution in these displayed **labels**.
In a new placement know initially only the axes E.

* For pole Eᵢ use horizontal neighbours Eⱼ, Pⱼₖ(+), Pⱼₖ(−).
  For each sign u there is a triple Dⱼ(u), Bⱼ(1,−u), Bⱼ(−1,u)
  in this order, with the two signs on B read in order k,i.
  The two triples have perpendicular first entries, so both
  Dⱼ make 45° with Eᵢ.
* For pole Bᵢ(s,t) use neighbours Pᵢⱼ(s), Pᵢₖ(t), Dᵢ(−st).
  One triple is Eₖ, Eⱼ, Eᵢ. The other is
  Bᵢ(s,−t), Bᵢ(−s,t), Dᵢ(st). The third entries are
  perpendicular, giving 45° between Bᵢ(s,t) and Eᵢ.

This determines the D as unordered pairs in the coordinate
planes. The four B at index i split in two pairs perpendicular
to the respective Dᵢ. The required angle with Eᵢ leaves just
two directions in each of these planes, and both must occur.
Each Pᵢⱼ(s) is the common normal of Eₖ and Bᵢ(s,t), for **both**
t. Thus the image sign in position j on the B labels depends
only on s. Since the two P labels are distinct, this sign is
εᵢⱼ s for a fixed sign εᵢⱼ, and the image of Pᵢⱼ(s) is then
Pᵢⱼ(εᵢⱼ s). The D labels are determined too by their incidence
with B.

Finally Pᵢⱼ(s) and Pⱼᵢ(s) are adjacent, giving εᵢⱼ = εⱼᵢ.
Axis reflections act by εᵢⱼ ↦ δᵢδⱼεᵢⱼ. Only the product of the
three signs survives, since isometries fixing the labelled axes
can only change axis signs. Both possibilities occur, by taking
the given placement and its conjugate under √2 ↦ −√2. Their
squared-cosine field is exactly ℚ(√2), for example by taking
the squared cosine between B₁(+,+) and B₂(+,+).

## 4. Checking the control graphs

Run [half_angles.py](half_angles.py) with assertions enabled.

    python3 -B half_angles.py

It reads the 50 control graphs, tries the reflection marks first,
and verifies distinctness and every edge and nonedge of each
reconstruction by exact integer arithmetic. Peres is the second
input. The largest closure there from a reflection start has
17 rays. On all other inputs a reflection start recovers the
whole graph. These are sample counts, without any exhaustiveness
claim by order or any assumption of ray-criticality.
