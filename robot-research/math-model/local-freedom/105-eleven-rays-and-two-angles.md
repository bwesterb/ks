# Exact freedom of the right angles on up to eleven rays

Let G specify m perpendicular pairs on n **labelled, distinct
real rays** in three dimensions, 2 ≤ n ≤ 11. A faithful placement
has exactly the specified perpendicularities. Write p = 1 if G
contains the Petersen graph, p = 0 otherwise.

**Theorem, small finite graph check plus coordinate proof.** At
every placement the space satisfying the specified pairs is
smooth of local dimension

    2n − 3 − m + p          after removing rotations.                 (1)

This counts actual parameters, including at exceptional placements.
One can work in a local slice by fixing a unit representative of
one ray and the bearing of a second. If there are finite symmetries
the quotient by those symmetries has the same dimension. Requiring
faithfulness is an open restriction. **Rational directions are
dense** even when one requires exactly the same perpendicular pairs
as at the given placement. Rational here refers to a representative,
without unit normalisation.

Here is the quantitative result within one edge of the maximum
from [104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md).
Count unlabelled graphs having faithful placements. The last three
columns count graphs by their actual dimension.

| n | m | No four-cycle | Faithful | One parameter | Two | Three |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 16 | 2 | 1 | 1 | 0 | 0 |
| 10 | 15 | 34 | 33 | 0 | 32 | 1 |
| 11 | 18 | 11 | 4 | 4 | 0 | 0 |
| 11 | 17 | 146 | 138 | 0 | 137 | 1 |

In particular the common 11-ray, 17-edge pieces still have genuine
freedom. They admit a two-parameter description in all but one
case. The exception has only **one** internal basis, since the
eleventh ray must complete an edge of the Petersen graph.

## 1. Removing rays of degree at most two

Work with a local choice of unit signs and differentiate the edge
equations x·y = 0 on the product of spheres. At x, their gradients
in the two coordinates of x are its neighbours in the plane x⊥.
Any two of these are independent. In a linear dependence of the
equations' differentials, the edges with nonzero coefficient thus
form a graph of minimum degree at least three. This is the usual
equilibrium condition for a stress,

    Σ_{y adjacent to x} λₓᵧ y = 0,          λₓᵧ = λᵧₓ.

Equivalently we can delete vertices of degree d ≤ 2, one at a time.
Each removed ray contributes exactly d independent rows of the
Jacobian. On restoring the ray we have two parameters, one, or
none as d is zero, one, or two. In the last case take a cross
product. All statements are local at a given placement, so any
required distinctness persists.

## 2. Just seven graphs to check

Every subgraph has no four-cycle and passes the determinant signs
of 104f §2. Among graphs of minimum degree three the following
list is exhaustive through order eleven. Each group of three
letters denotes all three edges. A pair denotes a single edge.

~~~
A ahi bfg cej aj bi cg de df dh
B aij bej cdi ah bg cg df ef fh gh
C bfj cei ah ai aj bg cg de df dh gh
P ah ai aj bf bg bj ce cg ci de df dh ej fi gh
D adk bck ehj fgi aj bi ch dg ef
E adk bck efj aj bi ch dg ei fh gh gi
F aij bgh cdk ak bk cf de eh ej fg fi
~~~

Here and below P denotes the Petersen graph. The list comes from
[through_eleven.py](through_eleven.py). Using minimum-degree
extension as in 104f, retain every graph without a four-cycle
through order nine, then require at least 13 and 15 edges at orders
10 and 11. The parent of any required graph is retained, since
deleting a vertex of least degree loses at most floor(2m/n) edges.
The thresholds include all graphs of minimum degree three. None
occur through nine. At ten, four of five pass signs. At eleven,
three of nine do.

## 3. Coordinate checks at every placement

Use the coordinate axes X,Y,Z. A notation such as e = i × d always
denotes a ray. Each such step accounts for two independent equations
as in §1. Put

    L(u,v) = (u·u)v − (u·v)u.

This is the projection onto u⊥ up to scale. All remaining conditions
below are ordinary dot products. The scalar coordinates x,y,z are
finite and nonzero because the rays are distinct from the axes in
their planes, with the extra chart checks for C and P given below.

**A.** Fix a,h,i = X,Y,Z and take
j = (0,1,x), b = (1,y,0), d = (z,0,1).
Take e = d × j and f = d × b, then c = L(j,d) and g = L(b,d).
The remaining condition c⊥g says

    (xyz)² + xyz + 1 + y²z² + y² = 0.

This is impossible over the reals.

**B.** Fix a,i,j = X,Y,Z. Write
b = (1,x,0), c = (1,0,y), e = (−x,1,0), d = (−y,0,1).
Then f = (1,x,y), g = (xy,−y,−x), and h = a × f.
The last equation h⊥g reads x² = y², with nonzero derivative.
Thus even at the maximum of sixteen pairs there is a continuous
angle. Axis reflections put x = y > 0.

**C.** Fix a,h = X,Y. Write i = (0,1,x), j = (0,1,y),
d = (1,0,z). Set e = i × d, f = j × d, c = L(i,d),
b = L(j,d), g = b × c. Now g⊥h requires

    z(x−y)(x+y) = 0.

Since x ≠ y, we have x = −y and the derivative is nonzero.
To check the chart, d cannot equal Z, since e would be a.
If i = (0,I,J), j = (0,K,L), the last condition reads
J²K² = I²L². Neither J nor L vanishes. A zero I or K
would force i = j.

**P.** Fix a,h = X,Y, and write i = (0,1,x), j = (0,1,y),
d = (1,0,z), g = (1,0,w). No further pair of the Petersen graph
can be perpendicular, since each nonedge is joined by a path of
length three. In particular none of the four rays can equal Z.
Take

    b = g × j,       c = g × i,       e = j × d,       f = i × d.

The conditions b⊥f and c⊥e give **the same polynomial**
1+xy+zw = 0, up to sign. It has nonzero derivative. This gives
one dependence, and the last edge follows identically from the
others. This is the altitude configuration discussed in
[round 25](../../notebook/25-minimality-and-the-sphere.md).
The redundancy holds even before checking the chart. The two
cross-product scalar products coincide because g,d are both
perpendicular to h and i,j to a, with a⊥h. Every edge can be
the last one since the graph is edge transitive.

**D and E.** Fix a,d,k = X,Y,Z. Take b = (1,x,0),
c = (−x,1,0), j = (0,1,y), g = (1,0,z).

* In D put h = c × j, i = b × g. The last condition on
  e = L(j,c), f = L(g,b) is
  x(y²−z²)+yz = 0. Its coefficient of x cannot vanish.
* In E put h = c × g, i = b × g. The last condition on
  e = j × i, f = j × h is
  yz(x²−1)+x(z²+1) = 0. Its coefficient of y cannot vanish.

**F.** Fix a,i,j = X,Y,Z, and write
k = (0,1,x), f = (1,0,y), e = (1,z,0), b = (w,−x,1).
Here b⊥k and b ≠ a allow the last normalisation. Set c = k × f,
d = k × e, h = b × e, g = b × f. The conditions c⊥d and h⊥g are

    1+x²−xyz = 0,
    wxz−wy+x²+xyz+1 = 0.

The first determines z. In the second the coefficient of w
cannot vanish because the constant term becomes 2(1+x²).

These computations use all incidences in the table. Whenever
an orthogonal pair is written in a coordinate plane, picking its
first ray uses one scalar and the other is its unique mate.
All frames fixed in the calculation use exactly the three
rotational parameters. The displayed nonzero derivatives
therefore prove the full differential rank counts. Except for
A, the script exhibits a faithful integer example for every row.

## 4. Consequences for all the graphs

Deleting degree-zero, one and two vertices never removes any
of a Petersen subgraph. If present, that subgraph must be
the entire remaining core. Its vertices allow no further edges,
and an outside ray has at most two contacts with them. Indeed
any two nonadjacent Petersen vertices have a common neighbour,
so contacts have to form a clique. Thus the only dependence
is the one in P. All other rows are independent, and in P we
can drop one edge without changing the solution set. The implicit
function theorem gives (1). The argument allows additional
perpendicularities throughout.

For rational approximation in the frames of §3, approximate
the free scalars by rationals and compute the dependent ones
with the displayed formulas. The resulting directions have
rational representatives. On restoring degree-one rays choose
nearby rational directions in the corresponding perpendicular
plane, for instance by projecting rational approximants.
Cross products work at degree two. Finally rational rotations
are dense, as seen by using nonzero rational quaternions in
the rotation formula. Applied to the **full** graph of the
starting placement this preserves all equalities. Avoiding
additional perpendicularities and coincidences is open.

## 5. A faithful placement test

For any such graph repeatedly remove a vertex of degree at
most two. The following three conditions together are necessary
and sufficient for a faithful real placement.

1. The original graph has no four-cycle.
2. The remainder is empty or one of B, C, P, D, E, F.
3. There is no induced Petersen graph minus one edge.

Necessity follows from §§2–3. Start with a faithful placement
of the remainder. Restore one vertex at a time, keeping all
three conditions. At degree two the new ray cannot coincide
with an old one since the two specified neighbours have no
common neighbour in the parent and the parent is faithful.
At smaller degrees distinctness is immediate by choosing the
ray freely in the allowed set.

It remains to prevent unintended perpendicularities. If an
unspecified edge holds at a placement, (1) shows that imposing
it cuts the local dimension by one unless the edge creates a
Petersen graph. That exception is impossible by condition 3,
since in a placement the Petersen graph is induced. Thus the
zero set of each extra edge is closed with empty interior in
the smooth space of distinct placements. Avoid their finite
union, perturbing the parent as well if necessary. This proves
sufficiency. In particular no numerical tolerance enters the
counts.

## 6. Checking

Run `python3 -B through_eleven.py` here with Python 3.10 or
later and assertions enabled. The script checks the graph list,
the integer examples, edge transitivity and the table of faithful
counts. Of the 146 graphs at 11 rays and 17 pairs, eight fail
condition 2. One of those also fails condition 3.
