# Two forests and a simple graph between their components

Use a ray-critical uncolourable family of real rays with rational
squared cosines and turn rank four over ℚ modulo π, using all
geometric bases and perpendicularities. By
[081d](081d-equality-at-four-angles.md) use the five labels of
rational representatives, given by squared lengths

    A = 1,      B = a,      C = 2,      D = 6,      W = 3,

where a is squarefree and 5 modulo 24. A frame means either
a geometric basis or an extra perpendicular pair completed
by a dummy slot. Use the incidence graph of original rays and
frames. Call a frame *mixed* here if it uses an original ray
on each side of the following partition.

| Side | Labels | Possible components |
|---|---|---|
| Rows | A, D, W | A alone or D and W |
| Columns | B, C | B alone or C alone |

On each side keep its rays, **every frame meeting them** and
their incidences. Use the connected components as rows and
columns. An isolated ray in the induced ray graph thus also
gives a component, with its incident frames.

**Theorem, by hand.** Both sides are forests. Any row and
column share **at most one frame**. In particular every
mixed frame can be stored in a different cell of a rectangular
array. Every pentagon of the ray graph corresponds to a
rectangle of occupied cells with three sides using one
pivot each and the fourth side using two. The correspondence
is bijective. Opposite sides have equal total denominator
length, as specified below.

This needs **no prescribed pentagons or denominator primes**.
The restriction to rational squared cosines and minimum turn
rank is important.

## 1. Which transitions move at which primes?

For prime p the length of a transition is the nonnegative
denominator exponent of the squared cosine, using the angle
between nonpivot slots of the two frames. Either complementary
angle works. The distance between arbitrary frames is the
maximum such exponent among their nine squared cosines. This
is twice the distance of [111](../frame-tree/111-denominator-distances.md).
Equivalently it is −2 times the least valuation of an entry
of the transition matrix of unit frames. The least valuation
is nonpositive by the sum of squares.

Take p = 3 and take any prime q dividing a with q ≡ 5 modulo
24. Such a q exists by 081d. The lengths obey

| Pivot | At 3 | At q |
|---|---|---|
| A | zero | positive except for 45° |
| D | zero | positive |
| W | zero | zero |
| B | positive | zero |
| C | positive | zero |

Here 45° includes complementation. For the zero entries,
the doubled phase z of a turn at squared length d has norm
one in ℚ(√−d). Its trace is 4 cos² θ−2. When −d is nonsquare
in the local field, z and its conjugate have equal valuation
and therefore valuation zero. At three this applies to A,D,W,
at q to B,C since v_q(a) = 1 and −2 is nonsquare modulo q.
At W the phases are torsion by 081d.

For the other entries, one positive length suffices at each
label. Indeed by the rank-one condition all nontorsion phases
at that label have equal nonzero powers up to inversion. Trace
denominators are raised to the corresponding absolute powers
by the monic trace polynomials as in
[081f](081f-three-pentagon-shapes.md). On A,B,C,D torsion
is possible only at A and only for 45°, by the integer trace
test of [081b](081b-four-independent-angles.md).

Write t for a squared cosine at a pivot. The square class
of t is the product of the neighbouring labels and that
of 1−t is d times this product. If t and 1−t have odd orders
at a prime then both have negative order, since their sum is
one. We use [081c](081c-equality-at-five-classes.md) for
the following witnesses.

* At A some turn connects B to A or C by the connectivity
  of 081c §3. Apply the test at q.
* Use a BD extra pair. At D compare its B neighbour to
  the W in a WCD basis, giving the test at q. At B compare
  its D neighbour to the A in an ABB basis, giving the test
  at three.
* Some C with an A neighbour has a D or W neighbour.
  Otherwise choose all W, all A and B of one fixed index,
  and the C of positive sign of other indices having an A
  neighbour. These are independent by the index and sign
  rules of 081c §1. They meet AAA and ABB by index, ACC
  by index or sign, and WCD at W. This contradiction supplies
  a turn at C for the test at three.

This proves the table. In particular the two nonconsecutive
turn requirements of 081f for rings hold even in the absence
of its mixed pentagon.

## 2. Additivity along each side

On a path of frames in one column, changing pivot at every
intermediate frame, the distance at three is the sum of the
transition lengths. Every summand is positive, by §1, and
[080 §1](080-integral-turns-in-every-ring.md) proves additivity.
Consequently columns are trees. Also the distance at q is
zero along such a path.

Along any row the distance at three is zero. Thus a row and
a column cannot share two frames. There are no AD, AW or DD
perpendicularities and W is independent, by 081c. Similarly
BC is impossible. This gives the component types in the table.

In an A row, any *internal* pivot on a path of pivots compares
two A neighbours. Its turn cannot be 45° since the squared
cosine is a rational square. Thus the transitions of positive
length at q form one interval, possibly empty, and their
lengths add by 080. Multiplying at either end by an integral
orthogonal matrix preserves the minimum entry valuation since
the inverse is also integral. On a ring all the transitions
would have positive length, impossible.

In a D,W row, D and W alternate on the path. Lengths at q
again add, though there can be internal zero steps. To see
this, scale the nonintegral transitions at D by entries of
least valuation as in 080. Each reduction has rank one, with
both factors isotropic in the two nonpivot coordinates. Between
two successive D transitions the W transition is integral.
Use coordinates in the two adjacent frames with W as one
axis. The factors meeting this transition are proportional
to (1,±i) in the plane perpendicular to the corresponding D,
with the first component along W. The pairing across W is
therefore, up to sign and nonzero factors,

    1 ± cos θ,

where θ is the angle between the two D rays at W. Its squared
cosine is 1/4 by [081f §1](081f-three-pentagon-shapes.md),
so the pairing is nonzero modulo q. Thus the scaled matrix
product has nonzero reduction, proving additivity. On a ring
there is at least one D transition, so this also rules out
rings. This proves the forest claims.

## 3. Counting contacts and pentagons

Write R,S for the numbers of rows and columns. Let T count
bases, E extra perpendicular pairs, N original rays, and M
mixed frames. The original incidence graph has 3T+2E edges
and N+T+E vertices. Separating the two forests duplicates
exactly the M mixed frames without changing the edges.
Consequently

    M = 2T+E−N+R+S,       (R−1)(S−1) ≥ 2T+E−N+1.

The inequality uses M ≤ RS. There are also useful local
bounds. For example, each B component is a tree of B rays
connected by the BB edges of ABB bases or by extra BB pairs.
Every B lies in an ABB basis. Thus one such tree requires
at least half as many **distinct A components** as it has
rays. If A is connected, every B lies in exactly one ABB,
the B components are disjoint pairs, and there are no extra
AB or BB contacts. The same cell restriction applies to the
incidences of ACC bases and WCD bases in a C component.

Consider a rectangle of four occupied cells. Join the two
frames on each side by the unique path in its tree. These
paths form one simple ring. Indeed parallel sides are disjoint
and consecutive sides meet exactly at their corner, by the
one-frame property. The path lengths measured in pivots
therefore sum to at least five. The two column paths have
equal length measured in denominator exponents at three,
since each row is at distance zero there. Similarly the
two row paths have equal length at q by §2.

Conversely, traverse a pentagon as a ring. Successive pivots
are its five rays. Each change of side of the partition takes
place at a mixed frame. There must be a change by acyclicity.
Such changes form a closed walk in the simple bipartite graph
on rows and columns with edges the occupied cells. No edge
repeats because the five frames are distinct. Hence there are
exactly four changes, in a rectangle. The four paths are
forced and their pivot counts are 1,1,1,2 in some order.
The reverse implication follows from the same construction.

## 4. Conway–Kochen

In [Conway–Kochen](../../experiments/local-minimality/ck31.txt)
the rows are one AAA and four DDW, the columns five BB and
three CC. There are **36 occupied cells out of 40**. Of the
37 original frames only AAA is outside the array. There are
174 occupied rectangles.

| Number of pivots | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|
| Rectangles | 70 | 44 | 38 | 16 | 4 | 2 |

Run [components.py](components.py) with Python 3 to check
both metrics on all tree paths, count the rectangles and
compare with a direct list of pentagons. For distances at
an extra pair the dummy slot can be omitted from the calculation.
The row and column sums of squares in an orthogonal matrix
recover the missing entries without increasing the largest
denominator exponent.
