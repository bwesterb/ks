# At least six exceptional pivots through 31 rays

Fix **any** extension of the 2-adic valuation to ℝ. In a real
three-dimensional KS system through 31 rays at least **six**
distinct rays have two perpendicular neighbours whose squared
cosine is nonintegral at this place or reduces outside 𝔽₂.
Here the two neighbours are both perpendicular to the pivot,
and necessarily nonorthogonal to one another.

This strengthens the bound of four in [069](069-monsky-at-the-angles.md)
for small systems. It uses a finite verification. In particular
if all residues from the squared-cosine field are in 𝔽₂, each
of these six planes has a dyadic denominator. The statement also
applies to irrational and transcendental placements with no
assumption on the residue field.

Use an induced ray-critical subset. Its exceptional pivots
remain exceptional in the whole set. Write G for its full graph
and P for the exceptional pivots in this subset. Each vertex is
in a basis and has degree at least three. Otherwise it can be
restored after deletion, using zero if uncovered and inspecting
its two mates if of degree two.

## 1. Cutting along P

Use the classes of edge frames for q = 2 from 069 §3, and their
proper three-colourings. All edges incident to a vertex outside
P belong to a single class. Each component of G−P and its
immediate neighbours in P therefore belong to one class. We say
a class touches a vertex if an edge of the class uses it.

**At most one component of G−P has just two neighbours in P**,
provided 4 ≤ |P| ≤ 5. There are none with fewer neighbours by
[051](../connectivity/051-cuts-and-types.md). To prove the first
claim, let the two neighbours be p and q. The graph minus p and
q is disconnected, since there are still other vertices of P.
By [054b](../small-cuts/054b-two-vertex-cuts.md), p and q are
nonorthogonal and there are exactly two components. Restoring
p and q on the side in question gives a properly three-colourable
graph. In particular neither terminal is forced to one, so this
must be the small side of 054b. It has six or eight internal
vertices, and its sole forbidden pair of bits has at least one 1.

If two such components exist, remove both. At most nineteen rays
remain. For each of the two forbidden strings choose one position
where it has a 1. On the remainder prescribe zero at the two
chosen vertices, possible by [051c](../connectivity/051c-sharp-two-zeros.md)
and [037b](../prescribed/037b-forced-one.md) if they coincide.
Both components can now be restored, a contradiction.

## 2. Reducing five pivots to three marked sides

Suppose |P| ≤ 5. Some class A sees all three colours on
S = P ∩ V(A), and S is proper in P by 069. Other classes can
touch only **one** of the colour groups of S. Moreover for any
pair of endpoints in any given class their reduced squared
cosine is 1 if their colours agree, 0 otherwise. In particular
the equality or inequality of two colours is independent of
the witnessing class.

If x is a singleton colour group of S, try selecting x alone
on P. That assignment extends on A. Any class missing x can
leave its exceptional vertices off if they use at most two
colours there.

If |P−S| = 1, every class other than A sees at most two colours
on P. Thus for **each** singleton x of S some other class must
touch x and the outside vertex u with the same colour. Otherwise
selecting the colour of x wherever it occurs works. These two
vertices are nonorthogonal, so the class has an internal vertex.
Its component has just x,u as neighbours in P. But S has at
least two singleton groups, contradicting §1. This also eliminates
|P| = 4.

Hence S = {x,y,z} with three different colours, and P−S = {u,v}.
If another class sees all three colours on P it must touch
u,v and one member of S, say x. In that case select x alone
on P. On A and the other class use the colour of x. Every
further class touching x touches no other pivot, since each
pair involving x now has different colours in one of these
two classes. A class missing x can touch at most one of y,z
and one of u,v, so can leave both off. This would colour X.

Consequently for each a in S there must be a class other than A
where a has the same colour as at least one of u,v. Otherwise
we could select just a on P. If such a class touches only two
pivots, they give a component as in §1. Therefore for at least
two different a the witnessing classes touch a,u,v. These two
classes have u,v in common, so u,v have equal colours there.
Thus all three marks have one colour in each such class.

In particular, say for a = x,y, the squared cosines to each
of u,v reduce to 1. The same holds for a = z. Indeed express
u in the frame of A. The span of x,y has Gram determinant a
unit since x,y reduce to distinct axes. Its projection of u
has integral coordinates reducing to the sum of those two axes.
The remaining coefficient along x×y is integral by the norm
equation and reduces to 1. Hence u reduces to (1,1,1), and
likewise v. This proves the assertion for z.

All classes other than A now see just one colour on their marked
vertices, if any. Divide them into three sides according as they
touch x,y,z, assigning any that touch none arbitrarily. On each
side include its own central mark a and u,v even when isolated.
The internal vertices of the three sides and of A are disjoint.
All constraints are accounted for. The marked vertices of each
side are independent, and its classes admit proper three-colourings
agreeing on **one common colour** for the three marks. The sides
are induced graphs on their vertex sets, since there are no edges
between their marks. Internal vertices have all their edges and
bases there.

The type of each side on a,u,v includes 000 and 111. It must
**omit 100**, otherwise use the singleton a in A and 000 in the
other two sides. More generally, for neither choice of each of
u,v can the three sides together allow exactly one of x,y,z.
Also A itself must forbid 000.

## 3. The finite type check

Code a type by the mask whose bit a+2u+4v is set if those
three values extend. The possibilities from §2 are 129,133,…,253.
We need lower bounds for the size of each side, **including**
its three marks. Retain the following necessary conditions.

* The graph has no four-cycle. All internal vertices are in
  triangles and have degree at least three.
* A proper three-colouring exists with all three marks the same
  colour. The actual type omits 100.

The minimum sizes for these graph conditions in the indicated
mask order are

    16 15 15 14 15 13 15 12 15 15 14 13 14 12 13 10
    15 14 14 13 14 12 13 10 14 13 15 10 13 10 10  7

They are lower bounds for real systems. For three sides of
sizes n₁,n₂,n₃ the total is n₁+n₂+n₃−4 plus the internal
vertices of A, since u and v have each been counted three times.
The following triples of types cost at most 31 and never allow
exactly one of x,y,z to be selected, for any choice of u,v.

| Least total | Masks, up to permuting sides |
|---:|---|
| 29 | 129,189,253 |
| 31 | 129,157,253 or 129,181,253 |
| 31 | 137,185,253 or 161,173,253 |
| 31 | 137,189,249 or 161,189,237 |
| 31 | 141,177,253 or 169,169,253 or 189,189,193 |

Thus A has at most two internal vertices. With one vertex it
would have to touch all three colours, impossible. With two
vertices they must be adjacent and each touch two marks. They
have exactly one common mark by the four-cycle condition. This
gives a triangle and precludes every edge between marks, again
by four-cycles. Selecting one internal vertex would allow 000.
Hence A has no internal vertices. Since 000 must fail, **x,y,z
are an actual basis**.

Here is the replay. Run `python3 -B branches.py` in this folder,
with a C++20 compiler and assertions enabled. An optional single
argument is the saved output of
[low_degree_mates --list 17](../connectivity/low_degree_mates.cpp).
The [driver](branches.py) compiles [branches.cpp](branches.cpp).

1. Use the complete list of 5,783,223 triangle-covered graphs
   without four-cycles through 17 of [051g](../connectivity/051g-low-degree-mates.md).
   Through order 15, restore zero, one or two further uncovered
   marks, marking a total of three vertices. At least one of u,v
   is covered, since otherwise switching them off in 111 gives
   100. For an uncovered mark try all sets of unmarked neighbours
   in the covered graph at mutual distance at least three,
   measuring distances after earlier attachments. Adjacency would
   put the mark in a triangle, and distance two would make a
   four-cycle. No two marks can be adjacent.
2. Test the internal degree bound and proper colouring. For each
   assignment of the marks, branch on selecting a permitted vertex
   in the next unmet triangle. A vertex lying in no triangle is
   already prescribed. This computes the entire mask. The only
   missing mask through order 15 is 129, which requires all three
   marks to be in triangles since 111 extends and no mark can be
   switched off. At orders 16 and 17 group the vertices by equal
   bits across all colourings and try every triple within such a
   block. This includes all possibilities for 129.
3. Compute the displayed table from the prices. In testing which
   graphs are required, allow the full slack up to 31 to be spent
   on any one side. The driver checks the storage limits of the
   enumeration against this calculation. Only 129 can need sizes
   above 15. Its size 18 is handled below.
4. Join the marked graphs on u,v in both orders, adding the
   central triangle x,y,z. This gives 8,434 distinct labelled
   adjacency tuples after removing exact duplicates. After testing
   for four-cycles there are 48 on 29, 960 on 30 and 7,016 on 31.
   **All 8,024 fail** the [squared-cosine interval
   test](../squared_intervals.hpp) at depth eight. It uses
   nonnegative squared overlaps, basis sums, projection bounds
   on perpendicular pairs and the three-edge product formula
   in [049f](../fields/049f-local-squared-cosines.md). All
   contractions round outwards and the subdivisions cover
   their parent intervals.

## 4. The possible 18-ray side

If the side with mask 129 has eighteen vertices, the other
two must be the ten-ray 189 and seven-ray 253. We use only
those two sides. Write their central marks as x and y, so
x ⟂ y. For this paragraph all vectors are unit.

The function `endpoint` checks the following two incidences in
**every** minimum graph of the respective types.

* In 189, the common perpendicular of x,u and the common
  perpendicular of x,v are perpendicular to each other. Thus
  the projections of u,v on x⊥ are perpendicular.
* In 253, the projections of y onto u⊥ and v⊥ are perpendicular.
  Indeed each direction is witnessed as the common normal of
  u or v and its respective common perpendicular with y.

Choose axes x,e,f and write

    u = A x + B e,     v = C x + D f,     y = E e + H f.

Both A and C are nonzero by independence of the marks.
The second condition gives

    0 = 1 − B²E² − D²H² + ACBD EH
      = A²E² + C²H² + ACBD EH.

This is impossible. The sum of the squares is positive and
at least 2|ACEH|, while |BD| ≤ 1. This closes the last case
and proves the theorem.
