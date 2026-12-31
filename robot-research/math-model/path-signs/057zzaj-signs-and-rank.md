# Path signs, cyclic orders and two small rank tests

**Computer-assisted result.** All **155,613** stored candidate
graphs of orders 25 through 28 fail the following tests for a
placement by distinct real rays in dimension three. It is enough
to require perpendicularity on the listed edges. Additional
perpendicularities are allowed.

One affine system over the two-element field rejects 153,809
graphs. A test of signs on an edge against a basis leaves just
19 graphs. On the same path equations, using magnitudes this
time, elimination modulo five with a one-dimensional lifting
step rejects all 19. The [standalone checker](sign_rank.cpp)
uses integer arithmetic and takes about 1.5 CPU seconds on
these four files together.

This is a new short check on the [stored graphs](../../data/README.md).
It does not check the generation of those graphs. Their
non-embeddability was already established, see
[round 24 §5](../../notebook/24-the-run-of-order-28.md) and
[the earlier sign and sine methods](../../writeup/embeddability.md).
The path identities are from the same methods. We use
[057zzaf §4](../large-stars/057zzaf-ten-bases-twenty-five.md)
for the first elimination and
[072e §1](../rigid-pieces/072e-orienting-every-ray.md) for a
canonical orientation. The bounds on cyclic orders and frame
signs below hold at every order.

## 1. All wedges and all paths

Use a square-free simple graph G on n vertices with minimum
degree three. These conditions are necessary for the graph
of a ray-critical KS system. For the degree condition restore
a vertex outside all bases at zero, or a degree-two vertex in
a basis according to its two mates.

Choose unit representatives. A wedge a,x,b consists of two
edges with distinct endpoints a,b. The middle vertex x is
unique for that pair by square-freeness. Put

    W(a,b) = det(a,x,b),       D(a,b) = a·b.

W is nonzero and changes sign under reversal. Store its value
for a < b. A three-edge walk a,x,y,b with a distinct from y
and b distinct from x obeys

    D(a,b) = W(a,y) W(x,b).                                    (1)

Indeed only the components along the unit vector x×y contribute
to the dot product, and these are the two determinants. In
particular D(a,b) is nonzero.

Equate all products on the right of (1) with the same unordered
endpoints, irrespective of how many such walks there are.
Use product +1 for a return to the same vertex. Taking signs,
encode a negative sign by one. This gives affine equations
over the two-element field. Reversing a wedge toggles its
constant bit. A row has at most four variable positions.

## 2. Exactly n reorientations in the dimension count

Write A for the coefficient matrix on the m wedges, without
the constant bit. When the equations are consistent put

    h = m − rank₂(A) − n.

Changing the sign of a representative at v changes exactly
the wedge signs for triples containing v. The resulting sign
change is in the kernel of A. These n changes are independent.
Indeed, for each x take any three distinct neighbours i < j < k.
The product

    W(i,j) W(j,k) W(i,k)

changes sign exactly when x is reversed. Fixing these n products
positive therefore leaves **exactly 2^h sign assignments** to
test. No information about lengths enters this count.

**Corollary.** There are at most 2^h simultaneous choices of
the cyclic orders of the neighbour lines around every vertex,
where an order may be read in reverse. To see this, in the
plane at x fix a reference neighbour a. Reorient each other
neighbour i locally so that W(a,i) is positive. All now lie
in one open semicircle and the signs of W(i,j) after these
changes give their linear order. This works at every vertex
with the same global assignment of signs.

There is a separate bound for orientations on the listed
triangles. Write B for the triangle-by-vertex incidence matrix
and A₀ for A restricted to columns of wedges whose endpoints
are nonadjacent. All three wedge signs on a triangle are
determined by a single orientation bit by the return equations.
Consequently the dimension of the image of ker A on the
triangle orientations is

    dim ker A − dim ker A₀.

Reorientations act there by the image of B. Hence modulo
vertex signs, the admissible triangle orientations in this
linear test have exactly 2^b classes, with

    b = dim ker A − dim ker A₀ − rank₂(B),       0 ≤ b ≤ h.

In particular, if b = 0 then the sign of the product of
orientations over any set of triangles with even incidence
at each vertex is fixed by the path equations. For this
statement fix a vertex order within each triangle first.

## 3. Test an edge against a basis

In each sign assignment read off the signs of all D given by
(1). For each edge uv and triangle F use

    0 = u·v = Σ_{z in F} D(u,z) D(v,z).

If all three products have the same known nonzero sign, discard
the assignment. An unknown entry simply prevents the test for
that edge and triangle. This is the only test applied to the
individual sign assignments.

## 4. Magnitudes on the same matrix

Give each wedge its positive magnitude s = |W(a,b)| ≤ 1.
The magnitude is one exactly when a,b are perpendicular.
Delete the triangle wedges, whose magnitudes are known to be
one. Each comparison from §1 is now a multiplicative equation

    Π_j s_j ^ C_ij = 1,

with one integer row Cᵢ of the form eₐ+e_b−e_c−e_d, omitting
any deleted or absent positions. Thus modulo two the matrix
is A₀. Write q for its number of columns.

* If the rank modulo five is q then the rational rank is q.
  Each unit row has a positive integer multiple in the integer
  row span. Multiplying powers of the equations forces every
  s to be one. This would give at least three mutually
  perpendicular lines in a plane.
* If the rank modulo five is q−1, try lifting a kernel vector.
  Assign the free coordinate 1 or 2, represent the remaining
  residues in [−2,2], and verify **over the integers** that
  C v = 0. Whenever this works v spans the rational kernel.
  Every coordinate where v vanishes forces s = 1, by the
  same row-span argument. If v has both signs, every s is
  one. Indeed for vᵢ > 0 > vⱼ the positive combination
  (−vⱼ)eᵢ + vᵢeⱼ is in the rational row span. Its equation
  forces both magnitudes to be one, and this works for all
  coordinates of either sign.

Reject whenever these conclusions make one neighbour of
some x perpendicular to two other neighbours of x. The two
others would be the same line in the plane x⊥. Thus even a
one-sided lift can give a contradiction. This step uses no
assumption that a nonedge has nonzero dot product.

## 5. A restriction on the automorphism group

Assume G is connected and has a placement as above. For any
ordered edge (x,y), the subgroup fixing it has order at most
**4·2^h**. When h = 0 it embeds in the group of two independent
sign changes. In general the whole automorphism group has
order at most **8 |E(G)| · 2^h**.

Indeed, the placement gives a sign assignment modulo vertex
reorientations. Its orbit under the ordered-edge stabiliser
has at most 2^h elements. For a graph automorphism g in that
stabiliser preserving this assignment modulo reorientations,
there are unique signs ε satisfying, for every wedge a,z,b,

    sign W(ga,gb) = εₐ ε_z ε_b sign W(a,b).

Uniqueness follows from §2. On this subgroup the pair
(ε_x,ε_y) is a homomorphism, by composing the equations.
Suppose both signs are positive. As x and y are fixed and
ε_x is positive, the ordered semicircle at x starting at y
in §2 is preserved. Thus every neighbour of x is fixed, and
using the wedges starting at y shows their signs ε are all
positive. Repeat from these fixed edges. Connectedness now
gives the identity. This proves injectivity and the bound.
Only a placement for the initial assignment is needed. A
graph automorphism need not act by an isometry of that placement.

## 6. Reproduction

From this directory use C++20 with assertions enabled.

    g++ -std=c++20 -O3 -march=native sign_rank.cpp -o /tmp/sign-rank
    {
        cat ../../data/order25/candidates.g6
        cat ../../data/order26/candidates.g6
        cat ../../data/order27/candidates.g6
        gzip -cd ../../data/order28/candidates.g6.gz
    } | /tmp/sign-rank

The input format is ordinary graph6 with one graph per line.
The checker expects square-free graphs on 4 to 46 vertices
with minimum degree three. Its default mode reports graphs
with h > 8 as open, a cutoff never reached in this run.
The rejection counts are disjoint, in test order.

| Order | Graphs | Path parity | Edge signs | Full rank | Lift | Open |
|---:|---:|---:|---:|---:|---:|---:|
| 25 | 31 | 31 | 0 | 0 | 0 | 0 |
| 26 | 1067 | 1057 | 10 | 0 | 0 | 0 |
| 27 | 524 | 521 | 2 | 1 | 0 | 0 |
| 28 | 153991 | 152200 | 1773 | 14 | 4 | 0 |

For order 28 the numbers at h = 0 through 6 after the first
test are 573, 703, 361, 112, 36, 5 and 1. The maximum h
at the smaller orders is three. The first output on stderr
is the histogram by order, with −1 for inconsistent parity.
Open graphs go to stdout.

A separate run covers all 64 graphs in the intermediate
symmetric file, rejecting 63 by path parity. The last is the
[30-ray near miss](../../notebook/10-near-misses.md). Its
lift has 84 zero coordinates, 60 ones and 24 twos, up to a
common nonzero factor. The forced right angles suffice.

    /tmp/sign-rank < ../../data/symmetric/open_all.g6

For comparison use the [21,153 recorded graphs](../valuations/069e-finiteness-on-the-controls.md).
The following command just computes ranks. The last three
lines give the distributions of h, b and the dimension
of ker Bᵀ respectively.

    xz -cd ../valuations/real46.g6.xz | /tmp/sign-rank --ranks

All pass parity. There are 3723 at h = 0 and 13,242 at h ≤ 2.
The sole order-31 graph has h = 0. **Every one of these
21,153 triangle incidence matrices has full row rank over
the two-element field**, so b vanishes there for the elementary
reason that arbitrary triangle signs can be obtained by
vertex reorientations. These are sample counts, with the
selection and numerical origin of the sample as in 069e.
They imply no universal rank bound for other KS systems.
