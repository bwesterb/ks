# Recovering all squared cosines from local ones

Let X be a finite set of distinct real rays in dimension three,
G its full perpendicularity graph and N(x) the neighbours of x.
With unit representatives put

    c(x,y) = (x·y)²,
    F = ℚ(c(x,y) for all x,y),
    L = ℚ(c(x,y) for x,y having a common neighbour).

Thus L records the angles, up to sign, in each of the planes
perpendicular to the rays. The question is whether **F = L**.

* On a connected graph F/L is a finite multiquadratic extension.
  A direct recovery test uses just the two planes at **one edge**.
* Local isometries agree around every induced cycle of length five,
  six or seven. Length eight can fail. The short cycles give another
  test and a degree bound.
* Every one of the **153,991** saved order-28 candidate graphs
  passes both tests. In 152,519 of them two local squared cosines
  would generate F in any real placement. In the rest three local
  scalar parameters suffice.
* The equality fails in general even for ray-critical KS systems.
  The tree in [049c](049c-arbitrary-fields-and-a-motion.md) admits
  L = ℚ and **[F:L] = 2^(4k−2)** on 28k+22 rays for every k ≥ 1.

The graph tests presume only the stated graph conditions. The
census makes no existence claim about placements or about candidates
of higher orders.

## 1. Two planes at an edge

For x perpendicular to u, u perpendicular to v and v perpendicular
to y, projection on the common normal of u,v gives

    c(x,y) = (1−c(x,v))(1−c(u,y)).

Hence distances up to three in G already have their squared cosines
in L. A stronger propagation rule uses a set of starting rays.
Throughout, **closure** repeatedly adds any vertex with two distinct
known neighbours. It is the common perpendicular of those rays.

Choose an edge uv and use axes u,v,u×v. Besides these axes, take
any number of neighbours on each side as starting rays, of the forms

    (0,aᵢ,1) in N(u),        (bⱼ,0,1) in N(v).

Omit a common neighbour of u,v from the starts since closure
already supplies it. We may choose the third axis as a frame
direction even if that ray is absent from X. Suppose at least
one start is used on each side and the closure of u,v and the
starts is all of G. Then

    F = L = ℚ(a₁², b₁², aᵢ/a₁ for i>1, bⱼ/b₁ for j>1).              (1)

Indeed aᵢ² is obtained from c(v,xᵢ) = aᵢ²/(1+aᵢ²). The identity

    2 aᵢ a₁ = c(xᵢ,x₁) (1+aᵢ²)(1+a₁²) − 1 − aᵢ² a₁²

then puts the indicated ratio in L. The other side is identical.
In the frame scaled by b₁,a₁,1 along its axes, the starting rays
have homogeneous coordinates in the field on the right of (1)
and the metric is diag(b₁²,a₁²,1). A common perpendicular is the
kernel of two independent linear equations over that field.
So it contains all projective ratios in the scaled frame and every
squared cosine. This proves (1).

In particular, two starts give two actual local squared cosines
as generators. Three starts need only those two and a ratio of
slopes in one plane. All the quantities in (1) are unchanged
by the sign choices on the frame axes.

## 2. Two starts, one seed and a pentagon

For a square-free graph of minimum degree at least three, with
square-free meaning no four-cycle even with chords, the following
conditions are equivalent.

1. Some triangle and one more vertex generate the graph by closure.
2. Some edge u,v and two starts as in §1 generate the graph.
3. Some five-cycle generates the graph.

Any five-cycle in such a graph is induced. A generating one cannot
already be the whole graph. The first addition must complete a
triangle on an edge, since two nonadjacent cycle vertices already
have a common neighbour. From this triangle and the opposite
cycle vertex we recover the two missing cycle vertices. Conversely,
given the edge and its two flanking cycle vertices, closure recovers
the opposite vertex. This gives both 1 and 2 from 3.

For the other direction look at the union S of the two neighbourhoods
of an edge u,v, including u,v. Apart from those two vertices, write

    U = neighbours of u only,     V = neighbours of v only,

and allow a single common neighbour. Here U and V exclude the
endpoints themselves. There is no edge from U to V since it would
complete a square. Each side induces a matching and isolated
vertices. A common neighbour has no further neighbours in S, again
by the square exclusion. In particular S cannot be the whole graph.
With u,v known, the only possible additions in S are the common
neighbour and mates of known vertices in the two matchings.

In case 2, the starts are one vertex per side. In case 1 let the
triangle be u,a,b and the extra seed y. If the seed were adjacent
to a vertex of the triangle, all four would belong to the closed
neighbourhood of that vertex. No outside vertex could have two
neighbours there. The graph cannot be that neighbourhood either,
by minimum degree. Thus y has no neighbour in the triangle. The
first addition v must be adjacent to y and to one triangle vertex,
say u. Now use the edge u,v. The known vertices on the sides are
the matched pair a,b and the vertex y.

In either case take the first addition outside S. Its two known
neighbours must be one on each side, since two on either side
already have a common neighbour. They form a five-cycle with u,v
and the added vertex. The side vertices of that cycle recover the
original starts, using their mates if necessary. This proves 3.
It explains the agreement with the minimum-one column of
[035](../one-generator/035-reconstructing-from-one-ray.md).

## 3. Local isometries

Assume G is connected. Orient one edge as the first two coordinate
vectors. Once we have orthogonal unit representatives u,v, each
other neighbour w of v is

    w = α u + β (u×v),       α² = c(w,u),       β² = 1−c(w,u).

Walking through G therefore puts all unit representatives in one
finite extension K of L obtained by adjoining square roots of
nonnegative elements of L. The graph with only a single vertex is
trivial. Thus F/L is multiquadratic, as any intermediate extension
of the elementary abelian Galois extension K/L is. Each automorphism
of K over L gives a real placement with the same labelled graph and
identical local squared cosines. Distinct rays and nonzero products
stay distinct and nonzero. To prove F = L it suffices to show these
placements preserve all squared cosines.

For the next result suppose each vertex has two neighbours which
are **not perpendicular to each other**. Minimum degree three
suffices. Compare any two placements with the same local data.
For each edge e = uv there is a unique Tₑ in SO(3) identifying
the rays in N(u) ∪ N(v) between the two placements.

To see this use the two frames at u,v as in §1. On the u side
the squares and all pair products of the aᵢ are fixed. Hence
that whole list is fixed up to simultaneous sign, and it is nonempty
by the neighbour hypothesis. There is one independent sign on the
other side. The two relative signs give a unique choice of signs
of the frame axes with determinant one. This proves existence and
uniqueness. For consecutive edges e,f meeting at v,

    Tₑ⁻¹ T_f = I or Rᵥ,             Rᵥ = 2vvᵀ − I.

Indeed the relative rotation preserves v as a ray and fixes all
rays in N(v). Two nonorthogonal ones force the same sign on their
unit vectors, hence the transformation on v⊥ is ±I. The second
possibility Rᵥ is a half turn.

## 4. Induced cycles of lengths five through seven

**Lemma.** On any such cycle all Tₑ are equal.

Going round the cycle the relative rotations telescope. Thus a
subset of its vertices in cyclic order has half turns multiplying
to the identity. We show only the empty subset can do this.

We use three elementary facts about distinct rays x,y.

* The rotation RₓRᵧ is nonidentity with axis x×y. It is a half turn
  only for perpendicular x,y, when it is R along that normal.
  Indeed for a half turn the two factors must commute, so their
  rank-one projectors commute.
* If four half turns multiply to the identity, the four axes are
  coplanar when the first two are distinct. Equating the product
  of the first pair to the reverse product of the other pair shows
  the two normals agree as rays.
* For consecutive vertices 1,2,3 write p₁₂ for the ray 1×2.
  Then p₁₂ is not perpendicular to 3, since otherwise 3 would lie
  in span(1,2) and be perpendicular to 2, forcing 3 = 1 as rays.
  For four consecutive vertices, p₁₂ and p₃₄ are also not
  perpendicular, since

      (1×2)·(3×4) = (1·3)(2·4) ≠ 0

  by the absence of chords. Here numbers in dot and cross
  products denote unit representatives.

One or two chosen vertices are impossible. Three require a
mutually perpendicular triple, impossible on the induced cycle.
For four, some pair is two steps apart since four indices cannot
be disjoint from their translate by two modulo the cycle length.
If all four rays lie in one plane, the intermediate vertex is its
normal. This would give it four neighbours in the cycle.

For five chosen vertices there are at most two runs of consecutive
choices, with a cyclic starting point chosen freely. In a run of
four or five, collapse its first two pairs to p₁₂ and p₃₄.
There are now three half turns, with two axes not perpendicular.
For runs of lengths three and two collapse a pair in each. The
remaining vertex of the run of three is not perpendicular to its
pair normal. Six chosen vertices are consecutive and reduce to
three pair normals, with the same contradiction.

Finally, with seven chosen, replace consecutive pairs by their
normals, leaving p₁₂,p₃₄,p₅₆,7. The first two are distinct, since
three consecutive rays cannot be coplanar. Thus these four axes
must lie in one plane. Its normal is in span(1,2) and is
perpendicular to 7, so it equals 1 as a ray since 2·7 ≠ 0.
The same normal is in span(5,6), hence equals 6. This is impossible.
The lemma follows.

**A graph criterion.** Identify all edges of each induced five-,
six- or seven-cycle, taking the transitive closure on edges.
For any resulting class take the union of the neighbourhoods of
all its endpoints. If ordinary two-neighbour closure of this union
reaches G, then F = L. The common rotation works on the union by
the lemma, and then on each further ray by the unique common
perpendicular. With g edge classes there is always the bound

    [F:L] ≤ 2^(g−1).

After identifying the first class by a common rotation, visit the
classes in any connected order through shared endpoints. Each
new relative rotation has at most two possibilities. Thus there
are at most this many conjugate lists of all squared cosines.

**Eight can fail.** In order take the rays

    (1,0,0), (0,1,0), (1,0,√2), (−√2,√2,1),
    (1,1,0), (1,−1,0), (1,1,2), (0,2,−1).

Direct dot products give an induced eight-cycle with no other
perpendicularities. The local values, at distance two, are
rational, while c(3,7) = (1+2√2)²/18. The neighbours at each vertex
are nonorthogonal, so the local rotations are unique as in §3.
This example tests the cycle lemma by itself.

## 5. Tests on graphs

Use the graph6 files from [035](../one-generator/035-reconstructing-from-one-ray.md),
retaining minimum degree at least three. In every tested graph,

* induced cycles through length seven put **all edges in one class**,
* through length six some class already has all rays in the union
  of endpoint neighbourhoods,
* even with five-cycles alone, the closure of that union for some
  class reaches the whole graph.

The table gives additional counts. The two-start and three-start
columns use the least number of extra neighbours at an edge in
(1). The last two columns count graphs in which **all** edges are
in a single class at the indicated cutoff.

| File | Tested | Two starts | Three starts | 5 only | 5 and 6 |
|---|---:|---:|---:|---:|---:|
| [25](../../data/order25/candidates.g6) | 31 | 29 | 2 | 0 | 30 |
| [26](../../data/order26/candidates.g6) | 1067 | 1060 | 7 | 19 | 968 |
| [27](../../data/order27/candidates.g6) | 524 | 520 | 4 | 25 | 475 |
| [28](../../data/order28/candidates.g6.gz) | 153991 | 152519 | 1472 | 36 | 138600 |
| [Eleven bases, 232 inputs](../../experiments/interval-test/eleven.g6) | 188 | 170 | 18 | 163 | 187 |
| [Eleven bases, 417 inputs](../one-generator/eleven417.g6) | 371 | 351 | 20 | 332 | 370 |
| [Real controls](../../experiments/interval-test/real.g6) | 50 | 49 | 1 | 5 | 42 |
| [Forced graph inputs](../../experiments/rigidity/forced-graphs.g6) | 983 | 974 | 9 | 779 | 979 |

The same three cycle conclusions hold on the exact configurations
of Conway–Kochen 31, Peres 33 and the moving 36 in 049c. These
require respectively two, three and four starts at an edge. All
four examples of [forced rays](../../experiments/forced-rays) of
orders 22, 25, 29 and 30 require two. These counts refer to the
graphs, including for the 36 rays whose coordinates can vary.

Run [local_angles.cpp](local_angles.cpp) on one graph6 stream
at a time, with assertions enabled. [known_angles.py](known_angles.py)
outputs the seven exact examples in the order just given, with the
four forced examples ordered 25,29,30,22.

    g++ -std=c++17 -O3 local_angles.cpp -o /tmp/local-angles
    gzip -cd ../../data/order28/candidates.g6.gz | /tmp/local-angles
    python3 -B known_angles.py | /tmp/local-angles

The first line reports total inputs, tested inputs, then counts by
least number of starts 2,3,4,≥5 (including failure). For each cycle
cutoff the three counts are single class, one class covering by
neighbourhoods and one class covering after closure. The checker
also independently compares generating pentagons and two starts.
The two eleven-base files overlap.

## 6. Many independent hidden signs on ray-critical sets

Take the forced-pole construction of 049c §2. There is a fixed
rational 25-ray anchor. Attach a binary tree with k leaves, each
a copy of that 25-ray piece. The k−1 internal nodes are bases
(p,v,w), with p the pole and v,w each perpendicular to a child
pole. The root pole is perpendicular to the anchor pole. Every
attachment is a single perpendicular pair between pieces. With
no other cross contacts this is ray-critical on 28k+22 rays, by
the deletion argument and finite checks in 049c. We give each
of its 2k−1 attachments two positive integer parameters t,s.

At an attachment let q be the previously placed ray that must
be perpendicular to the new pole p. Use an orthonormal frame
(q,b,c) in the parent. Initially this is the standard frame of the
anchor, with q its first axis. At the two children of an internal
node (p,v,w) use respectively (v,p,w) and (w,p,v). In the new
piece set

    D = 1+t²,      E = 1+s²,
    p = (b+t c)/√D,               r = (−t b+c)/√D,
    v = (q+s r)/√E,               w = (−s q+r)/√E.

An internal node uses exactly the base (p,v,w). A leaf uses
the integer 25-ray coordinates in that frame with p its pole.

Choose t and s successively, each a positive multiple of all
earlier D,E, including the current D when choosing s. For t only
finitely many choices create coincidence or an extra
perpendicularity of p with earlier rays, since p moves on the
circle perpendicular to q and no earlier ray other than q is its
normal. Once p is fixed, each other ray in the new piece has
nonzero component in its rotating plane p⊥. Its overlap with an
earlier ray varies as a nonconstant sinusoid plus a constant,
since no earlier ray is parallel to p. Thus finitely many s
are excluded as well. This gives exactly the desired graph.

All local squared cosines are rational. Within one piece this
follows from its integer coordinates in its own frame. For a
two-edge path crossing an attachment q,p, the neighbour of q
in the parent has rational homogeneous coordinates in the parent
frame. Its squared cosine with p is rational. Likewise the
neighbour of p in the new piece has representative Bv+Cw for
rational B,C and its squared cosine with q is rational. No
vertex belongs to two attachments. This exhausts the paths
of length two, giving L = ℚ.

Conversely, F recovers every √D and √E. Every ray projector Pₓ
has entries in F by the six reference rays in the anchor, as in
049c §1. Inductively take the parent frame (q,b,c) in F³. Then

    (1+s²) Pᵥ q = q+s r.

So r is known over F and r·c = 1/√D recovers √D, hence p. In a
leaf the ray p+v is present and 2 P_{p+v} p = p+v recovers v.
In an internal node the first child's pole p′ has direction
p+t′w with its chosen positive integer t′. Thus

    (1+t′²) P_{p′} p = p+t′w

recovers w. Now v·q = 1/√E in the leaf or w·q = −s/√E at the
internal node gives √E. This yields the whole new frame over F
and completes the induction.

All coordinates lie in the field of these radicals. The radicands
are pairwise coprime by construction and nonsquares since each
is one more than a positive square. Thus their square classes
are independent over ℚ. For completeness, on adjoining independent
square roots, products of subsets form a basis and each independent
sign change acts. Inductively an element of this field whose square
is nonzero rational must be an eigenvector of every sign change,
hence a rational multiple of one such product. The next independent
square root is outside the field and doubles its degree. Therefore

    F = ℚ(√D,√E over all attachments),       [F:L] = 2^(4k−2).

In particular a single contact joining two copies of the 25-ray
piece can already hide two independent signs. This construction
does not decide whether a KS set of minimum cardinality must have
F = L.
