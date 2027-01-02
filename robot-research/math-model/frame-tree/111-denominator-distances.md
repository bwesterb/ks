# At every valuation the denominator distances of frames form a tree

Take finitely many distinct real rays in dimension three. As in
[080](../turn-fields/080-integral-turns-in-every-ring.md), form a
frame for each geometric basis and each remaining perpendicular
pair, putting the missing third axis in that frame. Use a separate
index for each frame. Any additional orthonormal frames can be
included too. Use unit representatives and write

    g(x,y) = x·y,        c(x,y) = g(x,y)².

Take an additive valuation v on a field containing the coordinates
and i = √−1, with v(0) = ∞. One can extend a given valuation to
the larger field as in [069](../valuations/069-monsky-at-the-angles.md).
Everything below is expressed in valuations of real squared
cosines. Put ε = v(2) ≥ 0. Lengths can be taken in the divisible
hull of the ordered value group. For real-valued valuations this
is just an ordinary finite tree with lengths.

**Theorem, by hand.** In one tree each frame F is a point t(F)
and each ray x a closed subtree S(x), with

    dist(S(x), S(y)) = max(0, −v(c(x,y))/2),                    (1)
    dist(t(F), t(G)) = max  dist(S(x), S(y)).                  (2)
                       x∈F, y∈G

More specifically S(x) is the closed ε/2 neighbourhood of a
path. Perpendicular rays meet in **exactly one point**, the point
of their frame. At distinct frame points at least a two-by-two
block of slots attains the maximum in (2). All statements are
invariant under signs and reordering.

Consequently the distance in (2), calculated directly from the
nine squared cosines, has the **tree four-point property**. Among
the three ways to pair any four frames, the largest sum of the
two distances occurs at least twice. And the graph on rays
joining pairs with integral squared cosine is **chordal**.

The key extra restriction for KS sets is a separator condition.
An edge of length L > 0 in the minimal tree of frame points gives
an independent ray separator P. For distinct x,y in P,

    v(1 − c(x,y)) ≥ L + min(L, ε).                             (3)

For ray-critical systems through **30 rays** the separator has
at least three rays. If the two sides each use at most eighteen
rays including the common rays, it has at least five through
order 31. See §5 for the exact conventions and earlier finite
results used here.

## 1. Two points of a projective line for each ray

For a unit vector x use the traceless matrix

    X = (  x₃       x₁−i x₂ )
        ( x₁+i x₂     −x₃   ).

Direct multiplication gives X² = I and tr(XY) = 2g(x,y).
Take eigenvectors a,b for eigenvalues +1,−1. Negating x just
swaps their lines. Different real rays have no eigenline in
common. Indeed in a common triangular basis the diagonal of XY
would give g = ±1.

Write [a,b] for the two-by-two determinant. For y take eigenvectors
c,d in the same order, using c without arguments here for a
vector. The projection (I+X)/2 sends u to a[u,b]/[a,b].
Multiplying two projections and taking the trace gives

    (1+g)/2 = [c,b][a,d] / ([a,b][c,d]),
    (1−g)/2 = [d,b][a,c] / ([a,b][d,c]).                      (4)

Choose representatives of all the eigenlines with coordinates in
the valuation ring and at least one unit coordinate. For distinct
lines let h(a,b) = v([a,b]) ≥ 0. This satisfies

    h(a,c) ≥ min(h(a,b), h(b,c)),

by the three-vector determinant identity, using a unit coordinate
of b. Thus we can draw a rooted tree with these lines as tips.
Two root-to-tip paths coincide up to height h(a,b). Formally
at height t identify the tips whose pair heights are at least t
and use the nested partitions. It suffices to keep the finitely
many split heights, the root and a final height above all splits
by more than ε. Take the path L(x) between the two tips of x.

## 2. Exactly how two paths meet

Put

    r = h(a,b)+h(c,d),   s = h(a,c)+h(b,d),   t = h(a,d)+h(b,c).

The two least sums agree. To see the geometry, write each path
distance between tips as twice the final height minus twice the
common height. In the subtree on four tips, an edge separating
one tip from the other three contributes equally to all three
distance sums. The central segment, if positive, separates the
tips two against two. It contributes twice its length to the two
crossing pairings and zero to the third. Consequently

* if r is largest strictly, L(x) and L(y) are disjoint at
  distance D = r−s = r−t,
* otherwise the paths meet in a segment of length
  I = max(s,t)−r, possibly a point.

Formula (4) gives v(1+g) = ε+t−r and v(1−g) = ε+s−r.
Multiplying,

    v(1−c(x,y)) = 2ε−2D    for disjoint paths,
                 2ε+I     for intersecting paths.              (5)

Now let S(x) be the closed ε/2 neighbourhood of L(x). For
disjoint paths the distance between the subtrees is max(0,D−ε).
By (5) this is positive exactly when v(1−c) = v(c) < 0, proving
(1). For intersecting paths both sides of (1) are zero.

If x and y are perpendicular, (5) means a gap **exactly ε** for
positive ε and intersection at a single point for ε = 0. The
subtrees S(x),S(y) meet at a single point in either case.

For later use put V = v(1−c(x,y)). If V ≥ 0 then

    diam(S(x) ∩ S(y)) ≤ max(V/2, V−ε).                        (6)

Indeed for disjoint paths and any point z, the farther distance
to the two paths is
D/2 plus the distance from z to the midpoint of the gap.
The intersection therefore lies in the ball of radius
(ε−D)/2 there. For intersecting paths every such z in the two
neighbourhoods lies within ε/2 of the common segment, giving
diameter at most I+ε. These are exactly the asserted bounds.
In particular a common segment of positive length L requires
V ≥ L + min(L,ε).

## 3. Frames are points

Three pairwise intersecting subtrees of a tree have a common
point. For instance take the median of three pairwise witnesses.
Thus the three subtrees from an orthonormal frame meet at a
unique point t(F).

For two distinct frame points u,v, at most one slot at u can
follow the segment towards v for positive length, since two
slots have only u in common. Choose either of the other two,
and similarly at v. All four resulting pairs of subtrees have
distance dist(u,v). Every slot pair has distance at most this,
proving (2). The four-point property now follows by the same
central-segment calculation as in §2.

This also gives an intrinsic description of the classes in
080. Two frames are in the same integral class exactly when
their points coincide. On a turn of angle θ their distance is
max(0,−v(cos θ)). A walk through positive turns changing pivot
at each frame cannot turn back in the tree. The incoming and
outgoing segments are on different subtrees meeting in a single
point. Its total distance is the sum of the turn distances.

## 4. Integral pairs

By (1) the graph joining integral pairs is an intersection graph
of subtrees. Root the tree and take the subtree whose nearest
point to the root has greatest depth. All its neighbours contain
that point. Removing such subtrees successively proves chordality
directly. The same argument gives a common point for every clique.

For a concrete consequence, any four or more cyclically ordered
rays with integral consecutive squared cosines have an integral
diagonal. This holds for every valuation separately. Also any
pairwise integral set containing a frame has its common point at
that frame's centre.

## 5. Removing a tree edge

Now use just the frames from the given system, including the
completions of extra pairs. Assume every original ray occurs in
a frame, automatic for ray-critical KS sets. Take the minimal
tree spanning the frame points. Keep as vertices the distinct
frame points and any further branch points.

Removing the interior of a positive edge of length L leaves
two nonempty frame families. On either side take the **original**
rays used by those frames. Let P be the intersection of these
two sets. Every S(x) with x in P contains the whole edge, hence
(3) holds by (6). In particular P is independent.

There is at least one original ray exclusive to each side. Each
frame has at least two original rays and at most one can be in P.
No perpendicularity runs between the exclusive parts since that
pair has a frame. More precisely, every original perpendicularity
on a side has its frame there, since at least one endpoint is
exclusive. Thus we get two induced systems joined on P.

[108c §3](../basis-graph/108c-completing-the-pairs.md) collects
the earlier results giving |P| ≥ 3 through order 30 for a ray-critical
system. At 31 the only possible two-cut has one side an eight-ray
gadget and the other forcing both terminals to one. For sides of
size at most eighteen each, counting P on **both** sides,
[057zzbj](../small-cuts/057zzbj-five-shared-rays.md) gives
|P| ≥ 5 through order 31.

This gives a direct test on denominators. For example, a ray-critical
system through 30 with two frame points at positive distance
must contain a triple of pairwise nonperpendicular rays whose
squared cosines all reduce to one. For each positive edge one can
insist on the full valuation threshold (3) and on genuine separation.

## 6. Example at 2

Take the [31-ray control](../../experiments/local-minimality/ck31.txt)
and normalize v(2) = 1. The four classes form a star, all three
lengths 1/2. Here is the count, with an extra pair counted as a
single frame.

| class | frames | actual bases | original rays used | used also elsewhere |
|---|---:|---:|---:|---:|
| centre | 6 | 6 | 13 | 13 |
| first leaf | 13 | 5 | 15 | 9 |
| second leaf | 9 | 3 | 12 | 8 |
| third leaf | 9 | 3 | 12 | 8 |

To reproduce, find all perpendicular pairs by dot products and
group each triangle as one frame. Two frames are at distance
zero if all cross squared cosines are integral. For an extra
pair one may omit its dummy in this calculation by subtracting
the two original entries from one. The omitted entries cannot
increase the maximum in (2). For integer representatives compute
c directly as (x·y)² / ((x·x)(y·y)). The centre-to-leaf
maxima of −v(c) are one, the leaf-to-leaf maxima two.

The signs of the real dot products never enter the test. The
tree exists even if the intrinsic field has no small residue
field. Using a small residue field for *colouring* its individual
pieces requires a separate argument.
