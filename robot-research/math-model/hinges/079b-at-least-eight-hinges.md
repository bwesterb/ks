# At least eight rays with a changing angle in their neighbourhood

Take a ray-critical uncolourable family X of at most 31 real rays.
Use the full graph. Fix a subfield k of ℝ. Suppose even one
squared cosine of X is transcendental over k.

**Theorem, using computer-assisted cut bounds.** There are at least
**eight** different rays x such that the pencil through x contains a
transcendental squared cosine. That is, for each such x there are
y,z perpendicular to x with (y·z)² transcendental over k, using
unit representatives. The eight is a lower bound. No example of a
transcendental placement at these orders is known to us.

Use [079](079-the-rays-with-changing-angles.md), with H the set of
such rays and h = |H|. All the arguments also apply to any one
derivation changing the Gram matrix, with hinges as in 079 §6.
Write K for the constant field. Call d(A) = |A ∩ H| the size of
a block **on the hinges**.

## 1. Two hinges in a block

Suppose d(A) = 2, with hinges p,q. If there are no other rays in A
then A consists of the edge pq. Otherwise removing p,q disconnects
X. Indeed the remaining rays of A occur only in this block and have
no neighbours outside A, whereas at least two other hinges exist.

By [057zzg §6](../large-stars/057zzg-always-assign-zero-on-23.md)
and [054b](../small-cuts/054b-two-vertex-cuts.md), there are exactly
two components. With p,q restored, one side is the eight-ray
Clifton gadget, the other has at least 24 rays and forces p,q to
one. The small side contains neither p nor q in a basis. A is one
of the two restored sides. In particular there are no such cuts
at orders below 30.

**If A is the large side then h = 8.** Here is the calculation.
Use a basis in A as coordinates, so all of A is constant. Changing
frame just subtracts the same angular velocity from every block
and rotates the differences. Write the two bases in the small
side as

    (x,u,v), (y,w,z),      x ⊥ y,   p ⊥ u,w,   q ⊥ v,z.

Both bases have nonzero angular velocity, since otherwise their
edges belong to A.

If u is not a hinge, the first velocity is also the velocity of
the edge pu, hence parallel to p. Differentiating q·v = 0 now
gives p ∈ span(q,v). This forces u ⊥ q, hence q = x as rays, a
contradiction. The same proof works at v,w,z.

If x is not a hinge, y has the velocity of the first frame acting
on it. In particular (y·u)² and (y·v)² belong to K. Put

    P = (p·x)²,      Q = (q·x)².

Expansion in the two bases, then expansion of y in u,v, give

    0 < (p·q)² = PQ = (p·y)²(q·y)²
                    = (1−P)(1−Q)(y·v)²(y·u)².

Thus PQ and P+Q are constant, so P and Q are constant. The dot
products of x with p,q are constant. These two equations and unit
length determine x up to at most two choices, hence x is constant
by algebraicity. Then u and v are constant by their perpendicular
pairs, a contradiction. This works also at y. All six interior
rays are therefore hinges, proving the assertion.

## 2. A small incidence count

Exclude the large-side case of §1. Every hinge belongs to a basis
by criticality. Thus every hinge occurs in a block of size at least
three on H, since the other possibilities of size two in §1 have
no basis containing the hinge.

For each block A, the girth bound in 079 gives

    h ≥ d(A) + Σ_{x ∈ A ∩ H} Σ_{B ≠ A, x ∈ B} (d(B)−1).            (1)

All hinges counted outside A are distinct. A repetition at one
hinge of A gives two blocks sharing two rays. A repetition at
different hinges gives a triangle of blocks.

Suppose h ≤ 7. Then d ≤ 3, since (1) gives h ≥ 2d. There must be a
triple block on H, so h ≥ 6. Each triple meets at most h−6 other
triples, again by (1). Thus the components of the family of
triples are single triples covering three hinges, or two triples
meeting at a point covering five hinges. They cover H, so the only
possibility is h = 6 with two disjoint triples. Equality in (1)
now gives exactly three blocks of size two on H forming a matching
between the triples.

## 3. Joining the two triples

If all three links are edges, [072](../rigid-pieces/072-three-contacts.md)
applies to the two blocks. Their internal dot products belong to K,
and the three contacts use distinct endpoints on each side. Their
relative position is algebraic over K. Thus all Gram entries are
constant, impossible.

At most one link can be a Clifton gadget. If two are, remove their
twelve interiors, leaving at most 19 rays. Give one terminal of each
zero by [051c](../connectivity/051c-sharp-two-zeros.md), and extend
on the gadgets, which each allow all patterns except 11.

With exactly one such link, the two triple blocks have at most 25
rays together. The smaller has at most 12 and the larger at most
22, since each has at least three. On the smaller prescribe zero
on two of the three terminals by 051c. On the larger prescribe
zero on the third link by 057zzg. These colourings combine and
extend, since each link has at least one zero. This last
contradiction proves the theorem.
