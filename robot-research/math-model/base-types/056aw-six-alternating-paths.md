# Six alternating paths at four interior bases

Take distinct real rays in dimension three with all perpendicular
pairs imposed and a list of required orthogonal triples. Fix any
coordinate frame whose own triple is **not required**, for instance
because one axis is absent. Suppose exactly four required bases
consist entirely of interiors, rays with no zero coordinate.
Call these bases D₀,D₁,D₂,D₃, indexed as below.

**Theorem, hand proof.** If the family is uncolourable then
between the four bases there are six alternating paths, one per
pair. Their permitted vertices and endpoints depend only on
coordinate signs. Write Lᵢⱼ for the length of a shortest such path.
Then

* at least one Lᵢⱼ is **at least five**,
* the pairs with Lᵢⱼ = 1 form a forest,
* if only one Lᵢⱼ is at least five, some endpoint of that pair
  has no length-one path to any of the other three bases,
* **Σᵢ<ⱼ Lᵢⱼ ≥ 16**.

For example, the theorem applies to each extra pair xy with
k(x)+k(y) = T−4 in the full geometric setting of
[056ax §5](056ax-terminal-budgets-at-a-plane-cut.md).
Use x,y as the first two axes. The four exterior bases there
are exactly the four interior bases here.

The basic connectivity is a Kempe chain argument on partial
colourings. The lengths use geometry. In each path with at most
three edges, one coordinate product at the endpoints must be
small. Multiplying these requirements around the four bases
gives the obstruction.

## 1. Four partial colourings

Label the projective octants by 0,1,2,3. Octant zero has all
three signs equal and octant q has the sign at coordinate q
different from the other two. Thus octants i and j differ up
to common reversal by a sign change in coordinate

    q = i XOR j.

For each i select all interiors in octant i. Give the axes
zero. Select each non-axis ray in a coordinate plane exactly
when its two nonzero signs agree up to common reversal with
the corresponding signs of octant i. Equivalently select every
non-axis ray in the closed projective octant.

This is independent. Indeed the chosen rays have representatives
in a single closed ordinary octant, and every two supports meet.
It hits every required basis containing a zero coordinate.
A basis through an axis has two plane rays perpendicular in that
plane, exactly one selected. In a basis with a single plane ray,
both interiors project to the same line perpendicular to that
ray in its plane. If the plane ray is not selected the line
has the prescribed signs, and one of the interiors has the
correct third sign since the two are perpendicular.

Each interior basis misses a single octant. Thus uncolourability
requires the four missing octants to be different. Index Dᵢ by
its missing octant. The i-th partial colouring meets every
basis except Dᵢ.

## 2. Connectivity

Let Sᵢ be the selected set for column i. For i ≠ j, take the
induced perpendicular graph on the symmetric difference

    (Sᵢ ∖ Sⱼ) ∪ (Sⱼ ∖ Sᵢ).

It is bipartite with these two parts. It contains the member
of Dᵢ in octant j and the member of Dⱼ in octant i. These
are the endpoints for the path in the theorem.

**They lie in the same component.** If not, exchange bits in
columns i and j throughout the component of the first endpoint.
The columns stay independent. A common selection has no
selected neighbour in either column. Every basis hit by both
columns stays hit by both, since if it uses different selections
they are adjacent and exchanged together or left alone.
Now column i meets every basis. This contradiction proves the
claim. Take Lᵢⱼ as graph distance in this induced graph. It
is odd, and a shortest path has no chord.

The same connectivity argument works with any two independent
sets each missing just one requirement, with different omissions.
For example if some ray belongs to column i alone and is forced
one whenever only Dᵢ is omitted, it must belong to the same
component as both endpoints. Otherwise exchange just its own
component. This also applies to the assignments of 056ax §4.

## 3. Short paths

Fix i,j and q as above. Write s,t for the other two coordinate
indices. Every vertex of the path has nonzero q coordinate,
since a ray supported on s,t has the same selection in both
columns. Set its q coordinate to one by rescaling. After fixed
changes of signs in coordinates s,t the two parts take the form

    (1,P₁,P₂)     and     (1,−Q₁,−Q₂),          P,Q ≥ 0,

in coordinate order q,s,t. An edge means P·Q = 1 for the
ordinary dot product of the two nonnegative pairs.

Apply this notation with P,Q the two endpoints, both strictly
positive in both entries. We have

    Lᵢⱼ ≤ 3    implies    min(P₁ Q₁, P₂ Q₂) ≤ 1.                 (1)

At length one **both** products are below one. At length three,
the successive pairs along the path are P,A,B,Q with

    P·A = A·B = B·Q = 1,           A,B ≥ 0.

Then

    1 = A·B ≤ maxₖ 1/(Pₖ Qₖ) · Σₖ (Pₖ Aₖ)(Qₖ Bₖ)
            ≤ maxₖ 1/(Pₖ Qₖ),

proving (1).

For each Dᵢ use its orthogonal matrix of unit columns. Column q
is the member in octant i XOR q. Change row signs for the
octant i and orient each column so **only the diagonal entry
is negative**. Write d_q for the positive magnitude on the
diagonal, u_rq for the positive off-diagonal entries and

    Rᵢ(r,q) = u_rq / d_q,        r ≠ q.

The components of P in (1) are exactly these ratios at one
end, the components of Q the corresponding ratios at the
other. A short pair ij therefore has a choice of r ≠ q with

    Rᵢ(r,q) Rⱼ(r,q) ≤ 1.                                      (2)

At length one either r works. Crucially the same r occurs at
both ends.

## 4. Products within one basis

Suppress the basis index. For distinct q,s,t we have

    R(s,q) R(q,s) > 1,              R(t,q) R(t,s) > 2.           (3)

Indeed the determinant of the signed orthogonal matrix is +1,
since an off-diagonal cofactor is positive and is the determinant
times the corresponding positive entry. The diagonal cofactor
at t gives

    u_sq u_qs = d_q d_s + d_t.

Orthogonality of columns q,s now gives

    u_tq u_ts = d_q u_qs + d_s u_sq > 2 d_q d_s

by the arithmetic and geometric mean inequality.

Also **any one ratio from each column has product above one**.
If a row q is chosen twice the numerator is, after naming the
other rows,

    u_qs u_qt u_sq > d_s u_st u_sq > 2 d_s d_t d_q,

by column orthogonality and (3). Otherwise the three choices
form a cyclic permutation. To bound u_qt u_sq u_ts use

    u_qs u_qt > d_s u_st,
    u_st u_sq > d_t u_tq,
    u_tq u_ts > d_q u_qs.

Multiplication and cancellation give the claim. Reversing the
cycle just renames the indices.

## 5. Multiplying the six tests

Call a pair direct at distance one, short at distance one or
three, and long otherwise.

If all pairs were short, choose (2) for each pair and multiply.
At each Dᵢ the three incident edges use three different columns.
By §4 the product at that vertex exceeds one, impossible.

If the direct pairs formed a cycle, multiply **both** inequalities
(2) on every edge of the cycle. At each vertex the two incident
edges give the four ratios from two columns. Their product
exceeds two by (3), again impossible. Thus the direct graph is
a forest.

Suppose just one pair is long. The endpoints of that pair have
degree two in the short graph. At each such vertex, if at least
one incident short edge is direct, we can make the product at
that vertex exceed one. Indeed choose a witness r on the other
edge first. Use the direct edge to match that row if it is the
third row, or to make the two choices opposite entries when
the witness is the column of the direct edge. These are precisely
the two cases of (3).

If this were possible at both endpoints we could make the
choices simultaneously, since the two degree-two vertices are
nonadjacent in the short graph. Make arbitrary valid choices
on the remaining edge. Multiplying (2) on these five edges now
fails at both degree-two vertices by construction and at the
other two by the three-column bound. Thus one endpoint of the
long edge has no direct edge. In this case the direct forest
has at most two edges.

Finally with at least two long pairs the sum of distances is
at least 3·1+3+2·5 = 16. With only one long pair it is at least
2·1+3·3+5 = 16.

## 6. A test before all perpendicularities are fixed

For forms recording the frame, the octants and the signs of
plane normals, keep a graph containing **all still possible**
perpendicular pairs as well as those already present. The six
shortest distances on the respective symmetric differences
can only increase later. A disconnected pair already rejects
the form. The other conclusions give necessary lower bounds
on paths that must be realised. Apply them to the forced graph
to constrain where additional edges may be inserted. For example
an existing cycle of direct pairs or six paths of length at most
three already rejects the form, regardless of optional edges.

## 7. A 31-ray example

Use the [Conway–Kochen list](../../experiments/local-minimality/ck31.txt)
indexed from zero after the first line. Take rays 2 and 9 as the
first two axes and their cross product in that order as the third
axis. The four partial colourings give

| i | Dᵢ | Sᵢ |
|---:|:---|:---|
| 0 | 11,14,25 | 0,1,4,5,8,12,13,16,17,21,22 |
| 1 | 10,19,22 | 3,4,6,7,20,21,23,24,25 |
| 2 | 3,17,29 | 10,11,12,15,16,26,27,28,30 |
| 3 | 0,24,27 | 13,14,15,18,19,20,23,26,29 |

The distances on 01,02,03,12,13,23 are 7,7,5,5,7,7.
To check, use entries one, three and five of each line as
the integer vector. In each symmetric difference join pairs
with dot product zero and take breadth-first distance between
the unique elements of Dᵢ ∩ Sⱼ and Dⱼ ∩ Sᵢ.
