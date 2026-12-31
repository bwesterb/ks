# When only extra perpendicularities have unequal products

Fix an actual orthogonal basis B in a ray-critical real KS set X.
Use B as coordinates. Suppose the equal-product condition of
[050](050-powers-of-two.md) holds for each pair of perpendicular
interiors **in a geometric basis**. Count every geometric triple.
We allow failures on the remaining perpendicular pairs.

The following restrictions apply to a hypothetical such system
on at most 30 rays.

1. There must be **at least two** exceptional extra edges.
   More strongly, the exceptions must satisfy the incidence
   inequalities of §2 on every subcollection of the components
   defined there.
2. If the set is of **minimum cardinality**, either all its
   projective coordinates are rational, or they all lie in
   **one real quadratic field**. In the latter case the irrational
   rays induce a single connected graph on at least fourteen
   vertices, partitioned into pairs with rational normals.
   This graph has no triangles. In particular with fewer than
   seven bases having two private rays, only rational coordinates
   are possible.

The first assertion uses 050 and an extension argument. The second
uses [049h](../fields/049h-linear-relations.md). We do not exclude
all systems under the weaker hypothesis of this note.

## 1. The available shapes

A non-axis plane ray has two nonzero coordinates. A diagonal has
the same absolute value at both. As in 050 §1 every interior is
of the form

    Xᵢ(u)     with absolute coordinates u at i and 1 elsewhere,

where u > 0 and signs are suppressed. Indeed a side basis consists
of two interiors and a plane normal. Equal products force the
normal to be a diagonal. A basis of three interiors consists
of X₁(1/2), X₂(1/2), X₃(1/2) up to signs. These alternatives
exhaust the bases through interiors.

On an interior edge with a common distinguished index i the two
parameters multiply to two. The products are equal at the other
two positions. The case u = 1 can always use the index of the
other endpoint, and two unit-parameter interiors are never
perpendicular. With distinct indices and u,v different from one,
the three magnitudes are u, v, 1. Thus an exceptional edge has

    u+v = 1       or       |u−v| = 1,                              (1)

with all three magnitudes distinct. Every such edge is an extra
edge under the hypothesis. In particular the changes of parameter
across these edges are affine with slopes ±1.

## 2. A restriction on the incidence of exceptions

Put D = {2^(k/2) for integers k}. Call a ray standard here if
all its nonzero absolute coordinate ratios are in D. Include in Y
all such rays of X. By 050, Y alone is colourable, so X outside Y
is nonempty. Every exceptional edge touches the outside, since
there are no exceptional edges among rays in Y.

On the outside vertices remove every exceptional edge and form
connected components with the remaining perpendicularities.
For every **nonempty collection W** of these components,

    number of exceptional edges incident with W  ≥  |W| + 1.        (2)

Count an edge once even if both endpoints belong to W. In
particular each component requires two different exceptions and
the total number of components is less than the number of exceptions.

Here is the freedom on one component. The only possible standard
neighbours across a nonexceptional edge are axes and diagonals.
Indeed outside plane rays belong to paired bases with the omitted
axis, since no side basis uses a nondiagonal plane normal.
An outside interior of parameter u has a diagonal contact in
plane i and two possible plane contacts of absolute ratios u
or 1/u in the other planes. Its only possible interior neighbour
on a nonexceptional edge is its partner with parameter 2/u and
the same index. Its only basis is the side basis using these
two interiors and the diagonal.

Write t = log_{√2} u. For a plane ray use its log ratio of
nonzero absolute coordinates in either order. These t are
nonintegers. On every component all t lie in a single class

    {t+2k, −t+2k for integers k}.

This follows from the contacts above. Split this class in two
by assigning opposite bits f(t), f(−t), with f(t+2k) = f(t).
Nonintegrality ensures these choices are consistent.

Fix a colouring outside W. The basis B is present and selects
one axis A. For each component in W choose its own bit convention
and apply the rule of 050 §2.

* In the plane perpendicular to A take no new ray. In each other
  plane use the bit of the log ratio of the absolute A-coordinate
  to the other nonzero coordinate.
* For Xᵢ(u) use f(t) if i = A and f(−t) otherwise, replacing
  this by zero if its diagonal neighbour in plane i is selected.

Each plane pair is met when its axis is unselected, since the
mate negates the log ratio. Each interior pair is met when its
diagonal is unselected since its two parameters have logs t, 2−t.
For a selected interior with i = A the other plane contacts use
the bit f(−t), so are unselected. With i different from A,
one other contact is in the plane perpendicular to A and the
last uses f(t). Thus every nonexceptional requirement is respected.
In particular **any one designated vertex of each component can
be made zero** by its own choice of convention.

Suppose (2) fails and choose a smallest nonempty counterexample W.
Assign each incident exceptional edge to a different component
of W at which it has an endpoint. This is possible by Hall's
condition. Indeed for nonempty U properly contained in W, the
edges whose incident components in W are all in U and which touch
W are those counted at W but not at W minus U. There are fewer
than |U| by minimality. At U = W there are at most |W| by choice.

Delete W and colour the remainder by criticality. In each component
with an assigned edge make its endpoint zero, choosing either
endpoint for an internal edge. The preceding extension works
simultaneously and now respects all exceptions as well. This
contradiction proves (2).

## 3. One real quadratic field suffices at minimum order

Every basis in X meets the rational rays. This is immediate for
a basis with an axis, and §1 gives a rational diagonal on each
side basis and three rational rays in each interior basis.
Now [049h §3](../fields/049h-linear-relations.md) over K = ℚ
applies. Each nonrational ray has exactly one rational neighbour,
its normal, and exactly one basis. The rays with irrational
coordinate ratios therefore form the asserted single component,
if any, of at least seven pairs. They all generate the same
quadratic extension. The nonrational plane rays have axes as
normals and the nonrational interiors have diagonals as normals.

In fact the field of squared cosines F is **exactly** the coordinate
field in this frame. For the only point requiring proof, suppose
there is an irrational component. Each of its plane rays has
an interior neighbour by degree, and this neighbour must belong
to the component since the plane ray already has its axis as
a rational neighbour. If its interiors all have the same index
i, the component contains no plane rays in plane i. Such a plane
contact with Xᵢ(u) would be a rational diagonal. Hence all the
normals of the component lie in plane i, namely its diagonals
and the other two coordinate axes. This contradicts the spanning
property of 049h.

There must therefore be Xᵢ(u) and Xⱼ(v) in the component with
i ≠ j, giving actual rational diagonals in planes i and j.
From squared cosines with the axes we know u². From the squared
cosine of Xᵢ(u) with the diagonal in plane j we obtain

    (u ± 1)² / (2(u²+2)).

This recovers u over F and proves the assertion. Thus in this
case the squared-cosine field is either ℚ or a real quadratic
field. In particular a graph with a unique labelled placement
can have only rational coordinates in such a frame by
[049d](../fields/049d-real-embeddings-and-one-generator.md).
