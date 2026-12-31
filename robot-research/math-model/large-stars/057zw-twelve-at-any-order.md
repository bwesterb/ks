# Twelve common nonorthogonal rays at arbitrary order

**Theorem, computer-assisted.** For any finite uncolourable
family of distinct real rays in dimension three, take distinct
directions X,Y. At least **twelve other rays** are nonorthogonal
to both. Neither direction needs to be present in the family.

For nonorthogonal members X,Y this means

    d(X)+d(Y) ≤ N−14+H,

where N is the number of rays, d counts perpendicular neighbours
and H indicates presence of the common perpendicular of X and Y.
Thus on **at most thirty rays at most one degree can reach nine**.
A degree of ten would leave every other degree at most seven.
For perpendicular pairs at these orders use the stronger
[047f](../interior/047f-fourteen-interiors.md), giving degree
sum at most N−14 in a basis and N−15 outside one.

Another consequence concerns the graph on the rays other than
X nonorthogonal to X. If there are m such rays, their induced
perpendicularity graph has **maximum degree at most m−13**.
At m = 18 this is five. Indeed apart from any vertex Y and
its neighbours in this graph, all remaining vertices are
nonorthogonal to both X and Y.

The bound of twelve also holds for perpendicular directions
at every order by 047f. When either direction is absent, apply
[057zp](057zp-one-absent-normal.md). It therefore remains by
[057zs](057zs-eleven-at-any-order.md) to exclude eleven common
rays at nonorthogonal members. We impose every perpendicularity
and geometric basis.

## 1. Choosing the orientation

Use the notation and enlargement of
[057zu](057zu-removing-the-other-centre.md). Thus F is the
set of eleven common rays, h the common perpendicular, A,B
the third members of (X,h,A) and (Y,h,B). Rays in X⊥ except
h are X-leaves and likewise for Y. Among the bases avoiding
both centres, count

* t triples entirely in F,
* a,b pairs in F completed by X-leaves and Y-leaves respectively,
* e pairs in F completed by h,
* s singletons in F completed by one leaf from each plane.

Use the freedom to exchange X and Y to take a ≤ b. From
057zu (1) and [057zn (2)](057zn-outside-two-planes.md),

    s+e+b ≤ 8,     t+a ≥ 3,     t+b ≥ 3.                       (1)

At X selected, take a smallest contradiction among the active
rays, those distinct from X and nonorthogonal to X. Require
all active triples and all active pairs spanning X as contexts,
with every active perpendicularity an exclusion. By 057zu,
[057zv](057zv-all-eleven-in-the-active-obstruction.md)
and [057zt](057zt-active-restrictions-at-eleven.md), this
contradiction needs Y, **all eleven members of F**, and
at least six Y-leaves. Call these vertices old. As in 057zv,
retain every context, every edge at Y and a minimal set of
remaining edges still giving a contradiction.

## 2. Missing pairs use unattached vertices

Apply the marking and leaf method of 057zv on n = 11 old
members of F. Use the same labels, required units and
deletion tests. The x marks are all pairs in F spanning X.
The y marks are pairs in F completing triples with old Y-leaves.
Let p,q be their counts. Thus

    p = a+e ≤ b+e,      q ≤ b.

Every member of F is perpendicular to at most one ray of
Y⊥. Call it attached if an edge to an old Y-leaf is retained.
All b−q pairs completed by a new Y-leaf and all e pairs
completed by h have two unattached ends. They are disjoint.
Consequently

    number of unattached vertices ≥ 2 max(0,p−q).              (2)

The attached vertices number at least L+q, with L ≥ 6
the number of old leaves. Thus **2p−q ≤ 5**. Also t+p ≥ 3
and the marked singleton set plus max(p,q) has size at
most eight by (1).

Enforce (2) as soon as the mandatory attachments would
violate it. These include the y pairs, the singletons,
vertices of degree one in the F graph and vertices of
degree two in an F triangle. Each positive equality or
opposition statement of 057zv forces attachments at its units.

Once all selection lists are blocked, require that the
unattached vertices allow a matching of size max(0,p−q).
A proposed pair cannot have a common F neighbour or close
a square. It can already be an edge of the F graph.

## 3. Equality at the other centre

When t+p = 3, (1) gives e = 0 and t+a = 3. At Y the
number of untouched bases is r(X)−1+t+a. Thus this is
equality in
[056y](../base-types/056y-the-cost-of-a-common-mate.md)
at Y with second ray X.

In particular at B there must be exactly two further
contributions outside (Y,h,B) on distinct rays. Every
neighbour of B other than Y,h is in F. Each such v
belongs to the span of Y,h and has weight

    w(v) = (X·v)(Y·v)/(X·Y) = |Y·v|² ∈ (0,1).

Its contribution counts exactly its occurrences in the
t triples and the a pairs. Indeed it cannot be a singleton.
Any further basis through v would be completed by B, and
its own occurrence there does not count towards this
contribution.

Thus a vertex already assigned an integral weight, or in
more than one of those t+a bases, cannot be perpendicular
to B. Require two vertices, each in exactly one of them
with weight still unknown, that can both be perpendicular
to B. They have no common F neighbour. If attached, their
labels must allow B, without forcing a forbidden neighbour.
When both are attached their equality cannot have been
excluded. These checks do not require any extra edge to
B to have been retained.

## 4. Ordering the neighbours

Apply the acyclic comparisons and linear sign equations
of 057zv §4. Keep its convention of omitting comparisons
between possibly coincident leaf labels. For active unit
vectors oriented by X·u > 0 write

    D(u,v) = sign det(X,u,v).

There are three more necessary conditions.

* The neighbours of any active i project into the open
  semicircle opposite to i in X⊥. Indeed for any neighbour
  j the dot product of their projections equals
  −(X·i)(X·j). Within this semicircle the directions have
  a linear order. For three distinct neighbours j,k,l the
  signs D(j,k), D(k,l), D(l,j) cannot all agree.
* For two distinct neighbours j,k of i neither recorded
  as its pair mate, D(i,j), D(k,i), D(k,j) cannot all
  agree. Indeed put i at angle zero. If D(i,j) = D(k,i)
  is positive, j has angle between 90° and 180° and k
  between 180° and 270°. Hence D(j,k) is positive. Reverse
  signs for the opposite case. Moreover if j·k < 0, the
  projections of j and k differ by more than 90°, so they
  must be on opposite sides of the antipode of i. Then

      D(i,j) = D(k,i) = D(j,k).

  For an unrecorded antipodal pair i,j the other two signs
  D(k,i), D(k,j) are opposite, and j·k is positive since
  X belongs to the span of i,j. Thus the first test permits
  an arbitrary sign in a zero determinant slot and the second
  has false premise. No such slot occurs for a pair of distinct
  neighbours of an active ray.
* If i,j form a recorded pair spanning X, for any active
  vertex u the signs of u·i and u·j cannot both be negative,
  by expanding X in this pair.

Use dot product signs only when supplied by the three-edge
paths of 057zv §4. Encode a negative sign by one. Each of the
new conditions is a disjunction of two affine binary expressions
having value one. For example, the first is the disjunction
of the differences of the first and second signs and of
the first and third signs. Reduce both expressions with the
current linear equations. A constant zero forces the other
expression to one. Equal expressions force their common
value to one. Repeat for up to six passes. Stopping early
only weakens the test.

## 5. The remaining contexts

Use the squared-cosine test at depths one and eight, with
formal horizontal normals for the imposed pair contexts.
For the remaining graphs seek a colouring with X zero and
Y one. Thus all Y-leaves are zero. The active ones comprise
Y and an independent subset of F meeting every active triple.
Try every such subset of F, allowing redundant choices.
Use the four checks of
[057zr §3](057zr-active-restrictions-at-ten.md) for missing
perpendicularities within the choice and conflicts among
horizontal requirements.

All active triples and pairs avoiding Y on the old vertices
are represented, since these contexts were retained in §1.
For the pairs it therefore suffices to use the known list.
Possible coincidences among leaf labels are harmless since
all are zero. Any pair involving Y already contains a selected
ray.

A further active context avoiding Y must use one new Y-leaf
and one or two unattached members of F. Test each such event
as in 057zt §2. First seek a single choice also hitting the
F part of every surviving event. Otherwise enumerate subsets
of the events, together with all choices of x marks on
unattached ends to be completed by h. These choices must
use disjoint members of F. With b equal to q plus the number
of new two-member events, e the number of chosen h completions
and s the old singleton count plus the number of new
one-member events, require

    p ≤ b+e,    t+b ≥ 3,    t+p−e ≥ 3,    s+e+b ≤ 8.

Add formal Y-leaves for the new events, with the specified
contexts. For a chosen h completion add the edge between
its formal normal and Y. These labels too may coincide.
Test the placement by the squared-cosine test, then seek
the colouring with all its active contexts represented.
The extension checks use depth one.

## 6. Reproduction

Run in this directory with assertions and a C++20 compiler
supporting unsigned 128-bit masks.

```sh
python3 -B eleven_relation.py 11 >/tmp/ks-eleven
python3 -B full_close.py /tmp/ks-eleven
```

The [driver](eleven_relation.py) uses the graph generation
from [two_planes.py](two_planes.py), then
[eleven_relation.cpp](eleven_relation.cpp) with the shared
[marking tests](active_markings.hpp) and
[sign tests](active_signs.hpp). The [final test](full_close.py)
uses [eleven_active.py](eleven_active.py) for the possible
additional contexts and the checks on horizontal rays.

| Stage | Count |
|:---|---:|
| Graphs on eleven vertices | 20112 |
| Markings before symmetry | 78422602 |
| Markings after symmetry | 63277465 |
| Entering the search | 46309411 |
| Search nodes | 3507858843 |
| Reaching comparison and sign tests | 64387877 |
| First interval tests | 1817362 |
| Surviving depth one | 1913 |
| Surviving depth eight | 235 |
| One uniform choice | 216 |
| Requiring the count tests on events | 19 |
| Event subsets passing the counts in these 19 | 0 |

At depth eight the graphs have 18, 19, 20 and 21 represented
active vertices in 133, 37, 61 and 4 cases respectively. The
nineteen graphs without a uniform choice cannot have the required
numbers of events. No further split on the geometry is needed.
This excludes eleven counted rays and proves the theorem.
