# All eleven common rays are needed at either centre

**Theorem, computer-assisted.** Suppose a finite uncolourable
family of distinct real rays in dimension three has exactly
eleven other rays nonorthogonal to X and Y. Consider the active
rays at X, those other than X nonorthogonal to X. Include every
perpendicular pair as an exclusion. Require an independent
selection meeting every orthogonal triple of active rays and
every orthogonal pair spanning X.

**Dropping any of the eleven and its contexts restores a
selection.** Dropping Y does likewise by
[057zu](057zu-removing-the-other-centre.md). Both conclusions
hold with X and Y exchanged. They concern arbitrary orders.

This gives a second proof of the eleven-ray lower bound
in [057zs](057zs-eleven-at-any-order.md). Indeed if there were
fewer than eleven such rays, adjoin both centres if absent,
then enough other rays nonorthogonal to both to reach eleven.
A contradiction at X on the previous active vertices would
survive and omit at least one of the new rays. The argument
below uses the setup of 057zs and does not use its search
result.

## 1. A smaller contradiction

Both centres are present and nonorthogonal by
[057zp](057zp-one-absent-normal.md) and
[047f](../interior/047f-fourteen-interiors.md).
Write F for the eleven common rays. As in 057zu §1 adjoin
the common perpendicular h of X,Y, their mates A,B in the
bases with h, and the common perpendicular of each member
of F with each centre. This leaves F unchanged. The Y-leaves
are the rays in Y⊥ other than h.

Suppose there is a contradiction omitting a member of F.
Choose one with as few active vertices as possible subject
to the omission, and call its vertices old. Every old vertex
is essential, since deleting one preserves the omission.
By 057zu, Y is old. As in
[057zs §§2–3](057zs-eleven-at-any-order.md), retain all contexts
on the old vertices, all edges at Y and a minimal set of
remaining edges still giving a contradiction. Call the latter
extra edges.

Write n for the number of old members of F and L for the
number of old Y-leaves. By
[057zt](057zt-active-restrictions-at-eleven.md) and the need
for a contact with F at every old leaf,

    18 ≤ 1+n+L,    17−n ≤ L ≤ n,    n ∈ {9,10}.

Use the graphs and markings of 057zs §3 on the n old members
of F. Write x for the marked pairs spanning X, y for the
marked pairs completing triples with an old leaf, and S
for singleton vertices in pairs spanning X with an old leaf.
Take p = |x|, q = |y|. Use

    q ≤ n−L,    |S|+max(p,q) ≤ 8

by the shared contacts and 057zu (1). We have no additional
lower bound on the number of triples plus p here because
some members of F are missing. Every endpoint in y has
degree at least two within the n vertices, since it is in
a triangle. Use the acyclicity, weight, cone and automorphism
checks of 057zs §3.

## 2. Conflict conditions on the leaf labels

Form units consisting of the y pairs and the remaining
individual vertices among the n. A y pair or a member
of S is called a required unit. Each required unit has
an old leaf label, namely its neighbour among the Y-leaves.
The other units can have a label if their extra edge
to an old leaf was retained. Each leaf in the old graph
has a label on at least one unit. Include the special
label B, which may coincide with one of these labels.

Use two kinds of positive statements on the labels.

* An equality states that two units have the same leaf,
  or one unit has leaf B.
* An opposition states that two units have perpendicular
  leaves.

Either statement requires all its units to have labels.
Distinct units cannot have equal leaves if they contain
vertices joined by an edge or having a common neighbour.
The first would require a y mark, the second a square.
Two members of S cannot have equal leaves and none may
use B. Units with an edge between them cannot use opposite
leaves by the square test. B cannot have an opposite
among the leaves since its perpendicular in Y⊥ is h.

Imposing one of the statements joins two components,
each having at most two classes of equal labels, opposite
each other. Use all equalities and oppositions this implies.
Reject inconsistency and reject if at most 16−n distinct
labels other than an unused B remain possible.

Fix an independent choice U on the n vertices meeting
every triple there and every x pair. Let Z be the units
meeting U, and O the required units outside Z. Units in Z
force their leaves, if present, to zero. Units in O force
their leaves to one.

* With Y chosen, U works if O is empty.
* With Y zero, B if present must be one and opposite leaves
  must take opposite values. Hence U fails exactly when at
  least one of the following statements holds.
  1. A unit in Z has leaf B or the same leaf as a unit in O.
  2. Two units in Z have opposite leaves.
  3. Two units in O have opposite leaves.

This is sufficient because perpendicular pairs among leaves
form a matching with B isolated. All remaining leaves admit
a consistent choice.

For each U, require O nonempty and a true statement from
its list at Y zero. Branch on the first true statement
from a shortest unsatisfied list, excluding earlier statements
on the later branches. Continue until every list is satisfied.

## 3. Essential vertices and edges

Vertex deletion and extra edge deletion must restore selections.
Test possible witnesses against the statements already imposed.
These checks use only necessary conditions.

* Dropping Y leaves the tests of equality between Z and O
  and opposition within O. A pair of opposite leaves now
  excludes two ones but permits two zeros.
* Dropping one of the n deletes each of its contexts.
  Recompute independent choices with this vertex absent.
  Its required unit, if any, ceases to be required. The
  remaining member of a y pair still forbids its leaf if
  selected.
* Dropping an extra edge within the n requires selecting
  both ends. Try every such choice with no other selected edge.
* Dropping an extra edge to a leaf requires selecting its
  endpoint in F. Omit that unit from Z when testing the
  remaining statements and take Y zero. This condition
  applies once the unit is involved in an imposed statement.

The last test has an important converse. At a terminal list
of statements an optional unit uninvolved in them cannot
have a retained extra edge to a leaf. Otherwise dropping
that edge would leave every conflict intact. It follows
that all the old leaf contacts are now known, though some
labels may still coincide. Require contacts as needed by
the degree bounds in 057zs, and at least 17−n distinct
classes of occupied labels.

For each such class, test deleting it by omitting the
statements that use its units and removing those units
from O. If no selection can result, this class must in fact
coincide with another one. Branch over these equalities
and repeat. If it were distinct from all other occupied
classes, the remaining statements would still hold after
deleting its actual leaf, contrary to minimality.

## 4. Linear sign equations for active vertices

Build the graph with one vertex per occupied class. Use all
known contacts, oppositions, pair contexts and triples.
Some classes may represent the same actual leaf. Exempt
such possible ties from strict comparisons and the following
nonzero determinant tests. Two different classes cannot
coincide if their equality was excluded or if only 17−n
classes remain.

For a pair u,v spanning X and a different neighbour r of u,

    |X·r| = |X·v| |v·r| < |X·v|.

Require these strict comparisons to be acyclic.

Orient all active unit vectors z by X·z > 0. Put

    D(u,v) = sign det(X,u,v)

for nonzero determinants. If u,v form a pair spanning X,
their projections on X⊥ are opposite up to scale, so one
representative and a sign reversal suffice for each such
pair. Use one sign variable per unordered pair of representatives.
Reverse the sign when their order is reversed.

* For a triangle i,j,k, expansion of X gives

      D(i,j) = D(j,k) = D(k,i).

* For a three-edge path a,i,j,b with a distinct from j and
  b distinct from i,

      sign(a·b) = D(a,j) D(i,b).

  Indeed set k = i × j. Only the k components contribute to
  the dot product. The two determinants equal
  −(a·k)(X·i) and −(b·k)(X·j), with both components
  nonzero by distinctness.
* Whenever a has a pair mate m spanning X with it and m is
  perpendicular to b, we have

      X·b = (X·a)(a·b),

  forcing the sign to be positive.

Use the same dot product sign across paths with the same
ends. All these conditions are linear over the field of
two elements when negative signs are coded by ones.
Gaussian elimination tests their consistency.

Finally include X and the formal horizontal normals for
all imposed pair contexts as in 057zs. Run the
[squared-cosine test](../squared_intervals.hpp) at depths
one, eight and 34. This permits coincident labels.

## 5. The remaining member of F

Fourteen graphs remain, all with n = 10. Let z be the
remaining member of F. Seek a colouring selecting Y with
X zero. Every Y-leaf then receives zero.

A context avoiding Y and z but using a new vertex can only
be a pair spanning X between a new Y-leaf and one old
member of F, or a triple with such a leaf and two old
members of F. Test each possibility individually by the
method of [057zt §2](057zt-active-restrictions-at-eleven.md).
Just four graphs permit any, each allowing one such pair.
Branch on whether it occurs. If present, represent the
new leaf and pair explicitly.

This gives eighteen graphs with all active contexts avoiding
Y and z represented. Now apply the one-remaining-ray method
of 057zt §3. It tests triples with z and two represented
vertices, triples with z, an old member of F and a new
Y-leaf, pairs spanning X with z and a represented vertex,
and finally the pair of z with a new Y-leaf. These are
events A, B, C and D respectively in 057zt. All extension
tests use depth one.

Possible coincident labels do not affect the extension.
They represent leaves receiving zero. A context through
a represented leaf and z can use that label, and any
extra pair through Y already contains a selected ray.
All triples on the old vertices avoiding Y were retained
in §1. The checks of unknown edges between selected
vertices and of conflicts among horizontal directions
allow for additional perpendicularities and coincidences
as in [057zr §3](057zr-active-restrictions-at-ten.md).

## 6. Reproduction

Run [eleven_relation.py](eleven_relation.py) with assertions
and a C++20 compiler supporting unsigned 128-bit masks.
[eleven_relation.cpp](eleven_relation.cpp) uses one bit
per possible equality or opposition. The branch at a
completed conflict list is counted again after a forced
equality from the deletion test.
[relation_close.py](relation_close.py) rechecks the survivors.

```sh
python3 -B eleven_relation.py 9 10 > /tmp/eleven-small
python3 -B relation_close.py /tmp/eleven-small
```

| Stage | n = 9 | n = 10 |
|:---|---:|---:|
| Graphs | 879 | 3839 |
| Markings | 262407 | 6076030 |
| Up to automorphisms | 166590 | 4319402 |
| Entering conflict search | 148796 | 3534261 |
| Search nodes | 4729550 | 224237946 |
| Completed lists including forced mergers | 1421607 | 86098292 |
| Reaching sign and order tests | 81386 | 7765449 |
| Interval tests | 11091 | 1625928 |
| After depth one | 3 | 2173 |
| After depth eight | 0 | 45 |
| After depth 34 | 0 | 14 |
| Without a certified colouring | 0 | 0 |

Across the eighteen branches
[eleven_active.py](eleven_active.py) checks 98 events of
type A, 180 of type B and 128 of type C. There are 124
candidate conflicts of type D, each resolved on its first
selection test. No graph remains.
