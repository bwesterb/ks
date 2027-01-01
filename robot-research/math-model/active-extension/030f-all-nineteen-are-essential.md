# All nineteen active rays are essential at equality

**Theorem, computer-assisted.** Fix any direction Y and a
finite uncolourable family of distinct real rays in dimension
three. Count as active the rays outside Y and Y⊥. If there are
exactly nineteen active rays, then **after deleting any active
ray one can select Y**. This remains true if Y was initially
absent and one adjoins it, and even if one adjoins any finite
set of further rays of Y⊥. Use all geometric constraints.

Equivalently, on the nineteen active rays require a pairwise
nonorthogonal selection hitting every active orthogonal triple
and every orthogonal pair whose span contains Y. This problem
is contradictory and deleting any vertex makes it soluble.
An obstruction supported on at most eighteen active rays forces
at least twenty active rays in the whole family.

For a member Y this describes equality in the degree bound
of [030e](030e-nineteen-companions.md), at degrees 9, 10 and 11
for orders 29, 30 and 31 respectively. Criticality is not
assumed. This result alone does not exclude equality.

## 1. Old contradictions

Adjoin Y if necessary. A transversal of the active problem
would extend by selecting Y and putting its perpendicular
neighbours, the horizontals, at zero. Every basis avoiding
Y uses at most one horizontal, so every such basis would
be hit. Conversely a colouring with Y selected gives an
active transversal when all pair normals are present. This
also explains the assertion about adjoining horizontals.

Suppose a proper subset already gives a contradiction.
Take a smallest such subset. By
[057zzd](../large-stars/057zzd-nineteen-active-rays.md) we may assume
it has eighteen vertices. Call them old and the nineteenth
vertex z. As in 030e, keep all old active triangles,
then minimize the requirements on pairs spanning Y and
the extra old perpendicularities. We have two sources
of old graphs.

* Through ten retained contexts, use
  [091g](../cubic-zero/091g-ten-contexts-through-eighteen.md).
  Take the labelled graph of [091](../cubic-zero/091-ten-bases-forcing-zero.md)
  from [marked.py](../cubic-zero/marked.py), omitting the
  additional edge (16,21) to give its fourth formal normal
  just its defining incidences. This forgets a constraint and
  leaves the six active triples and four pairs unchanged.
* For at least eleven retained contexts use the 565 graphs
  of 030e §2 after the depth-34 interval filter.

Each input has all old active triangles. It may omit
perpendicularities and requirements on spanning pairs.

## 2. Add z

The ray z is in a geometric basis. Otherwise deletion and
restoration at zero would leave an uncolourable system with
only eighteen active rays, contrary to 030e.

A basis through z is either a triangle with two old vertices
or uses one old vertex and a horizontal. Indeed two
horizontals in a basis would have Y as the third ray.
In the latter case the old vertex and z form a pair
spanning Y.

1. Enumerate every nonempty list of active triangles at z.
   Their old pairs have disjoint endpoints. Each pair can be
   tested first on its own by adding just that triangle.
   Discard a pair with a known common neighbour, since the
   new common neighbour z is distinct. At every insertion
   the graph induced on the old vertices must still have
   only the recorded old triangles.
2. With no active triangle, mark a pair between z and
   any one old vertex free of the old marked matching.
   Attach its formal horizontal normal. There cannot be two
   such pairs through z since the other ray in the plane
   of Y,z is uniquely determined by perpendicularity to z.

Apply the same active common-neighbour and depth-one interval
checks as 057zzd. When two active vertices have a common
active neighbour they cannot have another common neighbour.
Two formal horizontal labels alone may coincide.

| Source of z | Generated | After filter |
|---|---:|---:|
| Nonempty triangle list | 5,619 | 4,662 |
| One marked pair | 3,918 | 3,917 |

All active triangles are now recorded. The first case
allows a further unmarked pair through z.

## 3. Try Y at zero

Use the simultaneous conflict test of 057zzd §2, on the
nineteen active vertices. For clarity write h(x) for
the common perpendicular to x and Y. A spanning pair p
has one such horizontal h(p) for both endpoints. For an
independent set S meeting all active triangles, the forced
horizontal zeros are h(x) for x in S. The forced horizontal
ones are h(p) for spanning pairs p disjoint from S.

The horizontal problem consists of choosing exactly one
from each perpendicular pair in Y⊥, after adjoining
partners. Its possible conflicts and the omitted active
edges therefore give just these alternatives.

* Two members of S are perpendicular.
* Two h(x) for x in S are perpendicular.
* A member of S is perpendicular to a forced h(p).
* Two forced h(p) are perpendicular.

Include even uncertain spanning pairs, after removing ones
impossible already on the old graph or the extended graph.
For each S make a row of all possible conflicts. An
uncolourable placement must realize at least one entry of
every row simultaneously. Select one row, try each entry
and impose the corresponding perpendicularities, including
the defining pair edges of any normals needed. Reject an
entry only by the matching, common-neighbour, triangle and
interval tests of 057zzd. The search uses depths 1 and 8.
If the search limit is reached, the branch requires its
own exclusion by intervals.

Of the 8,579 filtered graphs, 2,804 closed without descending
in the simultaneous search. The other 5,775 needed branching.
There were 34,134 nodes in total and maximum depth seven.
No graph remained. This proves the theorem.

## 4. Replay

Use the complete six classifier logs of 030e §4 in order.
From this directory with assertions enabled,

~~~bash
python3 -B one_more.py /tmp/ks-companions/part{0,1,2,3,4,5}
~~~

[one_more.py](one_more.py) uses the input grouping and
interval filter of 030e and the simultaneous search of
[nineteen_active.py](../large-stars/nineteen_active.py).
The extension calculation was also run with an in-process
interval filter. The replay with the standalone filter on
the same 565 graphs and the marked example gave identical
totals and maximum depth.
