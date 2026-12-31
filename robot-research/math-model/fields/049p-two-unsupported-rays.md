# Two unsupported rays in a different completion

Use the rigid nineteen-ray part P of Conway–Kochen from
[049m](049m-dominating-nineteen.md). Consider distinct real rays
with all perpendicular pairs and geometric bases imposed.
A support of an outside ray is a neighbour in P.

**Theorem, computer-assisted.** If X contains P and at most
one outside ray without support, then uncolourability at order
at most 31 forces **the Conway–Kochen set** with all positions
fixed by P. In particular with exactly one unsupported ray
the set is colourable.

Thus by [049n](049n-seven-supported-rays.md) any different
uncolourable completion through order 31 must have two to five
unsupported rays and at least seven supported outsiders.

## 1. The outside graph

The case of no unsupported ray is 049m. Let x be the unique
unsupported ray. As in 049n pass to an uncolourable subset
minimal subject to containing P. If x disappears then 049m
already gives a contradiction since at most thirty rays remain.
Write H for the exact graph on outsiders. Apply the degree,
triangle and deletion tests of 049n at x.

An all-supported outside triangle is denoted by F. Use
[049o](049o-generated-neighbours.md). No F meets a triangle
through x. Any F containing a neighbour of x is irrational.
In H the singly supported vertices include every vertex at
distance one or two from x.

Classify supported outsiders by their contacts with P.

* S has one support.
* D has two supports, fixing the ray at one of 44 possible
  positions. Write C for the twelve D with perpendicular supports.

Each C requires a mixed basis with those two supports. All other
mixed bases are given by an H edge uv whose ends have a common
support p. Call such an edge M. Its ends cannot both be D by
049m §1. A C belongs to no M, since each support already has a
common perpendicular with it in P. A vertex of type S belongs
to at most one M. A vertex of type D outside C belongs to at most
two M, one per support. Thus M consists of isolated edges and
paths of length two with a D in the middle.

Try every assignment of D subject to the distance bound and
the requirement that a leaf of H be D by the degree bound.
Then try every choice of C and M with these forms. No two C
may be adjacent. No M edge belongs to an H triangle by
uniqueness of the common perpendicular. Every outsider is
covered by a basis, so a supported vertex neither C nor on
an M edge must be in an H triangle.

## 2. Two quick extensions independent of support labels

Call each C and each M edge an obligation. There are j of them.
Such an obligation needs one selection exactly when none of
its supports is selected, using the common pole for an M edge.

**No F.** Select x. Require one vertex for each obligation,
choosing only an S endpoint at M edges. If independent choices
exist avoiding all neighbours of x, they work for any colouring
of P after dropping the choices at inactive obligations.
Indeed a chosen S or C then avoids every selected support.
Every H triangle already contains x. The same argument works
even if one obligation is left out. Select one of its supports
to make it inactive. The twelve colourings of P between them
select every member of P.

**Some F.** Take any independent set meeting all H triangles
and all obligations. Request zeros in P as follows.

* For each selected supported vertex on any H triangle request
  all its supports.
* Away from H triangles request nothing for S and C. At a selected
  D outside C lying on one M edge request the other support.
  At a selected D lying on two M edges request both.

If there are at most two requests, one of the twelve P-colourings
omits the requested rays, as checked directly. Drop supported
choices with a selected support. This preserves all H triangles.
On every active obligation the chosen vertex remains, and on
every inactive one it is dropped. This is a colouring.

## 3. Variables for the obligations

Use one variable per connected group of M, and a single variable
for each remaining supported vertex. Its alternatives are
assignments of supports, also giving exact rational positions
on each group containing a D. The counts come from 049m.

| Group | Alternatives |
|:---|---:|
| Unmatched S | 19 |
| One SS edge | 19 |
| C | 12 |
| One DS edge | 64 |
| Path SDS | 64 |
| Unmatched D outside C | 32 |

The last three use a D outside C. For either order of the two
supports, the position of each required S mate at pole p is
uniquely fixed by crossing p with the D position.

Use pairwise consistency checks as in 049n. Between variables,
adjacent vertices and vertices having a common H neighbour
cannot have a common support. Adjacent vertices cannot have
perpendicular supports. For two variables with known positions
check all their mutual contacts and distinctness. If one is
known and there is a cross edge to a variable of type S or SS,
the latter position is determined by the old support and the
known contact. In type SS its mate is then fixed too. Require
the exact single supports and the same contact tests. At one
variable use a least image of the support of S or the position
of D under quarter-turns, keeping both choices of orientation
at DS and SDS groups.

For each F use the 150 positions from 049m in all six orders.
In a component of H−x containing a D use only rational positions.
In a component containing an F with a neighbour of x use only
irrational ones. This uses propagation as in 049o. Enforce the
following tests on the three slots.

* Each variable with a D has to agree in position. Others
  must agree in support. At an SS edge the forced mate must
  have exactly one support. This is automatic for irrational
  slots since a rational mate with the common pole would
  determine the slot rationally.
* Each F has at most one vertex in variables containing D.
  Indeed any such vertex has double support itself or a double
  support at its forced mate. Direct inspection of all 150
  positions gives at most one such slot in each.
* The three vertices use distinct variables. Two in a common M
  would make an M edge belong to an H triangle. Two leaves of
  a single SDS path would force the central D to be the third
  member of the triangle, giving the same contradiction.

The implementation retains only the projections of this test onto
one and two variables. This suffices as a necessary condition.

## 4. Search and verification

For each colouring of P and each boundary choice of 049n require
some variable to prevent their union. A variable prevents the
union if a selected vertex has a selected support or it contains
an unhit active obligation. This is a disjunction of unary
conditions because the two endpoints of any M are in a single
variable. Branch on a short disjunction and propagate the previous
pairwise tests. Once the variables are fixed, run the
[squared-cosine interval test](../squared_intervals.hpp)
at depth one on the whole proposed graph. Only certified
contradictions discard such a graph.

Use the graph files from 049n and compile here with assertions
enabled. The [driver](ck_triangles.py) supplies the frame list.
The [checker](ck_one.cpp) uses the outside graph and deletion
routines of [049n](ck_boundary.cpp).

```sh
python3 -B ck_triangles.py > "$work/triangles"
g++ -std=c++20 -O3 -march=native -I.. ck_one.cpp -o "$work/one"
for mode in all some
do
  cat "$work/triangles" "$work/graphs11" "$work/graphs12" | "$work/one" "$mode"
done
```

The mode `all` means all outside triangles pass through x.
In each mode the program checks all 152,044 graphs.

| Mode | Assignments | After §2 | Search nodes | Interval calls | Survivors |
|:---|---:|---:|---:|---:|---:|
| all | 1,454,401 | 755,486 | 54,280,485 | 11,180 | 0 |
| some | 7,959,319 | 5,252,479 | 143,402,650 | 104,873 | 0 |

Assignments count the choices of x, D, C and M after the tests
in §1. The program prints a line per j giving this count, an
intermediate count after the first no-F shortcut, the count
after §2, survivors and search nodes in that order. The interval
calls are additional tests after all labels have been assigned.
