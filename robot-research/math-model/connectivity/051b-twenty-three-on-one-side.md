# At least 23 rays on the side forcing zero

**Theorem, computer-assisted.** Let G be the full orthogonality graph of
a ray-critical real KS set on n ≤ 31 rays in dimension three. Fix any
ray v and put H = N(v). In G−N[v] there is a component A such that

    |A| ≥ 15,           1 + |H| + |A| ≥ 23.

Every component of G−N[v] contains a triangle. Thus the **total**
number of vertices outside A in G−N[v] is at most 6, 7, 8 on
29, 30, 31 rays respectively. In particular removing a closed
neighbourhood leaves at most three components. Whether it must be
connected remains open.

All bases and perpendicular pairs are imposed. Each ray lies in a
base, or it could be restored at zero after deletion. Its degree
is at least three, since at degree two it could be restored by
inspecting its two mates.

## 1. Choosing a side

Call the members of H horizontal, and the vertices of G−N[v] active.
Every active vertex has at most one horizontal neighbour, the
common perpendicular with v. In particular it has degree at least
two within its active component.

Every base avoiding v is either an active triangle or an orthogonal
active pair completed by a horizontal ray. Such a pair spans v,
so each endpoint determines its partner by orthogonal projection
of v. These pairs form a matching P. None occurs in an active
triangle. Bases through v use the edges of the horizontal matching.

**Triangle lemma.** An active component with no internal triangle
could always be restored to a colouring of the rest. In each of
its pairs in P with horizontal completion at zero, select the
endpoint with larger absolute inner product with v, breaking ties
arbitrarily. Give zero to all other vertices of the component. Each
selection has squared inner product at least 1/2 with v. Two
perpendicular selections would have to span v by equality in the
projection bound, making them partners in the same pair. A selected
vertex has only its own horizontal neighbour. This proves the
extension, contradicting criticality.

Now insist on v = 1, so that H receives all zeros. The active
components separate. At least one component A has no independent
selection hitting its triangles and all its pairs in P. Let C be
the subsystem on A, H and v, and B the remaining active vertices.
By [028](../active-rays/028-fifteen-active-rays.md), |A| ≥ 15.
Assume |C| ≤ 22. By [037b](../prescribed/037b-forced-one.md)
there are colourings of C, and each h in H receives zero in
some such colouring. All of these have v = 0. None can extend
over B, which is nonempty.

Write k = |H|. Since v is in a base and has degree at least
three, 3 ≤ k ≤ 6 and H contains a perpendicular pair. The small
contradiction results give

| k | minimum size of A | maximum size of B |
|---:|---:|---:|
| 3 | 17 | 10 |
| 4 | 17 | 9 |
| 5 | 15 | 10 |
| 6 | 15 | 9 |

For the first two rows take a smallest contradictory subset of A
with its induced triangles and pairs in P. At size 15 the four
mandatory horizontal completions of [028b](../active-audit/028b-context-search-and-rigidity.md)
are distinct and pairwise nonorthogonal. They need a fifth
horizontal ray for a base through v. At size 16 the sole possible
graph from [030](../active-extension/030-seventeen-nonorthogonal.md)
requires five horizontal completions. All five are distinct and
pairwise nonorthogonal. The checker adds, for each pair of labels,
their mutual perpendicularity or the first label's perpendicularity
to an endpoint completed by the second. The latter is necessary
for coincident labels. All twenty tests fail at depth five by the
interval rules of 028. Hence this case needs k ≥ 6.

These classifications apply with just the paired contexts completed
in H. The context enumerations of 028b and 030 allow any matching
of retained pairs on deleting dispensable pair requirements, even
when other active pairs could also span v.

## 2. Small boundary choices

For a fixed selection of horizontal rays, let the blocked set in B
consist of the neighbours of those selected rays. Call the selection
bad if there is no independent set avoiding the blocked set and
meeting every active triangle and every pair in P whose horizontal
completion is unselected. This definition concerns B alone.

Here are the small-side checks used below. In each item, different
letters including primes denote distinct horizontal rays. In items
2–4 we list only the ones, with all other horizontal rays zero.
These tests do not require a labelling of the rays of A.

1. For k = 3 and |B| ≤ 10, or k = 4 and |B| ≤ 9, all bad
   selections that choose exactly one endpoint of every horizontal
   edge have a common selected ray, unless there are no bad
   selections.
2. For |B| ≤ 10 and a perpendicular to a′, the selections {a}
   and {a′,b} cannot both be bad.
3. For |B| ≤ 9 and a perpendicular to a′, the selections {a,b},
   {a′,c}, {a,c} cannot all be bad.
4. For |B| ≤ 9 with a perpendicular to a′ and b perpendicular
   to c, the selections {a,b}, {a′,c}, {a,c,d}, {a,c,e} cannot
   all be bad.

Item 1 already contradicts 037b for the first two rows. We prove
the other rows before giving the verification of these four facts.

## 3. Five or six horizontal rays

For k = 5,6 the bound on C gives |A| ≤ 16,15 respectively.
The size-16 contradiction cannot occur, since it needs six
horizontal rays in addition to the state and sixteen active rays.
Thus A contains the pointed fifteen of 028b. Call their four
horizontal completions D = {8,10,15,18} in the original labels of
[028](../active-rays/028-fifteen-active-rays.md). The following
facts use its exact coordinates and are checked in the script.

* With v zero, any singleton of D is a possible horizontal
  selection. For a singleton other than {18}, no active ray is
  selected in all colourings for that singleton.
* Any pair from D except possibly {10,15} is a possible selection.
  So are {10,15,8} and {10,15,18}.
* Among the horizontal normals of the fifteen active rays there
  is no perpendicular pair. In particular a horizontal mate of an
  element of D touches none of the fifteen.

There is only one possible additional active ray in A, and only
when k = 5. The fifth horizontal ray is then a mate of a member
of D. The new active ray must occur in a base. No old horizontal
ray can complete a new pair with an old active ray, since each
member of D has only its original pair as active neighbours.
All old active edges except (3,17) have known completions.
Thus the new ray must complete (3,17). Its neighbours among the
old rays are 3, 6, 17, and it touches no mate of a member of D.
All four singleton choices on D are still possible.

There are three possibilities for the horizontal edges.

* **One edge from a in D to its mate a′.** Select {a} or
  {a′,b} for another b in D. These are allowed on C by the singleton
  choices. An additional isolated horizontal ray at zero imposes no
  new pair context, since the only extra active edge (3,17) cannot
  span v by uniqueness of the partner of 3. Item 2 of §2 applies.
* **One edge a,a′ outside D.** There are only the fifteen active
  rays in A. At least one endpoint, say a, has no active neighbour
  in A. The other can touch at most one, since the only coincident
  normals belong to the four completed pairs, as checked by the
  script. Pick distinct b,c
  in D with c different from 18. The selections {a,b} and {a,c}
  extend on C. For {a′,c} avoid the one possible active neighbour
  of a′ using the first fact above. Apply item 3.
* **Two edges.** Write them as a,a′ and c,b with a,c in D and
  a′,b their mates. We have {a,b} and {a′,c} by the singleton
  choices. Unless {a,c} is {10,15}, we also have {a,c}, and
  item 3 applies. In the exceptional case take d = 8 and e = 18
  and use the two triples of the second fact with item 4.

This completes the proof subject to the small-side checks.

## 4. Checking the small side

Run `python3 -B smaller_components.py` from this folder, with nauty
geng on the path or its executable in GENG, and a C++17 compiler.
The [checker](smaller_components.py) imports the exact operations
of 028 and the interval filter of 030.

Generate all square-free graphs on the vertices of B of minimum
degree two, allowing disconnection. For each, take all matchings
of edges outside triangles that cover every vertex not in a triangle.
Discard any matching violating strict order of squared projections.
Indeed, when x has partner y and another paired ray z ≠ x is adjacent
to y, we have

    |v·z|² < 1 − |v·y|² = |v·x|²

by uniqueness of the partner. These strict inequalities cannot
contain a directed cycle.

Use each matched pair and each unpaired singleton as an atom. The
neighbours of any horizontal ray form a union of atoms. Two
vertices from different atoms in the union cannot be adjacent,
since that would give a completed pair. Nor can they have a common
active neighbour, since the horizontal ray already gives a common
perpendicular. For two perpendicular horizontal labels, their
neighbour sets are disjoint and there is no edge across them.
Indeed the horizontal projections of such active neighbours
are perpendicular, and their components along v are nonzero.

For items 2–4 generate all candidate neighbour sets with these
conditions, including the empty set. Test a blocked set by branching
on an available vertex of a context still requiring a one. Selection
forbids its neighbours and hits all its contexts. For each pair
in P, both its vertices are blocked together or neither is blocked.
Enumerate the bad singletons and ordered bad pairs, imposing
disjointness of neighbour sets at different labels. Combine these
as in the three statements, testing the indicated perpendicular
pairs. In item 4, once a,b,a′,c have been fixed, check that any
two possible further groups completing a bad triple meet, including
the possibility of two empty groups.

For item 1 use all assignments of atoms to k horizontal labels,
allowing an unpaired singleton to have no label when its internal
degree is at least three. Try one horizontal matching edge and,
at k = 4, also two edges. Test each possible selection with one
endpoint per edge. Twenty assignments remain without a common
selected ray among their bad selections.

**A sign test for two triangles.** Fix a right angle rotation J
in the horizontal plane. In a triangle whose vertices all have
horizontal neighbours hᵢ, represent them as aᵢ v + bᵢ Jhᵢ.
Both coefficients are nonzero. The three inner products among
the hᵢ have strictly negative product by orthogonality, since

    hᵢ · hⱼ = −aᵢaⱼ / (bᵢbⱼ).

So the horizontal triples {u,w,h} and {u,w,k} cannot both occur
with h perpendicular to k. Otherwise both terms in

    u·w = (u·h)(h·w) + (u·k)(k·w)

have sign opposite to their nonzero sum. This excludes sixteen
of the twenty assignments. For the other four add all horizontal
labels, their specified edges and v to the active graph. Each
fails the interval test at depth one.

| Size of B | Graph and matching choices | Assignments for item 1 | No common one | Interval checks |
|---:|---:|---:|---:|---:|
| 3 | 1 | 12 | 0 | 0 |
| 4 | 0 | 0 | 0 | 0 |
| 5 | 1 | 32 | 0 | 0 |
| 6 | 5 | 536 | 0 | 0 |
| 7 | 15 | 1154 | 0 | 0 |
| 8 | 62 | 8206 | 0 | 0 |
| 9 | 280 | 73053 | 20 | 4 |
| 10 | 1770 | 16323 | 0 | 0 |

The first count includes the strict order test. At size ten only
k = 3 is needed in item 1.
