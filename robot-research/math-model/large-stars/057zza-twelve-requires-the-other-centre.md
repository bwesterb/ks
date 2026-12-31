# At twelve common rays, every active contradiction needs the other centre

**Theorem, computer-assisted.** Let X,Y be any distinct directions
and take a finite uncolourable family of distinct real rays in
dimension three. Let F consist of the other rays nonorthogonal to
both X and Y. If |F| = 12, then X,Y belong to the family and are
nonorthogonal. Among the rays other than Y nonorthogonal to Y,
**dropping X and all contexts containing it restores an independent
selection** meeting every remaining orthogonal triple and every
remaining perpendicular pair spanning Y. The result is symmetric.

In particular, when **either direction is absent, at least
thirteen other rays are nonorthogonal to both**, by
[057zw](057zw-twelve-at-any-order.md). At any pole Y in a KS
family, write m for the number of active rays, namely the
directions distinct from Y nonorthogonal to Y. Every vertex of
degree m−13 in the active perpendicularity graph must occur
in every active contradiction at Y. There is no order cutoff.

## 1. Choosing the old vertices

If X,Y are perpendicular and |F| = 12, their orthogonal frame
has at most twelve interiors. By [047](../interior/047-twelve-interior-rays.md)
and [047b](../interior/047b-twelve-forces-conway-kochen-or-peres.md)
there are exactly twelve, with a copy of Conway–Kochen or Peres
in this frame. Each copy also has nonaxis rays in the plane
spanned by X,Y. Those rays are in F too, a contradiction.

Take nonorthogonal X,Y. If X were absent, adjoin Y if needed.
The old active rays at Y already give a contradiction. Indeed
an independent choice meeting their active contexts extends
by Y one with all horizontal rays zero. Here a horizontal is
a perpendicular to Y. Thus to prove both assertions it suffices
to exclude an active contradiction omitting X.

Adjoin X,Y if absent, their common perpendicular h, the other
members of the bases through X,h and Y,h and the common
perpendicular of each member of F with each centre. Require
all geometric bases and perpendicularities. F is unchanged
and any proposed contradiction omitting X survives. Choose
a smallest such contradiction and call its vertices old.
Use n old rays in F and L other old vertices, called leaves,
which lie in X⊥ outside h.

**At least eighteen vertices are old.** Use the marking tests
of [057zy §§1–3](057zy-small-active-obstructions-and-a-plane.md).
They apply because X is outside the old vertices. In particular
two old leaves have no common old neighbour. Marking four
old leaves on the fifteen-ray graph, four on the sixteen-ray
graph or five on a seventeen-ray graph leaves no survivor.
By [028](../active-rays/028-fifteen-active-rays.md) the only
possibility below eighteen is therefore fifteen vertices with
all twelve members of F old.

In that case take the closure of
[030b](../active-extension/030b-extending-the-fifteen.md).
Use an old colouring with Y zero selecting X if X belongs to
the closure. Otherwise choose a colouring allowing X by facts
1 and 2 of 030b, then select X. Every remaining active vertex
outside the closure is an X-leaf and can be set to zero.
Complete horizontal pairs outside the closure avoiding the
horizontal perpendicular of X. These choices hit every base.
Indeed a base away from Y with just one active vertex outside
the closure is impossible. Two old active rays would complete
inside it, as would an old active ray and its unique horizontal
perpendicular. With at least two outside active rays the base
contains X, since any two leaves complete at X. This contradicts
uncolourability.

## 2. Counts and markings

Retain every active context on the old vertices and a
minimal set of extra perpendicularities preserving the
contradiction. Every old vertex occurs in a context. Its
degree is at least two, or three if it occurs in a triangle,
by the elementary restoration argument of
[057zu §3](057zu-removing-the-other-centre.md).

Use the notation of 057zu §1 for bases avoiding the centres.
The counts are t for triples in F, a,b for pairs completed
in X⊥ or Y⊥ respectively outside h, e for pairs completed
by h and s for singletons completed by a ray in each plane
outside h. By 057zu (1) and [057zn (2)](057zn-outside-two-planes.md),

    s+e+max(a,b) ≤ 9,     t+a ≥ 3,     t+b ≥ 3.                 (1)

The graph on the n old members of F has no isolated vertex
because each member has at most one neighbour in X⊥.
It has no square. Take every triangle as a context and
write T for the number of triangles. Mark

* p edges spanning Y, the x marks in the program,
* q edges forming a triple with an old leaf, the y marks,
* a set S of singleton vertices paired with an old leaf
  to span Y, with Z = |S|.

Both sets of edge marks are matchings outside triangles
and avoid S. A leaf cannot occur with a second leaf, since
a triple would need X and a pair cannot span Y. Its context
with just one member of F has a horizontal completion other
than h, since otherwise the F member would be X. All required
horizontal completions are present after enlargement. Hence

    p ≤ b+e,    q ≤ a,    Z ≤ s,    Z + max(p,q) ≤ 9,
    18−n ≤ L ≤ Z+q,    L+q ≤ n,    9 ≤ n ≤ 12.                (2)

The second leaf bound uses one distinct member of F per
leaf and a further one for each marked edge completed by a
leaf. Each end of a y mark has degree at least two within
the graph on the n vertices. By
[027c](../zero-arcs/027c-nine-required.md),

    T + p + q + Z ≥ 9.

For n = 12 every member of F is old. Then T = t, p = b+e,
and T+p ≥ 3. Split according as t+a ≥ 4 or t+a = 3 and
write d = 4 or 3 respectively. Since the a pairs form a
matching outside S,

    T + floor((12−Z)/2) ≥ d.

At least 2 max(0,d−T−q) members of F have no old leaf
contact. Indeed each of the a−q remaining pairs uses a new
leaf, which must be the unique neighbour in X⊥ of each
endpoint. In the case d = 3 also impose T+q ≤ 3 and
Z+3−T ≤ 9 by (1).

## 3. Positive statements about leaves

Generate the square-free graphs up to relabelling by the
minimum-degree extension of [057zx](057zx-thirteen-without-either-normal.md).
Mark them subject to §2. Use the acyclicity comparisons for
both mark types and the integral weight and cone tests of
[057zp §2](057zp-one-absent-normal.md). Compare markings
under automorphisms of the graph.

As in [057zv §§2–3](057zv-all-eleven-in-the-active-obstruction.md),
form one unit per y mark and one for each remaining vertex
of F in the graph. The y marks and singleton vertices in S
give the required units. Each has an old leaf label, and
every other unit may have one if a contact to an old leaf
was retained. Every leaf labels at least one required unit.

For each independent choice U on the n vertices meeting
every triangle and x mark, let C be the units it meets
and O the required units it misses. The only obstructions
to extending U are

* a unit in C and a unit in O have equal leaf labels, or
* two units in O have perpendicular leaf labels.

Indeed units in O force their leaves on. Units in C
force their leaves off when present. One can give all
other leaves zero. There is no requirement to meet an edge
between leaves because X was omitted.

Require at least one such positive statement for each U.
A statement forces both labels to be present. Two different
units cannot have equal labels when their vertices are
adjacent or have a common neighbour. Adjacency would give
a retained y mark and a common neighbour would make a square.
Two singleton units cannot share a leaf. Units joined by
an edge cannot have perpendicular labels. Propagate
equalities and perpendicularities using the matching
of perpendicular directions in X⊥. Branch on the first true
statement of a short unmet list, excluding earlier alternatives
on later branches. Always keep at least 18−n possible distinct
required labels.

Use the restoration tests of 057zv §3 with just the two
obstructions above.

* Deleting a vertex of F discards its contexts. The other
  member of a y pair still forbids its leaf if selected.
* Deleting an extra edge within F requires selecting both
  ends. Deleting an optional contact to a leaf requires
  selecting its F endpoint and ignoring the contact.
* At a terminal list any retained optional contact must
  participate in an imposed equality. Otherwise deleting
  that contact leaves every imposed obstruction intact.
  This determines all contacts and permits the degree and
  missing-contact checks from §2.
* Test deleting each occupied class of leaf labels. Omit
  its units from O and ignore statements touching the class.
  Failure to restore any choice forces the class to coincide
  with another occupied class, so branch on possible merges.

The search needs no separate test of minimality for extra
edges between leaves.

## 4. Geometry and verification

Use the strict projection comparisons and three-edge sign
equations of 057zv §4 at pole Y, together with the semicircle
and pair sign tests of [057zw](057zw-twelve-at-any-order.md).
As there, omit strict comparisons and nonzero determinant
tests between leaf classes still allowed to coincide.
Insert X as a geometric vertex perpendicular to every
leaf. Orient X and the active vertices v by positive dot
product with Y. A known nonzero weight

    w(v) = (X·v)(Y·v)/(X·Y)

fixes the sign of X·v, so require this sign in each
three-edge equation giving that dot product. Append the
pole and a formal horizontal normal for each x or singleton
pair. Use the squared-cosine interval test allowing
coincident formal labels. X plays no role in the active
colouring test.

Run [plane_relation.py](plane_relation.py) with
[plane_relation.cpp](plane_relation.cpp) and then
[plane_finish.py](plane_finish.py), with assertions enabled.
The first command covers all n below twelve and the case
d = 4 at twelve. The second covers d = 3 at twelve. The
last command retests every survivor at depth eight.

    python3 -B plane_relation.py > /tmp/ks-planes
    python3 -B plane_relation.py --three > /tmp/ks-three
    python3 -B plane_finish.py /tmp/ks-planes /tmp/ks-three

Here are the counts. The markings column is after the
automorphism test, nodes count the search on positive
statements, and the last two columns count interval tests.

| n | d | Graphs | Markings | Nodes | Depth 1 | Depth 8 |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | | 879 | 9 | 589 | 0 | 0 |
| 10 | | 3839 | 14447 | 270111 | 0 | 0 |
| 11 | | 20112 | 6570931 | 59651683 | 972 | 0 |
| 12 | 4 | 126864 | 632144059 | 3960666003 | 103852 | 2 |
| 12 | 3 | 126864 | 205264138 | 2050436352 | 190816 | 5 |

All seven depth-eight tests exclude their graph. This proves
both the membership assertion and the necessity of the other
centre in every active contradiction.
