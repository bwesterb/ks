# At most one Yu–Oh copy through order 31

**Theorem, partly computer-assisted.** Every covered
uncolourable family of at most 31 distinct real rays in three
dimensions contains **at most one** copy of Yu–Oh. No
minimality is needed. It even suffices for the four body
diagonals of each proposed copy to be covered in the family.

Thus in such a family all the seventeen-ray exceptions from
[073](../three-colours/073-seventeen-to-need-four.md) must
have the **same thirteen-ray core**. This still allows
different terminal completions at its four body diagonals.

## 1. The last geometry

Use [049zze](049zze-two-yu-oh.md), with U the union of the
two remaining copies. In particular \(|U|=23\). Let F consist
of the four rays uncovered inside U. Let S consist of their
four exterior common normals. We only need
\(J=\varnothing\) or \(J=\{x\}\) for \(x\in S\).
None of F is covered in \(W=U\cup J\).

Starting with W complete every perpendicular pair by its
common normal, repeating until stable. Denote the result by Q.
The order is 43 or 46 according as J is empty or nonempty.
We may enlarge our hypothetical uncolourable family by all
of Q. By 049zze §4 the further rays fall into at most
\(4-|J|\) **units** of the following two kinds.

1. An individual ray.
2. A marked pair. Its two rays form a basis with a specified
   \(p\in F\), and each p is used at most once.

Indeed each label in F needs one ray outside W for coverage,
which can belong to Q, or a pair outside Q. Different labels
use distinct further rays by the definition of J. So only a
pair's second member and the further individuals outside Q
need be counted against \(31-|W|-4\). Minimise the family
outside Q. Deleting one endpoint of a marked pair converts the
other to an individual at the same cost.

Let M be the remaining set outside Q. Every member lies on
a basis and has degree at least three in \(Q\cup M\), since a
ray on no basis can be set to zero and a degree-two ray on a
basis can be restored using its two neighbours. No basis
contains two members of Q and one member of M. Write
**mixed** for a pair in M whose common normal is in Q, and
**pure** for a basis contained in M. Thus every member of M
lies on a mixed pair or a pure basis. A neighbour in Q is
called a support.

## 2. First close Q inside the candidate

Form \(Q\cup L\) by repeatedly adjoining a member of M
with two neighbours already present. Write \(H=M\setminus L\).
Each marked pair lies wholly in L or wholly in H, since
a single endpoint with its pole determines the other.

We use the following small checks.

* On Q or on Q with at most **one** generated unit added,
  any two labels can be omitted in a KS colouring.
* With at most **two** generated units added, any one
  label can be omitted.

Here generated means constructed by the rule defining L.
For the proof use [two_yu_dense.py](two_yu_dense.py).
If one endpoint x of a pair at p has a further support q,
then \(x=p\times q\) and its mate is \(p\times x\).
Call the pair anchored. The finite cases are as follows.

* An individual alone can be omitted, and one generated
  marked pair is anchored.
* Two generated individuals require a selection only when
  they form a mixed pair, necessarily anchored.
* For an anchored marked pair and an individual, the latter
  can be omitted unless it forms a mixed pair with a marked
  endpoint. Enumerate these common normals. If the marked
  pair is unanchored, no such mixed pair is possible, since
  the only support of each endpoint is its pole. Omit the
  individual. Use either marked endpoint when needed, which
  also permits omitting either one.
* Of two generated marked pairs at least one is anchored.
  Enumerate two anchored pairs directly. Otherwise use the
  contact that generates the second pair from an endpoint
  of the first.

In the last case that contact and the pole of the second
pair determine its two rays. For the finite tests use the
colouring masks of 049zze §4. Within each set of at most
four further rays try every selected subset and record the
compatible colourings of Q. This directly tests all the
claimed omissions. There are 72 initial colourings used for
the 43-ray Q and 116 for each 46-ray Q.

Apply [049zf](049zf-eight-outsiders.md) to the family
\(Q\cup L\) and its exterior H. Every member of H has at
most one neighbour in \(Q\cup L\).

* If \(|H|\ge6\), H uses at least three units, leaving
  at most one for L. Since \(|H|\le8\), two omissions
  suffice for extension by 049zf.
* If \(3\le|H|\le5\), H uses at least two units, leaving
  at most two for L. One omission suffices.

For \(|H|\le2\) no vertex of H can have degree three, since each
has at most one neighbour in \(Q\cup L\). Thus a nonempty H
is impossible and **all of M is generated**.

## 3. Generating connected components

Consider the graph on M with all perpendicularities. A marked
pair belongs to one component. In each nonempty component the
first generated member has at least two supports. Thus some
unit is a **root**, an individual with two supports or an
anchored marked pair.

Between any two units there is at most one edge. Two contacts
to a single member of a unit would identify it with the other
pair's pole in Q, and two disjoint contacts make a four-cycle.
Work on the connected graph obtained by contracting the
marked pairs in this component. It has at most four vertices.

Start from any possible root. From a known ray u in a
previous unit the following moves exhaust the ways to adjoin
a supported unit touching u.

* A marked pair at p has endpoints \(u\times p\) and
  \(p\times(u\times p)\).
* For an individual v with support q, \(v=u\times q\).
  When the joining edge is required to be mixed, take q among
  the supports of u. This suffices since the common normal of
  u and v is then such a support.

Check that new positions are outside Q and distinct from
earlier positions. When computing \(u\times q\) with
\(q\in Q\), the result is in Q precisely when u and q
have a common neighbour there. These tests use arithmetic in
\(\mathbb Q(\sqrt2)\), with a common integer factor removed
after each cross product.

### Every individual occurs in a mixed pair

Choose a spanning tree of the contracted graph such that
every individual is incident with a mixed edge of the tree.
For existence, take spanning trees of the connected components
of the mixed edges between units, then join these trees by
further edges. A singleton component of that forest can only
be a marked pair.

Enumerate by the moves above, letting an individual wait for
a mixed edge to a later unit if its joining edge was not
mixed. Each further tree edge can clear at most one waiting
individual, so more waiting individuals than remaining units
can be pruned. Test when none are waiting. This is the
function `mixed` in [two_yu_dense.cpp](two_yu_dense.cpp).

### A pure basis occurs

A pure basis lies in three different units. There is at most
one such basis in the component. Indeed any two triples of
units would share at least two units, hence use the same
joining edge there and have the same third ray. This also
shows that a fourth unit which is an individual must be
joined to one of the first three units by a mixed edge.

At most one member of the component has no support. Such a
member must be an individual. Since it has degree at least
three, it touches all three other units. If two members were
unsupported, they would touch each other, and each would
touch both remaining units. In each such unit they must
touch the same ray, by the four-cycle test. This gives
two common normals, impossible.

If the root is one of the three units, start from its
basis member. Reach a supported second member by a move
above and take the common normal of these two as the third
member. This is allowed to be unsupported. For a member in a
marked pair also try every unused compatible pole and adjoin
the mate. Finally add a fourth unit when present, using the
mixed edge requirement for an individual. This finds every
case where a root exists inside the triple of units.

If no root is among those three units, the root must be the
fourth. Start there and reach a supported unit of the triple.
When the root is an individual use a mixed edge. Such a
move must be available. Otherwise the only contacts from the
root to the triple could be to the one unsupported individual,
which has at most one such contact. This gives no way to
generate the first ray of the triple from the root and Q.
Now start the preceding triangle construction from that
reached unit. The functions `start`, `triangle` and `finish` perform
these steps. The two searches may overlap.

## 4. Compatibility of the components

Discard candidates with a vertex of degree less than three
or on no basis in Q together with that component. For each
other candidate store one mask of colourings of Q extending
over it. To compute the mask, enumerate subsets of its at
most eight rays. Skip subsets containing a perpendicular
pair. Exclude old colourings selecting a support of a
selected ray. Each pure basis must be hit, and each mixed
pair missed must have its pole selected.

All masks obtained are nonempty. The table counts tests with
repetition after the degree and basis filters, followed by
distinct masks. The second row applies to **each** of the
four singleton choices of J.

| Order Q | Roots available as individual positions | Units 1 | Units 2 | Units 3 | Units 4 |
|---:|---:|---:|---:|---:|---:|
| 43 | 452 | 0 | 28 / 14 | 312 / 47 | 1232 / 183 |
| 46 | 546 | 0 | 32 / 16 | 366 / 65 | — |

The root positions are all common normals outside Q of two
members of Q. A component needs at least two units. In a
disconnected case there must therefore be two components
of two units each, and the program checks that **every two**
masks for that size intersect. There is no edge between the
components, so compatible extensions give a colouring of
the full family. This contradiction proves the theorem.

## Reproduction

Run in this directory with assertions and overflow checks
enabled. No further input data are needed.

    c++ -std=c++20 -O3 -fsanitize=signed-integer-overflow \
      -fno-sanitize-recover=all two_yu_dense.cpp -o /tmp/two-yu-dense
    python3 -B two_yu_dense.py | /tmp/two-yu-dense

The C++ output reports the order of Q, number of individual
root positions and unit budget. Within each unit count it
reports entries to the mixed search, calls of the component
test, tests passing the degree and basis filters, and distinct
masks.
