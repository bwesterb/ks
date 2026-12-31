# Four forced ones on 25 rays imply degree at most nine

**Theorem, computer-assisted.** Let a colourable system of
25 distinct real rays in dimension three force four distinct
rays to one. Impose every perpendicularity and every geometric
basis. Then every ray has **at most nine neighbours** and so
occurs in **at most four bases**.

In particular, in the exceptional matching partition of
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md) at
order 31 every ray would occur in at most four bases.
Only a boundary ray of the big group could have degree ten,
and no higher degree is possible.

The calculation uses neither the eleven-base search nor a
bound of two forced ones on 24 rays. The number of bases
here is unrestricted. A useful feature of the method is
to leave the identity of the four marks undecided throughout.

## 1. Structure at a high degree

Fix four forced ones F. Every ray belongs to a basis.
Otherwise assign it zero after deletion and apply
[057zzw](057zzw-four-forced.md). Similarly each ray
outside F has degree at least three. At degree two a
ray in a basis can be restored by reading the values
of its two neighbours, so all four marks would still be
forced on 24 rays.

Suppose v has degree d ≥ 10 and belongs to r bases.
Call its d neighbours horizontal, in H. The other
m = 24−d rays apart from v are active, in U. No member
of H is in F by [037](../prescribed/037-horizontal-choice.md).
The r bases at v use 2r distinct members of H called
mates. The remaining d−2r members of H are unpaired.

Each active ray has at most one horizontal neighbour by
uniqueness of its common perpendicular with v. Each mate
needs at least one active neighbour, and each unpaired
horizontal needs at least three. Thus

    2r + 3(d−2r) ≤ 24−d,        d−6 ≤ r ≤ d/2.

Consider a basis away from v. It is an active triple or
two active rays and a horizontal. In the latter case call
the active endpoints a pair and the horizontal its label.
The pairs are disjoint by the same uniqueness argument.
A label used j times needs at least 2j active neighbours.
Every unpaired horizontal is a label since all rays are
covered.

We need **at least two distinct labels**. Otherwise take
p in F other than v. On U together with the possible
single label, prescribe p and that label zero by
[051c](../connectivity/051c-sharp-two-zeros.md), or
[057zzg](057zzg-always-assign-zero-on-23.md) with no label.
We can then select v and give zero to the rest of H,
contradicting the prescription at p.

The degree inequality allows at most twelve. At degree
twelve one has r = 6 and all mates have just one active
neighbour, giving no labels. At degree eleven one has
r = 5 and all mates again have just one active neighbour,
leaving at most one label. Thus d = 10 and m = 14.

* If r = 4, every mate has just one active neighbour and
  the two unpaired horizontals each have three. These two
  are the only labels, each used once.
* If r = 5, all horizontals are mates. The minimum cost of
  one active neighbour per mate leaves four spare contacts.
  Every pair uses at least one of these, so there are
  between two and four pairs.

## 2. Selecting v

Require a selection in every active triple and every pair,
respecting all active orthogonalities. These are exactly the
conditions for selecting v and giving H zero. This problem
has a solution by [028b](../active-audit/028b-context-search-and-rigidity.md),
since there are only fourteen active rays and v lies in the
span of every context.

Every such selection has size at least five by
[057zzx](057zzx-five-selected.md), since adjoining v must
give at least six. At least three common marks in U must
occur in every selection, namely the members of F other
than v. There could be four. Every vertex of U is in at
least one context since the original rays are all covered.

Build the graph of the active triples first, and then the
pair edges, with no extras yet. Use a matching for the
pairs. When inserting the edges of a new triple or a pair
the endpoints must have current distance at least four.
A shorter distance would repeat a basis edge, duplicate
a completion of an edge, or make a square. Use consecutive
new vertex numbers and the relabelling of
[051k](../connectivity/051k-degree-four.md). Pair edges are
recognizable since they are exactly the edges outside
triangles at this stage. Thus the symmetries used for these
inputs do not depend on the unknown horizontal incidences.

## 3. Which active selections have to be blocked?

The [first search](degree_at_forced.cpp) adds extra edges
at distance at least four. A row is a current independent
selection meeting every context. Maintain a set P of possible
marks containing the actual active marks along some branch.
Start with P = U. If a vertex has degree above six counting
the current active edges and one horizontal contact at each
pair endpoint, erase its neighbours from P by 037.

For a row s compute a subset D of P as follows.

* Only members of s can be in D. Require |s| ≥ 5.
* At p in P and s require some incident context in which
  every alternative has an edge to s outside p, already
  present or still possible. Otherwise remove p and
  choose an unblocked alternative in every such context.
  The chosen alternatives are compatible. In the plane
  perpendicular to p any contacts between alternatives
  from different contexts would identify the contexts,
  by uniqueness of the basis completion.
* If either size test fails, meaning |s| < 5 or fewer
  than three possible marks remain in D, put D empty.

In a target realization either some extra edge within s
kills the row, or P may be restricted to D. If D equals
P the row needs no branch. Otherwise branch on the possible
edges inside s and one further option when D is nonempty,
keeping s and restricting P to D. Ban earlier alternatives
when trying a later one, including banning all these edges
on the keep branch. Apply restrictions with no possible edge
immediately. A shortest branching list suffices. Require
some row left with at least five entries at every step.

At the end we have a partial active graph. Any further
active edges of the target may still be added in §5.
An actual target is covered by following the first edge
it uses in each list and taking the restriction if it
uses none. In particular **the identity of the marks
need not be recorded** when we pass to the second search.

Three more tests are used.

1. Apply strict projection comparisons from 051k §4.
   Order interchangeable vertices of the initial active
   graph by their adjacency lists, ignoring each other,
   as in [057zzaf §5](057zzaf-ten-bases-twenty-five.md).
2. For a pair i,i' and a different pair endpoint j
   adjacent to i', the squared overlap of i with v
   strictly exceeds that of j with v. Indeed the pair
   heights sum to one, and those of i' and j sum to
   less than one. Equality would give j = i by the
   unique partner of i' in a pair spanning v.
   Reject a directed cycle of these comparisons.
3. At a terminal partial graph suppress duplicates by
   attaching a formal separate label for each pair and
   a looped centre adjacent to those labels. This identifies
   the pair list up to permutation. No requirement of distinct
   geometric labels is imposed. Test the determinant signs
   from 057zzaf §4 on the active graph.

## 4. Restoring H

The [second search](place_horizontals.hpp) assigns the
pairs to labels in H, introducing the mates and the
unpaired horizontals in order within their two classes.
A label may be used again. The matching of the mates
is left until later. Respect the lower bounds of §1 on
the number of active neighbours at each horizontal. Add
v and H with the pair incidences, then try all remaining
single contacts. The contacts at each horizontal form
a subset of U and these subsets are disjoint. They may
leave vertices unused. Among still unassigned labels of
one class order the first active neighbours increasingly.

Within a horizontal's contacts, members of different
pairs and single contacts cannot be adjacent or have
a common active neighbour. These would give a further
pair or a square. Next try every perfect matching on
the mates. Two matched horizontals cannot have adjacent
active contacts by the square test. Add all bases at v.
All edges except possible further active edges have
now been determined.

Use strict projections and determinant signs after the
pairs have labels, after the remaining horizontal contacts
and after the matching. At the matching also use the
ordered quadrants of 051k §5 on the mates.

## 5. Colourings guaranteed to survive

Among active rays forbid simultaneous selection of **all**
pairs at distance at least four in the current graph,
in addition to all existing perpendicularities. Any
colouring that still works is genuine for any actual
extension, since no other edge can be added. In particular
it has size at least six.

First try v zero with these prohibitions. The intersection
of the resulting selections within U must contain at least
four possible marks, or there must be no such selection.
Indeed if any such selection exists then v is not forced,
and H contains no member of F. As always discard neighbours
of vertices of degree above six from the possible marks.

For surviving assignments repeat the procedure allowing
both values of v, counting v as a possible fourth mark.
Before forbidding each prospective edge, try it in the
projection and sign tests. If the edge already fails a
test, leave the pair of endpoints available for simultaneous
selection. This makes more of the guaranteed colourings
visible. If the intersection and size tests still pass
and some prospective edge remains, recurse with that
edge included or excluded. At every step the at least
three possible active marks are required.

## 6. Reproduction

From this directory use C++20 with assertions enabled.
The renamed old entry point may generate a warning.

    g++ -std=c++20 -O3 -march=native degree_at_forced.cpp -o /tmp/forced-degree
    /tmp/forced-degree 14 4 2
    for k in 2 3 4
    do
        /tmp/forced-degree 14 5 "$k"
    done

Here k counts pair contexts. The first table gives the
active inputs before enumerating rows, search nodes,
terminal partial graphs before relabelling, and those
passed to §4 after relabelling and signs.

| r | k | Inputs | Nodes | Terminal | Passed |
|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 950 | 72,765 | 48 | 11 |
| 5 | 2 | 950 | 72,765 | 48 | 11 |
| 5 | 3 | 2,268 | 1,008,583 | 71,872 | 17,608 |
| 5 | 4 | 2,603 | 16,680,639 | 1,822,403 | 242,069 |

The second table counts horizontal assignments through
the pairing of the mates, those passing the first test
of §5, those reaching the recursive check and those left.

| r | k | Matchings | First test | Recursion | Left |
|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 0 | 0 | 0 | 0 |
| 5 | 2 | 85,767 | 90 | 0 | 0 |
| 5 | 3 | 9,131,992 | 70,330 | 38 | 0 |
| 5 | 4 | 11,704,005 | 197,936 | 5,443 | 0 |

All four checks together took about 32 CPU seconds.
