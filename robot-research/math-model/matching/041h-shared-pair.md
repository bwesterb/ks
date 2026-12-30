# One extra pair between shared rays

**Theorem, computer-assisted.** Use a specified list of distinct
orthogonal triples of at most 30 distinct real rays in dimension
three, each ray occurring once or twice. Require exactly one
selection per listed base and forbid selecting perpendicular rays.
Suppose the only perpendicular pair outside the bases that involves
any shared ray consists of two shared rays h,g. Then a colouring
exists.

Together with [041e](041e-two-extra-ends.md),
[041f](041f-two-exceptional-edges.md) and
[041g](041g-one-exceptional-edge.md), this gives **M ≥ 3** for
every flat uncolourable list on at most 30 real rays. Here M is
the sum over shared rays of their counts of perpendicular neighbours
outside their listed bases. The pair in this note contributes two
ends to M. Pairs between private rays are unrestricted.

The main reduction leaves two edges required in every perfect
matching of a graph C. The interesting case has C connected. Then
we enumerate graphs on the bases of C, with no need to specify
the remaining bases up front. Almost every graph is resolved by
a short test using the two bases that a matching can leave open.
Only 95 cases reach the last checks.

## 1. Two mandatory edges

Pass to an inclusion-minimal uncolourable list if possible. Both
shared rays must keep both bases by 041e. Indeed a shared ray
remaining shared keeps both its bases, so extra ends cannot
increase, and losing even one end is impossible.

Use the graph K and decomposition D,A,C of [041g §1](041g-one-exceptional-edge.md).
The vertices are bases and the edges are shared rays, including h,g.
Recall that D is the set of vertices exposable by a maximum matching,
A its outside neighbours and C the remainder. Components of D are
odd and factor-critical. Each has a boundary of rays occurring in
only one of its bases. There are pairwise nonorthogonal boundary
representatives, one per component. These extend via a matching
covering A from D, internal matchings after one deletion in each
component of D, and a perfect matching of C. Only selecting h and g
together could spoil this construction.

Neither edge can be internal to D by [041g §3](041g-one-exceptional-edge.md).
That result lets us omit such an edge. Edges between A and C or
inside A are never needed. If both go from D to A, at least one is
absent from the independent representatives. Forbid that edge in
the matching extension, possible by strict Hall expansion.

If h lies inside C and g goes from D to A, every independent
choice of representatives must include g. Otherwise forbid g
in the extension. By parity, the bases of D alone already require
g = 1, hence h = 0. Indeed every selected internal edge of a
component covers two of its vertices. The same argument applies
with h,g interchanged.

For h = 0 we can apply the exposed-set criterion of
[041b §1](041b-one-exceptional-ray.md) in K−h. All surviving shared
edges have only ordinary mate constraints now, since the sole extra
pair involving shared rays is inactive. A failure persists on just
the exposed bases of K−h with h forbidden. If h is internal to C,
no vertex of A is exposed in K−h. As in 041g §4, the maximum size
there is

    Σ_F (|F|−1)/2 + |A| + ν(C−h),

summing over the components F of D, with ν denoting matching
number. Equality requires every vertex of A matched.

In the case h inside C and g from D to A, deleting any vertex of
A therefore preserves impossibility with h = 0. It also preserves
impossibility with h = 1 by D alone. This contradicts minimality.
When deleting bases one may always keep the rays and orthogonalities
as unused rays can be set to zero.

Thus both h and g are internal to C, and both are mandatory in
every perfect matching of C. Applying the same argument to h = 0
and g = 0, which between them exhaust all possibilities, shows that
A is empty. Furthermore **every vertex of C is exposed in C−h or
C−g**. The components of D and C now have disjoint ray sets.
There can be no unrelated component in C, since it would still have
a perfect matching in both deletions.

## 2. Two components of C

If h and g are in different components, write C(h) and C(g) for these
components respectively, naming the one with fewer rays C(h).
Every vertex of C(h) is exposed in C(h)−h. Hence C(h)−h consists of
two odd factor-critical components by 041b §1, since its deficiency
is two. The two pieces are joined by h in C(h). The same holds on
the g side.

By [041g §1](041g-one-exceptional-edge.md) and the overlap of a
single ray h, the pieces on the h side have orders (1,1), (1,5)
or (1,7), costing at least 5, 12 or 15 rays respectively. We set
h = 0 and use a perfect matching of the g side. It remains to
make independent boundary choices on the two h pieces and on D,
avoiding h.

We use the short-list table of [041f §1](041f-two-exceptional-edges.md).
It continues to apply to two bases with a **common forbidden slot**
h. Formally split h into two deleted slots. The graph of required
perpendicularities stays square-free. Any new square after splitting
would use both copies as opposite vertices with common neighbours,
but the two copies have disjoint neighbours. The interval check
in 041f allows the same direction at the two nonadjacent copies.
All candidate choices themselves are still distinct.

* If one h piece is nontrivial, at most six rays remain in D,
  so it consists of at most two singletons. The nontrivial
  piece has at least four boundary options besides h. Apply
  233/F2 with the two mates of h on the singleton side.
* Suppose both h pieces are singletons. At most 20 rays remain
  in D. With just singletons in D there are at most six.
  Prescribe one mate of h and use [025b](../cap-cover/025b-seven-cannot-cover.md)
  on the other base of h and all these singletons.
* With one nontrivial component F in D, at orders 5,7,9,11 the
  maximum numbers of other singletons in D are respectively
  3,2,1,0. Use the rows 22333/P5, 2233/A5, 223/F3 and 223/F3.
  For order seven some two among five boundary choices are
  adjacent by 041g §1, and give the pair needed for A5.
  At order 13 or greater the ray count leaves only order 13,
  one boundary ray and no other singletons in D. Choose this
  boundary ray. It hits at most one of the four mates of h in
  total, since any two have h as their common perpendicular.
  Across the two bases of h the mates are never perpendicular,
  since their perpendicular within the plane is already in
  the same base.
* With two nontrivial components they must both be five-cycles
  and there are no other singletons in D. Of the four possible
  pairs of mates of h, one from each base, at most one can leave
  just one option in the first cycle. Indeed each mate hits at
  most two positions, and no position is hit by two mates.
  Leaving only one position requires two mates with two hits
  each, and a third such mate is impossible. The same holds
  for the other cycle. Choose a pair leaving at least two
  options in each cycle. Some cross pair of these options works
  by the four-cycle exclusion.

## 3. Connected C and open pairs of bases

Write v for the order of C and e for its edge count. Its ray cost
is r = 3v−e ≥ 3v/2. The two endpoint sets of h and g are at
distance at least three. They cannot overlap, and an edge between
them would be their common perpendicular, putting both in the
same base. A path of length two would make a square of rays with
the perpendicular pair h,g. Thus 6 ≤ v ≤ 20, and v is even.

A leaf of C must be an endpoint of h or g. If its unique shared
ray w were ordinary, delete the neighbouring base and take a
colouring by minimality. If that base is unhit, switch the leaf
from its selected private ray to w. The only possible conflicts of
w are its mates in those two bases, so this gives a colouring.
Hence there are at most two leaves, at most one on each of h,g.

**Two leaves.** Suppose each of h,g has a leaf and deleting the
two leaves leaves a perfect matching. Use this matching, with a
private choice at each leaf. We have r ≥ 13. At v = 6 there is
no cycle since only four non-leaves remain. For v ≥ 8 the two
leaves give e ≤ 3v/2−2. So D costs at most 17 rays.

* With only singletons in D there are at most five. Prescribe
  the common perpendicular of h,g and apply 025b to these bases
  and the two leaf bases. Neither h nor g can be selected.
* Otherwise there is only one nontrivial component in D and its
  order is 5, 7 or 9. There are at most 2, 1 or 0 additional
  singleton bases respectively. Use 041f §1, rows 2233/A5,
  223/F3 or 223/F3 with the two choices at each leaf.

**Other cases.** Call a pair of different bases in C open if
removing them permits a perfect matching omitting at least one
of h,g. Each open pair gives a set of candidate pairs of private
rays, one per base. Selecting such a pair together with independent
representatives of D suffices, provided the combined selection is
pairwise nonorthogonal. The matching of the remaining vertices of
C cannot introduce any further conflict, and every internal matching
edge of D is ordinary.

At most one of the candidate pairs from the same open pair is
perpendicular. In fact none are perpendicular when the two bases
are at distance one or two. At distance one their private rays
already have their shared ray as common perpendicular and cannot
be each other's mates. At distance two use the square exclusion.
Nor can private rays in an h base and a g base be perpendicular
since they would form a square with h,g.

Count the guaranteed compatible pairs by these rules. If the
remaining budget 30−r is below six, one such pair suffices as D
has at most one singleton. If the budget is below nine, three pairs
suffice as D has at most two singletons. Indeed two singletons
can fail only when both are forced to their mutual prohibition.
Their other two slots must be hit in a bijection by the chosen
pair. The two bijections give at most two possible unordered pairs
by uniqueness of the common perpendicular.

## 4. Checking the connected case

The checker [shared_pair.cpp](shared_pair.cpp) takes connected
simple graphs of order v, maximum degree three, girth at least five
and e ≥ 3v−30 from nauty geng. For each graph it finds one perfect
matching if possible. Each mandatory edge must occur in that
matching and can be tested by deleting the edge. For each unordered
pair of mandatory edges check distance, leaves and exposure as
above. After deleting h the deficiency is exactly two, so exposure
is tested by deleting pairs of vertices and looking for perfect
matchings. The same applies to g.

Apply the two-leaf and compatible-pair tests of §3. In the 95
remaining cases, put a ray on each edge and fill each vertex out to
a triple with new private slots. Include the perpendicularity of h
and g. Use the [squared-cosine interval check](../squared_intervals.hpp)
of [028](../active-rays/028-fifteen-active-rays.md) at depth one
on this graph. Eight cases are excluded. The code checks that the
remaining budget is now at most 14 rays.

Consequently D is either a set of singletons, or one five-cycle,
seven-cycle or graph with three paths of lengths 2,3,3 together
with singletons. This uses the order-seven classification of 041f §2.
For each of those four cases within budget, fill the remaining
space with as many singletons as fit. Additional disjoint bases
can always be adjoined, since a solution after adjoining them
gives independent representatives for the original components.

**Up to three singletons.** Use every candidate pair together
with every choice of representatives of D as a proposed selection.
If no solution is possible, each proposed selection must contain
a perpendicular pair. In a partial graph choose an unblocked
selection with the fewest possible additional pairs. A three-edge
walk between two distinct nonadjacent rays rules out a pair by the
square exclusion. Try every possible first pair, excluding earlier
pairs in the later branches. A selection with no possible pair ends
that branch. No branch blocks all proposals.

**Four singletons.** In this case D has no other components.
Enumerate which candidate pairs in C are perpendicular, rejecting
squares. A candidate pair still compatible must be blocked by
every independent transversal of the four singleton bases. Between
each two singleton bases specify no contact or one contact. Within
a base number the slots in order of first use. Reject squares and
list all independent transversals, at most 81.

For each private ray appearing in any compatible pair, record
its hits on the four singletons as a mask. At most one slot per
base is hit. Two hit slots cannot already have a common neighbour
in the singleton graph. Two masks share at most one hit and none
if their rays already have a common neighbour. If their rays are
perpendicular, their respective hits cannot be perpendicular to
each other. These are all square exclusions.

For each mask store the transversals it misses. Compatible partners
must use masks with disjoint sets of missed transversals. Only
patterns with some possible mask pair need be tested, since the
code checks that there is at least one compatible pair. Assign
masks in turn, checking all these conditions with previous assignments.
The 1,200 surviving assignments are excluded by the interval test
at depth one. Only the required contacts are passed to that test.
Additional contacts in a realization would preserve all those
requirements.

## 5. Reproduction

Run in Bash with nauty geng and a C++17 compiler supporting 128-bit
integers. The enumeration depends on geng covering the specified
graph classes. The checker exits with an error on an unresolved case.

```sh
set -eo pipefail
g++ -std=c++17 -O3 shared_pair.cpp -o /tmp/ks-shared-pair
for v in 6 8 10 12 14 16 18 20
do
    lo=$((3*v-30))
    if ((lo < v-1))
    then
        lo=$((v-1))
    fi
    geng -qctfd1D3 "$v" "$lo:$((3*v/2))" | /tmp/ks-shared-pair
done
```

Columns are v, input graphs, tested edge pairs passing distance
and leaves, those also passing exposure, two-leaf conclusions,
compatible-pair conclusions, remaining cases, initial interval
exclusions, small remainder lists, search nodes for these lists,
four-singleton lists and final interval tests.

```
 6      6      1      1     1     0  0 0  0       0 0    0
 8     29      6      6     3     0  3 0  9    2904 3    0
10    201     58     56    22     0 34 0 63 2856461 5 1200
12   1887    679    631   251   333 47 1 46 2541311 0    0
14  23093   9526   8737  3568  5168  1 1  0       0 0    0
16 289717 146975 134692 56578 78109  5 1  4      18 0    0
18 797391  92753  92069 41231 50833  5 5  0       0 0    0
20   5783      0      0     0     0  0 0  0       0 0    0
```

Graph labelling can affect the search order and node count.
