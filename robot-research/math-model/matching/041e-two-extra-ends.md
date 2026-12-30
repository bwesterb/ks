# At least two extra ends on shared rays in a flat list

**Theorem.** Take an uncolourable list of distinct orthogonal triples
on at most 30 distinct real rays in dimension three. Require at most
one 1 per perpendicular pair and exactly one in each listed triple.
Suppose every ray occurs once or twice in the list. Write M for the
sum, over rays occurring twice, of their numbers of perpendicular
neighbours outside their two listed bases. Then **M ≥ 2**.

This strengthens the bound in [041](041-shared-rays.md) for flat
lists. It applies also when the listed triples omit some geometric
triples. A pair of shared rays perpendicular outside their listed
bases would already contribute two ends.

The proof uses the matching and seven-base arguments of 041.
The new step is that an edge of a nontrivial odd component can
always be avoided at the cost of specifying one boundary choice.
In one case involving a five-cycle we use a small finite check of
prohibitions on four three-element sets. There is no enumeration
of ray graphs or test of embeddability.

## 1. The exceptional edge

Assume M ≤ 1 and pass to an inclusion-minimal uncolourable list.
Keep the rays it uses and all their perpendicular pairs. Any ray
still shared retains both its bases, so M cannot increase.
By 041 we have M = 1. Thus exactly one shared ray h has a neighbour
x outside its two bases, and x is private. All other shared rays
are ordinary, with only their four mates as neighbours.

Use the graph K on bases with one edge for **every** shared ray,
including h. It is simple, subcubic and of girth at least five.
Take the decomposition proved in
[041b §1](041b-one-exceptional-ray.md). We recall its properties.

* The exposed vertices D, those that can be left unmatched by
  some maximum matching, induce odd factor-critical components.
  Deleting any one vertex from such a component leaves a perfect
  matching.
* A consists of the outside neighbours of D. Every nonempty subset
  of A touches strictly more components of D than its size.
  The remainder C has a perfect matching and no edges to D.
* A matching from A to distinct components of D can be enlarged to
  cover A while retaining all the previously matched components.
  The same holds after forbidding one edge between A and D, or
  after excluding one component of D, by the strict inequality.
  The claim concerns a partial matching still available after
  the restriction. Use the alternating path proof of §1 of 041.

For each component of D choose one boundary ray, occurring in
exactly one base of that component. Require these choices to be
pairwise nonorthogonal. Such choices exist by the ray counts and
independent-choice proof of §§3–5 of 041. That part of the proof
uses only the component shapes, disjointness of their ray sets,
actual perpendicularities and
[025b](../cap-cover/025b-seven-cannot-cover.md) and
[036](../frame-average/036-ten-bases-always-colour.md). In
particular it permits the extra contact at h.

As in §2 of 041 the shared choices give a partial matching to A.
Extend the matching to cover A. In a matched component use the
newly matched boundary ray in place of its original choice.
Unmatched components retain their choices, now all private.
Complete internally by perfect matchings after one deletion,
and in C by a perfect matching. The only possible remaining
conflict is h together with x. No new private ray has been added.

One specified component may keep its original boundary choice.
If private, exclude that component from the matching to A. If
shared, keep the corresponding edge fixed, removing its two ends
from the matching problem. In each case strict expansion still
gives Hall's condition. This observation allows a prescribed
internal matching in that component.

It follows that x must be a boundary ray at D. Moreover h must be
internal to a component of D or internal to C. Indeed no other
edges except those between A and D are used by the construction.
For h between A and D, if x is initially chosen then h cannot be
among the initial choices. Forbid that edge in the extension. If
x was absent initially, there is nothing to check.

## 2. Avoiding an edge inside a factor-critical component

**Lemma.** Let F be a nontrivial connected factor-critical graph
of maximum degree three. Given any edge h, there is a vertex of
degree two that may be exposed by a matching covering the other
vertices and avoiding h.

The minimum degree is at least two by deleting the neighbour of
any leaf. There is no bridge, since if one side of a bridge is
odd, deleting the endpoint on the even side leaves that odd side
with no possible matching. The number of degree-two vertices is
odd. Add a vertex z adjacent to all of them, and delete h. We
verify the perfect matching criterion proved in §1 of 041. For
each vertex set S the number o of odd components after removing S
must be at most |S|.

If z is in S, put T = S without z. For T nonempty, removing T
from F leaves at most |T|−1 odd components. Indeed after deleting
one member of T there is a perfect matching. Removing h can add
at most two odd components, giving the desired bound. For T empty
use that h is no bridge.

Otherwise, each odd component away from z consists of original
degree-three vertices. Its edge cut in F has odd size and at least
three edges. At most two incidences in these cuts are lost on
deleting h. All remaining cut edges go into S. Hence

    3(o−1)−2 ≤ 3|S|.

The two numbers o and |S| have the same parity since the augmented
graph has even order. Thus o ≤ |S|. Take a perfect matching and
drop the edge at z to prove the lemma.

In an odd component of D every degree-two vertex in the component
has a boundary ray. Call such a choice safe for h if a matching
as in the lemma is possible there. A degree-two endpoint of h
is always safe. On a five-cycle exactly three choices are safe
by inspection of the path left after a deletion.

## 3. Component sizes and short lists

Use the following lower bounds from §3 of 041, with d the number
of bases and q the number of boundary rays.

| d | q at least | Total rays at least |
|---:|---:|---:|
| 1 | 3 | 3 |
| 5 | 5 | 10 |
| 7 | 5 | 13 |
| 9 | 3 | 15 |
| ≥ 11 | 1 | 17 |

An exterior ray hits, meaning is perpendicular to, at most one
slot of a singleton. On a nontrivial component its boundary hits
lie at pairwise nonadjacent vertices, since two adjacent vertices
already share the unique common perpendicular of their boundary
rays. Thus at most (d−1)/2 boundary hits are possible. Indeed in
a factor-critical graph an independent set has size at most
(d−1)/2 by taking a perfect matching after deleting a vertex
outside the set. We repeatedly use also that at most one pair
of slots between two disjoint bases is perpendicular.

Here are two useful facts for distinct disjoint sets of choices
P,Q that are also disjoint from the singleton bases under
consideration. After choosing p,q delete singleton slots hit by
either of them. Every singleton still has at least one slot.
For counting bounds we may insert one artificial prohibition
between two singleton bases with no contact.

1. At most two pairs (p,q) can force designated choices at two
   designated singleton bases. The other slots of the two bases
   must be paired bijectively according to which blocker hits
   them. For each of the two bijections the blockers are determined
   by the unique common perpendicular. Since P and Q are disjoint,
   their roles are also determined. Thus with just two singleton
   bases at most two pairs (p,q) can prevent a solution.
2. With three singleton bases, if two lists have size at least two
   then failure requires the third base to be forced to a value
   used in **both** its prohibitions. Indeed three lists of size at
   least two always work by a union bound after keeping two choices
   each. If the third base is forced, its value must leave both
   other bases forced to their mutual prohibition. In particular
   every forced value used in this argument is determined by the
   prohibitions.

## 4. When h is inside D

Let F be its component. We can retain a safe boundary choice
of F when completing the matching. If there are at most seven
bases in all other components of D combined, prescribe this choice
and apply 025b to those bases. Each odd component then has a
selected boundary ray by parity, giving the required choices.
This covers the case of one nontrivial component. Three nontrivial
components must be three five-cycles with no singletons. After the
safe choice the next two can be covered greedily, since each
previous choice hits at most two boundary slots.

Suppose there are two nontrivial components F and J, with s
singletons. The table gives s ≤ 3.

* If J has order five and s ≤ 2, fix a safe choice in F. At least
  three options in J survive, enough by fact 1 of §3.
* If F has order five, use its three safe choices. Each option
  in J is compatible with at least one of them. This suffices
  for s ≤ 1. When s = 2, J has at least five options by the ray
  count, so fact 1 suffices again.
* If neither has order five and s = 1, both have order seven.
  Fix a safe choice in F. At least two options in J survive,
  and the singleton can then be covered.
* Suppose neither has order five and s = 0. If both have at
  least three options, discard x. Two sets of at least two
  surviving options cannot have all cross pairs perpendicular
  by the four-cycle exclusion. If one component has just one
  option, the other has order seven. For J of order seven, a
  safe choice in F still leaves at least two options there.
  For F of order seven, we can discard x unless it is the sole
  option of J, since any exterior ray hits at most three of at
  least five options on F. In that last case h has a degree-two
  endpoint in F. Otherwise its two degree-three endpoints would
  have four different other neighbours, all degree two and with
  no edges among them by the girth. They cannot all reach the
  one remaining vertex. Expose the degree-two endpoint. Its
  boundary ray is compatible with x, since x is perpendicular
  to h but outside the two bases of h.

The case s = 3 requires two five-cycles. Write P,Q for the
boundaries of F,J. If x belongs to a cycle, at least 15 pairs
(p,q) are nonorthogonal. At most two of these would use both h
and x when x belongs to J, since only two choices in F require h.
When x belongs to F there is no such pair. Indeed a vertex whose
deletion requires h on a five-cycle is adjacent to an endpoint
of h. Its boundary ray cannot be perpendicular to h, since their
common perpendicular is the intervening edge ray and the base at
that endpoint already completes the edge ray and h.

At most twelve of the pairs fail on the singleton lists. For
clarity, if at some singleton both prohibitions use the same
slot, failure requires either that slot forced, or the opposite
prohibition forced at both ends. The former occurs for at most
2·2·2 = 8 pairs, by assigning its two missing slots to the two
cycles. The latter occurs for at most two pairs by fact 1. If all
three singletons use distinct slots for their two prohibitions,
use the cyclic L,R,N argument of §5 of 041. Failure requires two
bases forced in opposite orientations, in at most 6·2 cases by
fact 1. This leaves an acceptable pair.

Finally suppose x belongs to a singleton B. Restrict P to the
two safe choices at the endpoints of h. Neither can hit B,
since the contact with B is already h with x. There are at least
six compatible pairs. B cannot be forced. If both prohibitions
at some singleton use the same slot and that singleton is B,
only the opposite forced prohibition can cause failure, for at
most two pairs. If that singleton is elsewhere, its indicated
slot must be forced. Each fixed p allows at most two q doing so.
In the cyclic case only the two bases outside B can be forced
in opposite orientations, giving at most four pairs. This finishes
the case of h inside D.

## 5. When h is inside C

Assume every perfect matching of C needs h. Otherwise 041's
choices already complete the proof. Moreover every independent
choice of boundary rays of D must include x, by §1. Thus the
listed bases of D already forbid x = 0. This last assertion uses
parity in each component and does not require the other bases.
In particular h = 1 is impossible on those constraints alone
when h is also present. The bases of C cost at least five rays
disjoint from those of D, leaving at most 25 rays at D.

We first try to avoid x on D.

* With only singleton components there are at most eight.
  Prescribe an alternative to x in its base and apply 025b
  to the other bases.
* With two nontrivial components and no singleton the orders
  allowed by the table are five and five, five and seven, or
  [five and nine](../../for-math-model/007-two-small-gaps.md).
  Discard x. At least two options remain on each boundary.
  If all cross pairs were perpendicular we would have a four-cycle.
  With a singleton there must be just one, and two five-cycles.
  If x belongs to a five-cycle, fix a different boundary choice
  there and apply 025b to the other six bases. If x belongs
  to the singleton, choose one of its alternatives. Each five-cycle
  has at least three surviving options, so compatible choices
  exist by the same four-cycle argument.
* With one nontrivial component F and s singletons, s ≤ 5.
  If x belongs to F and F has another boundary option, prescribe
  it and apply 025b to the other bases.

Suppose x belongs to one of the s singletons. Write e,f for its
alternatives and Q for the boundary of F. Each q in Q is compatible
with at least one of e,f. This suffices when s ≤ 2. At s = 3
there are at least three boundary options by the ray count, so
fact 1 of §3 handles the other two singletons.

At s = 4, F has order five or seven. Choose e or f so that it
touches at most one of the three remaining bases. At least two
q are compatible with it. For each q at most one remaining
base can be forced. By fact 2 failure requires that base to be
forced to the unique possible slot hitting both other bases.
In each of the other two bases q must then remove the particular
slot left over after excluding the hit from this forced slot
and the slot used in the mutual prohibition. This determines
q uniquely. Therefore not all compatible q can fail.

At s = 5, F is a five-cycle. Section 6 proves the required
choice avoiding x.

### A one-ray boundary

It remains possible that x is the only boundary option of F.
Here F costs at least 17 rays. We will omit h from the matching.

In the graph of §1 replace K by K without the edge h. The criterion
of 041 with h assigned zero applies, with h forbidden as a boundary
choice. Every vertex of C must be exposed in K without h. Otherwise
deleting that base would preserve impossibility with h = 0 by the
exposed-component reduction in §1 of 041b. It would also preserve
impossibility with h = 1 by the bases of D alone, contradicting
minimality.

The maximum matching size in K without h is the sum of

* the maximum internal matching sizes of the components of D,
* the size of A,
* the maximum matching size inside C without h.

This is an upper bound since the remaining edges all touch A.
It is attained by matching A to distinct components of D and
completing internally. Thus exposing a vertex of C requires
exposing it in a maximum matching of C without h. All vertices
there are exposed, and the deficiency is exactly two, since
a perfect matching in C required h. By the decomposition of 041b
there are precisely two odd factor-critical components there.
The edge h joins them.

Together the two components use at most 13 rays. Their ray sets
overlap just at h. Thus they are two singletons or a five-cycle
and a singleton. To complete with h = 0 it suffices to make
independent boundary choices in these two components and in D,
avoiding h. Indeed A can still be matched using D alone, so the
partial matching from any such choices extends as in 041.

For two singletons in C, each supplies two possible mates of h.
The ray x hits none of them, since x is perpendicular to h but
outside its bases. There are at most two singleton components
in D alongside F. After x each has at least two options. A ray
in one of them can block at most one of the four mates, since
the common perpendicular of any two mates is h. With two such
singletons in D, among two choices each at most one combination
has a direct conflict. For each first choice at most one second
choice can complete the blocking of both mates in one base.
This leaves at least 4−1−2 = 1 combination. The surviving mate
choices from the two bases of h cannot conflict, since each has
its unique perpendicular in the plane already in its own base.

For a five-cycle and a singleton in C there are no other
components of D besides F. Select x and either singleton mate
of h. Neither can hit a boundary option at a vertex of the
five-cycle adjacent to the vertex carrying h, by the four-cycle
exclusion. Each can hit at most one of the remaining two options,
which lie at adjacent vertices. Thus a choice is possible.

## 6. Five-cycle with five singletons and one forbidden slot

Here the choices are between e and f, one boundary ray of a
five-cycle, and one slot in each of four other singleton bases.
Use actual contacts between singletons if present. Where missing
add artificial prohibitions so each pair of the four bases
forbids one combination, and each of the four bases loses one
slot when a designated one of e,f is chosen. A solution with
these additional prohibitions suffices.

After interchanging e and f and ordering the bases, the first
k = 0,1,2 bases lose a slot to e and the rest to f. Label the
lost slot 2 in each base. The slots used against the three other
bases form a word in 0,1,2 of length three. Swapping 0 and 1
reduces the number of words to 14. There are just 3·14⁴ rows.

In each row, for e and f separately list the surviving assignments
to the four bases. For each boundary ray of the cycle its hits
on these four bases are a mask with at most one slot per base.
Also record whether it hits e, f or neither. For the row to fail,
this mask must meet every surviving assignment for each of e,f
not hit. For each of the three statuses keep just inclusion-minimal
such masks. Shrinking a mask preserves the following necessary
restrictions, which count the hits on e or f as well.

* Consecutive cycle options have disjoint masks, since their
  unique common perpendicular is the intervening edge ray.
* Any two cycle options have at most one common hit by uniqueness
  of the common perpendicular.

Some cycle option hits neither e nor f, since otherwise the
cycle would alternate between two labels. Put it first. Testing
all five positions leaves no rows satisfying the restrictions.

The entire finite calculation is [five_cycle.cpp](five_cycle.cpp).
The output columns are k, rows and rows with at least one mask
able to go first.

```sh
g++ -std=c++17 -O3 five_cycle.cpp -o /tmp/ks-five
/tmp/ks-five
```

```
0 38416 243
1 38416 7811
2 38416 15009
```

A surviving configuration would cause a nonzero exit. This
finishes the proof of M ≥ 2.
