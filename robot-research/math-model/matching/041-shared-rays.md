# When all shared rays have degree four

Take distinct real rays in dimension three. Require at most one 1 per
orthogonal pair, and exactly one per base in a specified list of distinct
orthogonal triples. Call a ray **shared** if it occurs in at least two
listed bases. Its degree counts all other rays perpendicular to it.

**Theorem.** On at most 31 rays, if every shared ray has degree four,
a colouring exists. There is no restriction on the degrees of the
other rays or on the number of bases.

Thus in a KS system of this size some ray belongs to at least three
bases, or belongs to exactly two and has an additional perpendicular
neighbour. In particular **some shared ray has degree at least five**.
The conclusion works with just the bases of any uncolourable sublist.

The idea is to reduce many bases to one choice. In the graph of bases
a matching covers pairs of bases for free. Only certain odd components
need a choice on their boundary. Most of the time the whole problem
then fits inside either the [ten-base theorem](../frame-average/036-ten-bases-always-colour.md)
or the [seven-base cap theorem](../cap-cover/025b-seven-cannot-cover.md).
The remaining cases need no angular estimates.

## 1. The graph and a matching lemma

Two distinct rays have a unique common perpendicular ray. In particular,
the orthogonality graph has no four-cycle, even with chords. Two distinct
bases share at most one ray. If a ray occurs in two, its four neighbours
there are distinct. Hence under the hypothesis **every shared ray occurs
exactly twice** and its only neighbours are its mates in those two bases.

Form the graph H with one vertex per base and one edge per shared ray.
This is a simple graph of maximum degree three and girth at least five.
In a triangle its three edge rays would form a base, so the three
vertices would be the same base. A four-cycle would give a four-cycle
of distinct rays.

Here is the matching decomposition we need, with a proof so the
reduction can be used without a structure theorem for matchings.

In any finite graph H write o(G) for the number of odd components of
a graph G. Take S maximising

    o(H − S) − |S|,

breaking ties by taking the largest possible size of S. Then

1. every component D of H − S is odd and **factor-critical**, meaning
   that deleting any single vertex of D leaves a perfect matching,
2. one can match all vertices of S to distinct adjacent components D,
   using edges of H,
3. in doing so one can keep covered all the components covered by
   any given partial matching between S and the components. The
   particular edges may change.

For a proof, also prove by induction on the graph order that maximum
value zero gives a perfect matching. The empty graph is immediate.
If a component were even, moving one of its vertices into S would
gain at least one odd component, contrary to the tie rule. Fix d in
an odd component D and any subset Y of D − d. Enlarging S by d and Y
strictly decreases the displayed value. Thus

    o(D − d − Y) − 2 − |Y| < 0.

The number on the left is even, so o(D − d − Y) ≤ |Y|. This holds
for every Y. The maximum for D − d is zero, giving a perfect matching
by induction.

For every subset W of S at least |W| components touch W. Otherwise
removing W from S would lose fewer than |W| odd components and increase
the displayed value. Start with the partial matching in assertion 3.
From an uncovered vertex of S follow alternating paths, taking unused
edges to components and matched edges back. If no uncovered component
is reached, the reached vertices of S have fewer neighbours than their
number, just ruled out. Flipping the path to an uncovered component
increases the matching and keeps all previously covered components
covered. This proves 2 and 3. If the maximum is zero the numbers of
vertices in S and components agree, so combining these edges with
the perfect matchings after one deletion in each D proves the
induction claim.

## 2. One ray per odd component

A boundary ray of D occurs in exactly one base of D. It may be private
or shared with a base in S. Different components use disjoint sets of
rays, since a shared ray between them would join them.

**Reduction.** A colouring exists exactly when we can choose one
boundary ray in each D with no two choices perpendicular.

In a colouring, each selected internal edge ray covers two bases
of D. Since D is odd at least one selected ray must be on its
boundary. This proves necessity.

Conversely, given such choices, the chosen rays shared with S form
a partial matching of components to S. Indeed, two chosen rays in one
base of S would be perpendicular. Use assertion 3 to cover all of S.
For a matched D choose the shared ray of its new matching edge in
place of the old choice. Each unmatched D keeps its original choice,
which is private. In each D remove the base just covered and use the
internal edge rays of a perfect matching of the rest.

Every base is now covered once. A selected shared ray has no neighbours
outside its two covered bases. All selected private rays were among
the original independent choices. Set all other rays to zero.

## 3. Cost in rays

A singleton D has three boundary rays, its base. A larger D has
minimum internal degree two, since deleting the neighbour of a leaf
would leave an isolated vertex. Put d = |D| and let q be the number of
degree-two vertices. Then q is also the number of boundary rays.
It is positive and odd, since 3d − q is twice the internal edge count.
The total number of distinct rays used in D is

    (3d + q)/2.

Girth at least five gives d ≥ 5 and

    9d − 5q = Σ deg² ≤ d(d − 1).

Indeed the endpoints of paths of length one or two from any vertex
are all distinct. We have the following lower bounds.

| d | q | rays |
|---:|---:|---:|
| 5 | 5 | 10 |
| 7 | 5 | 13 |
| 9 | 3 | 15 |
| ≥ 11 | 1 | 17 |

A five-vertex component is a five-cycle. An exterior ray can be
perpendicular to **at most two** of its boundary rays. At adjacent
vertices the boundary rays already have the internal edge ray as
their unique common perpendicular. Thus the hits are an independent
set on a five-cycle. An exterior ray can hit at most one ray of a
singleton base. Two disjoint singleton bases have at most one
perpendicular pair between them, since two such pairs would give
a four-cycle.

## 4. Fitting the components into 31 rays

If there are only singletons, at most ten remain. Apply 036 to their
bases to obtain the independent choices in section 2.

Whenever all components except one use at most seven bases in total,
fix any boundary choice in the exceptional component. By 025b there
is a colouring of the remaining bases with the fixed ray assigned
one. Each of the remaining odd components then has a selected
boundary ray. This covers in particular the case of just one
nonsingleton, since it costs at least ten rays.

Three nonsingletons must be three five-cycles with no singletons.
Choose from their boundaries in turn. At the last step at least
5 − 2 − 2 = 1 choice survives. Four nonsingletons cannot fit.

Suppose two nonsingletons have orders d ≤ e and there are s
singletons. We need only consider d + s ≥ 8. Adding the ray costs
in the table and 3s leaves exactly

    (d,e,s) = (5,5,3), (7,7,1), (7,9,1), (9,9,0).

In the last three cases each nonsingleton has at least three
boundary rays. If there is a singleton, choose one of its rays
leaving at least two options on each boundary. For a boundary of
size q ≥ 3 each option conflicts with at most one singleton ray,
so at most one singleton ray can remove q − 1 or more options.
After this choice, two sets of at least two rays cannot have
every cross pair perpendicular, by the four-cycle exclusion.

## 5. Two five-cycles and three singleton bases

Call the two boundaries P and Q. At least 25 − 10 = 15 ordered
pairs (p,q) in P × Q are nonorthogonal. In each singleton base
delete the rays perpendicular to p or q. The surviving list is
nonempty. We bound how many pairs fail to give independent choices
from the three lists.

For the purpose of this bound put one forbidden pair between each
two singleton bases. Use their actual perpendicular pair if present,
and otherwise add any one artificial prohibition. A solution to this
stronger problem suffices. Say a base is forced to x if its list
is exactly {x}.

* At most eight pairs (p,q) can force a specified x. The two other
  rays of that base must be hit one by p and the other by q. For each
  of the two assignments there are at most two choices on each
  five-cycle.
* At most **two** pairs (p,q) can force specified values in two
  specified bases. The two deleted rays of the first must be paired
  bijectively to the two deleted rays of the second, according to
  which blocker hits them. For each of the two bijections the two
  common perpendiculars are uniquely determined. Since P and Q
  are disjoint, there is at most one way of using those rays as
  (p,q).

Call a pair directly bad if a forbidden pair is forced at both ends.
There are at most 3 · 2 = 6 directly bad pairs. Two lists connected
by just one prohibition can always be solved unless that prohibition
is forced at both ends.

If some singleton uses the same ray x for both its prohibitions,
choose a surviving alternative there and then solve the other two
lists. Failure therefore requires a directly bad pair or a pair
forcing x. There are at most 6 + 8 = 14.

Otherwise at each singleton the two prohibitions use different rays.
Label the three bases cyclically and write their rays as L, R and N
so that the three prohibitions are R at a base together with L at
the next base. If some N survives, choose it and solve the other
two lists unless directly bad. If no N survives, taking all L or
all R works unless one base is forced to L and another to R.
Directly bad pairs also have this form. There are at most 6 · 2 = 12
such pairs.

In either case fewer than 15 pairs fail. This completes the proof.

## Use in a partial search

With a fixed uncolourable list of bases on at most 31 rays, if no ray
has multiplicity above two, at least one additional perpendicular
pair must touch a shared ray. In a search where the list may still
grow, apply this test only if those listed bases must themselves
already preclude a colouring. The matching reduction in section 2
has no size bound.
