# Two zeros on twenty-one rays with nine bases

**Theorem, computer-assisted.** On at most 21 distinct real
rays in dimension three with nine geometric bases, any two
rays can be given zero simultaneously while meeting all
bases and respecting all perpendicular pairs.

This improves the ray count for a two-target predecessor
union at equality in [056bh](056bh-cubic-arrows.md) to
**at least 22 residual rays**. Indeed in that application
each deleted basis loses a private source. The nine remaining
bases are precisely the geometric ones on their union.
At T = 12 and n = 29, three such deleted bases therefore
lose at most seven distinct rays. In particular at least
two of their nine incidences must be saved by repetitions
or by shared rays remaining in the nine bases.

At T = 12 a triangle of two-basis predecessor sets can
involve **at most one loose basis** at n = 29, at most
two at n = 30. Here a loose basis has only private slots.
In a triangle the three bases are pairwise disjoint. Indeed
056bh §2 gives two direct arrows into a common target for
each pair. Any intersection would give their distinct sources
a second common perpendicular. Each basis already uses two
private sources. Thus all savings must come from the three
remaining slots, each in a different basis.

For the proof assume two rays x,y cannot both be given zero.
By [056bi](056bi-two-zero-cost.md) fewer than eleven bases
require at least 21 rays. We treat nine bases and 21 rays here.

## 1. Nineteen variables and two groups

Every ray occurs in a base. Otherwise delete it and use 056bi,
or [037b](../prescribed/037b-forced-one.md) if it is itself a
terminal. The common perpendicular v of x,y is absent. Indeed
it could be selected on the other eight bases by
[027c](../zero-arcs/027c-nine-required.md), meeting any bases
through it.

Proceed as in [051f](../connectivity/051f-two-zero-equality.md).
Set x,y zero and keep all nineteen other rays as variables.
If a base contains a terminal its other two slots form a
pair context, otherwise it gives a variable triangle. Let k be
the number of pair contexts. The pairs are disjoint, and their
planes contain v. Each is assigned to the group x or y according
to its missing terminal.

All nine contexts are necessary, since selecting v meets any
eight and permits the two prescribed zeros. In particular every
variable is necessary. Retain all within-context pairs and
thin other perpendicularities between variables to an
inclusion-minimal set still forbidding a transversal. The
variable and context requirements just proved persist by
restriction.

## 2. Directed degrees when some variables are horizontal

Call a perpendicular pair of variables a contact if retained
and occurring across two disjoint original bases. Let m count
distinct contacts. At a particular slot a of a base F, count
a directed blocker for each retained perpendicular neighbour
in some base disjoint from F. Every slot has a directed
blocker. Indeed, meet the other eight with x,y zero. If F is
missed and a has no blocker, select a and erase conflicting
selections. Every erased selection belongs only to bases through
a by the common-perpendicular argument of
[056ac §1](056ac-directed-contacts.md). Call a pair context
**low** if it has an endpoint with just one directed blocker.

Use [056ae §1](056ae-blockers-on-both-sides.md). For one
or two low pairs respectively, m must be at least the entries

| k | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|
| One | 19 | 17 | 15 | 13 | 11 |
| Two | 30 | 29 | 27 | 25 | 23 |

Three low pairs are impossible for any k. Indeed their
lower bound in 056ae exceeds even the upper bound there.
Here pairs in the same group already share a terminal,
so the upper bound applies directly. At most ⌊k²/4⌋ of
their mutual base pairs can supply contacts.

There is one point to check in applying 056ae. A variable
z perpendicular to v remains available, since only x,y are
prescribed zero. Use v as the pole of the angular argument,
without selecting it. Orient any such z arbitrarily and use
its actual height zero, possibly with positive arc width
in the row of activation index zero. For perpendicular
variables, a zero height makes the projected separation
exactly π/2. All unmodified hit and overlap estimates apply
on the closed domains including this case, as in
[027b](../zero-arcs/027b-eight-contexts.md). No projection
vanishes because v is absent.

The repaired pair endpoints have positive height, since their
planes contain v and neither endpoint is v. Every blocker of
such an endpoint has positive height too. Otherwise it would
be its unique common perpendicular with v, one of x,y. Thus
the repairs in 056ae use exactly the same strict angle
conditions as before. The winner argument need only meet
each context using variables, so it allows the extra
zero-height variables. This proves the stated application.

Within either group the neighbourhoods of all its endpoints
in the variable graph are disjoint, as in 056bi. A pair
contributes at least four neighbours and a pair which is
not low contributes at least six. Four pairs in one group
would therefore require at least 4+4+6+6 = 20 variables.
**Each terminal occurs at most three times**, leaving
2 ≤ k ≤ 6.

## 3. A budget and the finite test

Write r for the multiplicity in the nine bases. At slot a
in F the directed degree is the number of retained extra
neighbours plus the number of mates outside F with r ≥ 2.
Here a mate is another variable in a common base. Indeed an
extra pair represents r(a)r(b) pairs of disjoint bases,
since an intersection would complete a triangle. Two mates
represent (r(a)−1)(r(b)−1) such pairs by taking their
occurrences outside their common basis. These additional
occurrences cannot intersect by uniqueness of the common
perpendicular.

Among the 36 pairs of bases first subtract Σ binomial(r,2)
over all rays, including x,y. For each pair of variable mates
with both multiplicities at least two subtract

    (r(a)−1)(r(b)−1) − 1.

For every retained extra pair subtract

    (r(a)−1) + (r(b)−1) + (r(a)−1)(r(b)−1).

The result bounds m above. Each contact costs one pair of
bases plus the displayed surcharge, and different contacts
cannot claim the same pair of bases. If a slot lacks a
directed blocker, one may already reserve its incidence
cost r(a)−1 for a future extra.

The [driver](nine_cost.py) uses the context search of
[028b](../active-audit/028b-context-search-and-rigidity.md)
with nineteen variables, k fixed pair contexts and 9−k
variable triangles. Discard partial graphs violating the
two-group capacity test of [056bi](056bi-two-zero-cost.md).
If the remaining triples cannot cover all isolated variables
there is no completion. For each bare graph take every
allowed assignment of the pairs to the two groups up to
swapping the groups.

The [additional tests](nine_cost.hpp) impose the following
conditions during the search for extra pairs.

* Each variable can have at most one neighbour in each
  group of pair endpoints. Delete all extra options violating
  this, including after each addition.
* Use the upper bound on m to bound the number of low pairs.
  Count as unavoidably low any pair with an endpoint unable
  to reach two directed blockers even using every remaining
  option. If the bound is exhausted the other pairs need two
  at both endpoints. Otherwise require at least one at every
  slot.
* Sum the required final degrees at the endpoints of each
  group. A total of nineteen leaves no room for extra
  incidences beyond these lower bounds. Use any outstanding
  incidence requirement as an additional branching row.
  Retain the original minimality checks on the transversal
  rows alone.

The original symmetry test can still compare permutations
of the bare graph without the terminal groups. Take the
lexicographically maximal extra edge list over all images
of a complete solution including its group assignment. The
image of the grouping is among the partitions tried, up
to swapping the terminals. No symmetry check can reject
that image of the edge list.

At a complete obstruction attach x,y and their common
perpendicular v with the required contacts. Use the complete
adjacency key of 056bi, marking v by a loop in the key only.
Apply [squared_intervals.hpp](../squared_intervals.hpp)
at depth one and [056bc](056bc-active-supports.md) at depth
twelve. The latter computes supports using all variables
as above. Its inequalities remain necessary if some are
perpendicular to v, since each genuine selection with v at one
would still supply a selection among the variables. If the
omitted variable has height zero the complementary
prescription in 056bc is v itself, for which 027c applies.

## 4. Reproduction

From this directory use Python with assertions and C++20.

    python3 -B nine_cost.py

Individual pair counts can also be supplied as arguments.
The final column counts tests after graph keying. None
survives the two interval bounds.

| k | Bare graphs | Search nodes | Covers | After minimality | Interval tests |
|---:|---:|---:|---:|---:|---:|
| 2 | 1,097 | 54,040,043 | 423,233 | 423,202 | 135,270 |
| 3 | 377 | 238,772,443 | 2,821,886 | 2,819,728 | 824,642 |
| 4 | 104 | 182,200,787 | 1,316,211 | 1,297,063 | 327,550 |
| 5 | 27 | 96,228,818 | 158,581 | 158,206 | 25,083 |
| 6 | 8 | 9,782,489 | 939 | 939 | 120 |
