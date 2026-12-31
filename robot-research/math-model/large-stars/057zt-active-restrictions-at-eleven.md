# Eleven common rays still require larger active contradictions

**Theorem, computer-assisted.** Suppose a finite uncolourable family
of distinct real rays in dimension three has exactly eleven other
rays nonorthogonal to both X and Y, where X,Y are distinct
directions. Call rays active if distinct from X and nonorthogonal
to X. On every set of **at most seventeen active rays** there
is an independent selection meeting all orthogonal triples and
all orthogonal pairs spanning X. The statement also holds at Y.

This extends [057zr](057zr-active-restrictions-at-ten.md) by
one common ray, still at arbitrary order. A potential exception
now has room for an additional active ray outside the small
contradiction, even after allowing arbitrarily many additional
neighbours of Y.

## 1. The old active rays

As in 057zr, X,Y are present and nonorthogonal. Call the eleven
counted rays F. Besides Y and F, all active rays are Y-leaves,
meaning neighbours of Y other than the common perpendicular of
X and Y. Suppose a smallest contradictory active set has size
n ≤ 17. Call its rays old. Use exactly the inputs of 057zr §1
on fifteen through seventeen vertices. Keep all active triples
on the old vertices, and allow missing edges and pair requirements
in the representatives as in that proof.

If Y is absent from the old rays, mark n−11 old Y-leaves. No
two marked vertices have a common old neighbour or belong to an
old triple together. In each remaining case add Y perpendicular
to those leaves and apply the
[squared-cosine test](../squared_intervals.hpp). None survives.

With Y old, enumerate all possible missing old perpendicularities
incident to Y bringing its degree to at least n−12, as in 057zr
with this new bound. The survivors have **ten or eleven old
members of F**. All geometric tests after the input classification
use depth one.

We seek a colouring with X zero and Y one. On an augmented
graph use the four conflict tests of 057zr §3 to certify a choice
of active ones S containing Y. In particular every pair spanning
X missed by S must have its horizontal completion selected,
where horizontal means perpendicular to X. The tests allow all
possible missing perpendicularities among active ones and all
possible pair contexts on the represented active rays. The
remaining horizontal pairs can be completed freely subject to
the forced zeros and ones. All unrepresented Y-leaves receive
zero. We must account for every active context involving a new
vertex and avoiding Y.

## 2. Eleven old members of F

The new vertices are all Y-leaves. The only possible new
contexts avoiding Y are a new leaf with one old member of F
in a pair spanning X, or with two in a triple. Use the same
two geometric tests as in 057zr §3. For each possible context
there is at most one new leaf in that role.

First try to choose S on the old vertices meeting the old
part of every possible new context. When this fails, take
each subset of the possible new contexts and add a formal
active leaf perpendicular to Y for each, with the specified
pair or triple. Run the selection test on that graph. All
these leaf labels are zero since Y is selected. Coincidences
among labels cause no conflict. Every actual pair spanning
X involving one of these leaves and avoiding Y is represented
by its own event. The empty subset uses the old graph alone.

## 3. Ten old members of F

Write z for the remaining member of F. The tests of 057zr §3
exclude every context avoiding Y and involving new Y-leaves
but no z. In fact the graph on the old rays with Y specified
is one of those tested there. A new context avoiding Y and
involving z must therefore be of one of these four forms.

| Event | Context |
|:---|:---|
| A | A triple with z and two old vertices |
| B | A triple with z, an old member of F and a new Y-leaf |
| C | A pair spanning X with z and an old vertex |
| D | A pair spanning X with z and a new Y-leaf |

A triple with two Y-leaves would contain Y. A pair of
Y-leaves cannot span X.

Test each potential A,B,C separately. For A the two old
vertices cannot have a common old neighbour or already be
a required pair. For C the partner cannot already have a
required partner.

Suppose one surviving event A,B or C occurs. Insert z and
the specified context, including the leaf label for B or a
formal horizontal completion for C. Use the selection test
on the augmented graph, with the following additional
requirements.

* Each further A or B compatible with this graph by an
  individual interval test must be hit on z or one of its
  old vertices. A second B is impossible since z has a
  unique possible neighbour in Y⊥, and that leaf and z
  determine the third ray.
* Further C events are covered by the checks of all possible
  pairs on the augmented graph.
* When D remains possible, require z itself selected. D
  cannot accompany C since the partner of z is unique.
  It cannot accompany B either, since the same leaf would
  have to serve both contexts and its completion with z
  in B is active.

Each such augmented graph admits a choice meeting these
requirements.

## 4. A single additional pair

Suppose A,B,C all fail to occur. Take a certified choice
on the old graph with Y one, and give z zero. This works
unless D occurs. Let H be the horizontal completion of D,
so we need H selected as well.

Adding H works whenever H is perpendicular to no selected
old active ray and to no forced horizontal one. Indeed then
it is consistent with all forced zeros and ones. The only
forced horizontal ones so far are completions of old pairs
spanning X missed by the chosen set. All remaining horizontal
pairs may be filled after choosing H.

**H cannot be perpendicular to Y.** Otherwise it would be
the common perpendicular of X and Y. Both z and the new
Y-leaf in D would lie in the span of X,Y. The perpendicular
to that leaf within the span is Y, contradicting z distinct
from Y.

It remains to test the following finite list.

1. For each selected old active vertex other than Y add D
   and the edge from H to that vertex.
2. For every potential old pair spanning X missed by the
   choice, impose the pair and its horizontal completion if
   needed. Add D with H perpendicular to that completion.

For each graph seek a fresh certified choice on the augmented
active vertices. If needed start the choice with both Y and
z. This resolves every remaining case without any restriction
on how many further Y-leaves are present.

## 5. Reproduction and occupied leaves

Use [eleven_active.py](eleven_active.py) with assertions enabled,
a C++20 compiler and the order-17 log or all its parts as in
[030c](../active-extension/030c-eighteen-nonorthogonal.md).

```sh
python3 -B eleven_active.py /tmp/ks-ctx17
```

The program uses [common_active.py](common_active.py) for the
ten-old-ray tests and the input preparation of 057zr. The
first table gives the preliminary counts. All five trials
with Y outside the old rays are geometrically excluded.

| n | Inputs | Trials with Y outside | Eleven old F | Ten old F |
|:---|---:|---:|---:|---:|
| 15 | 1 | 2 | 8 | 7 |
| 16 | 1 | 0 | 5 | 1 |
| 17 | 57 | 3 | 67 | 4 |

For eleven old F the simultaneous choice works in all but
five cases, all at seventeen vertices. Across those five
there are seven surviving nonempty subsets to test separately.
All seven, as well as each empty subset, have a certified
choice.

For ten old F the table counts surviving individual A,B,C
events in §3 and the tests of §4. The last column counts
the tests requiring a second attempt starting with z selected.

| n | A | B | C | D tests | D with z |
|:---|---:|---:|---:|---:|---:|
| 15 | 6 | 70 | 43 | 38 | 2 |
| 16 | 1 | 10 | 6 | 6 | 0 |
| 17 | 14 | 40 | 26 | 22 | 3 |

All checks pass. This proves the theorem.

In the notation of [057zr §5](057zr-active-restrictions-at-ten.md),
after filling in projections without changing F,

    6 ≤ L ≤ 11−|D|−b.

Here L counts Y-leaves with neighbours in F, D consists of
members of F adjacent to the common perpendicular of X and Y,
and b counts F pairs completed by a Y-leaf. Indeed dropping
unoccupied leaves leaves a contradiction on 1+11+L active
rays, requiring at least eighteen by the theorem. The same
holds with X and Y exchanged.
