# Active choices with an additional angular exclusion

Take a finite family of real rays in dimension three, imposing all
perpendicular pairs and a list of orthogonal triples. Fix a direction
X which cannot receive zero. X can be external, in which case this
just means that the family is uncolourable. Use unit representatives.
A horizontal is a ray perpendicular to X. An active ray v is neither
horizontal nor X. Orient it towards X and put c(v) = (X·v)². Its
direction below means the **directed** projection onto the horizontal
plane.

A triple of active rays is untouched. A triple (h,u,v) with one
horizontal h and two active rays is a side. The two directions
at a side are opposite. All remaining triples are (X,h,k) with
two perpendicular horizontals, called wings.

**Theorem, computer-assisted.** Mark any collection of sides.
Let S consist of all untouched triples and the marked sides.
Call the active members of these triples the candidates. Suppose

1. For every perpendicular pair h,k of horizontals, at least
   one has all its sides marked, possibly none.
2. At every unmarked side (h,u,v), each candidate w perpendicular
   to h has height at most that of the aligned choice. This means
   c(w) ≤ c(u) when w and u have the same direction, and c(w) ≤ c(v)
   otherwise. Only these two directions are possible.

Then one of these alternatives holds.

* S has at least eight members.
* Some **listed wing** (X,h,k) has candidates y perpendicular to h
  and z perpendicular to k with

      |y·z| = √(c(y)c(z)) > 1/8.

  When |S| ≤ 6 the strict lower bound improves to **3/16**.

The bound does not depend on the numbers of horizontals, wings or
perpendicularities. It works for all multiplicities. Section 3
allows violations of both height conditions at a cost.

For example, suppose X is external, six untouched bases remain and
there are no perpendicular horizontals. At **two or more distinct
sides** there must be some active ray perpendicular to the horizontal and
of strictly greater height than the aligned choice. Indeed mark
each side where this occurs. Otherwise
|S| ≤ 7, and there is no wing. More generally, if there are no
perpendicular horizontals and t ≤ 7 untouched bases, at least 8−t
sides have such a strict descent.

## 1. Independent selections on the active rays

The following selection result is independent of uncolourability.
For **any** m triples missing X, with m ≤ 7, there is a set A
of active rays meeting all of them such that

* two members have strictly positive inner product after
  orientation towards X,
* when their projected directions are at least 90° apart,
  the product of their absolute inner products with X is
  greater than p,
* along each directed projection, selection is upward closed
  in c among **all** active rays in the family.

Use p = 3/16 for m ≤ 6 and p = 1/8 for m = 7.
All selected rays also have c > 1/24 or c > 1/72 respectively.
The purpose of these tables is simultaneous control of the
angular conditions. The height bound by itself is stronger in
[027e](../zero-arcs/027e-propagating-margins.md).

Use the angular construction of
[027b](../zero-arcs/027b-eight-contexts.md) with **zero** overlap
allowance. A row has positive integer weight a, activation e/n > 0
and a continuous nondecreasing function w on [0,1] with values
in [0,a], zero up to the activation. Interpolate linearly between
successive knots i/n. Pick a row with probability a/P where P
is total weight, and an independent uniform azimuth. Select all
active rays whose directions are within strictly less than
π w(c)/a of that azimuth. This gives upward closure.

Here are two inequalities checked on each row whenever
c,d ≥ e/n.

    w(c)+w(d) ≤ a D(c,d)      if c+d ≤ 1,
    w(c)+w(d) ≤ a/2           if cd ≤ p².

As in 027b use D(c,d) = 1/2 + atan √(cd/(1−c−d)) / π,
with D = 1 at c+d = 1. When oriented rays have nonpositive
inner product, their projections have angular separation
at least πD and necessarily c+d ≤ 1. So the first inequality
prevents simultaneous selection. The second gives the further
exclusion for projections separated by at least 90°.

Write U(c) = Σ w(c) over the rows. The probability of meeting
any untouched triple is at least L/P with

    L = min {U(c)+U(d)+U(f) : c,d,f ≥ 0, c+d+f = 1}.

Indeed its three events are disjoint, and the heights sum to one.
For a side we can use B/P with B = min {U(c)+U(1−c)}, so B ≥ L.

Run `python3 -B active_selections.py` with assertions enabled in
this directory. The [checker](active_selections.py) uses the
[6](active6.txt) and [7](active7.txt) tables in the 027b format,
supplying zeros for the omitted Q entries.

| m up to | n | Rows | Minimum e | P | L | B |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 48 | 9 | 2 | 10000000095 | 8346133977 | 8544851461 |
| 7 | 72 | 15 | 1 | 10000432195 | 8572969336 | 8697215275 |

The first inequality and minima follow from the
[integer checker](../zero-arcs/check.py) of 027b. In particular
all row overlap bounds in its sum are nonnegative, so with Q = 0
each vanishes separately. For the second inequality use monotonicity
to maximise at d = min(1,p²/c), provided d ≥ e/n. Between successive
breakpoints where c or d is a knot, the sum is convex in c since
the slope of w in d is nonnegative. By symmetry we need only test
knots for c and their maximal feasible d. This check is rational.

Both tables give m(P−L) < P. Some selection therefore meets
all m triples, as claimed.

## 2. Completing the selection

Use §1 on S. Retain the selected candidates and call a horizontal
used if it is perpendicular to one of them. Every marked side has
a used horizontal. Under the assumed upper bound on all products
in the theorem, no wing has both horizontals used. Indeed witnesses
y,z would have perpendicular projected directions, so §1 rules out
their simultaneous selection. Those same directions give the stated
identity for |y·z|.

At each unmarked side through a used horizontal h, take the choice
aligned with a selected candidate perpendicular to h. By condition 2
it too is selected in A. All retained choices therefore form an
independent set. These additions cannot use any further horizontal,
since each active ray has a unique common perpendicular with X.

Give used horizontals zero. In a perpendicular pair with just one
member used, give the other one. With both used there is no wing,
and both zero is allowed. With neither used, at most one has sides
by condition 1, so give that member one and the other zero, choosing
arbitrarily when there are no sides. Give every unused unpaired
horizontal one. There is no interference between these assignments,
since perpendicular horizontal pairs form a matching. Give the
retained active rays one and all remaining rays zero, including X.
This is the forbidden colouring.

## 3. Quantitative version

Use **either** table for an arbitrary S satisfying condition 1.
For each unmarked side and each choice u on it, let c* be the
largest height among candidates with the same directed projection
as u, using zero if absent. Charge

    [U(c*)−U(c(u))]₊.

Indeed in a row the selected azimuth arcs are nested on this
direction. This quantity divided by P exactly measures the event
that some such candidate is selected and u is missed.

For each wing (X,h,k), take c,d the maximum candidate heights
among neighbours of h,k respectively, again using zero for an
empty set. Charge

    J(c,d) = Σ over rows [min(a,2w(c)) + min(a,2w(d)) − a]₊.

The probability both horizontals are used is at most J/P.
For each horizontal enlarge the allowed directions to both
orientations of its line at maximal width. Modulo π, the two
enlarged arcs have centres π/2 apart, so the intersection
fraction is the positive part of the sum of their length
fractions minus one.

Write t for the number of untouched triples and j for the
number of marked sides. By the same completion argument and
the union bound, a necessary condition is

    t(P−L) + j(P−B) + Σ charges ≥ P.

One can instead sum exact miss costs on S, using P minus
the sum of U over each triple's active choices. This version
also applies with more than seven such triples.
