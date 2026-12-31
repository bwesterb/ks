# Two exceptional bases in every small alternative completion

Let Y be the thirteen Yu–Oh rays, C the twelve terminal
completions and \(Z=Y\cup C\). Work with the full graph and
all geometric bases of a real set X in dimension three,
with \(Y\subseteq X\). Put \(P=X\cap Z\) and generate Q
within X by adjoining rays perpendicular to two already
present, starting from P.

Call a basis **exceptional** if it lies in Q, is disjoint
from P, and some member has no neighbour in P.

**Theorem, partly computer-assisted.** Suppose
\(|X|\le31,\ |X-P|\le14\), and X is uncolourable and
different from Conway–Kochen. Then there are at least
**two distinct exceptional bases**.

In particular this holds on embedding any one of the
covered seventeen-ray obstructions of
[073](../three-colours/073-seventeen-to-need-four.md).
All rays of both exceptional bases are rational in the
coordinates of Y.

## 1. The last case

By [049zr](049zr-three-forced-supports.md),
[049zv](049zv-two-unsupported.md) and
[049zy](049zy-forced-at-one-pole.md), it remains to exclude
one exceptional basis T whose three slots are unsupported.

Use the reductions of [049zx](049zx-double-slot.md) §1
and 049zy §1. To recall the argument, reduce X outside P
until every remaining outsider is essential. The reduced
closure still needs two active unsupported rays by 049zv,
hence all of T survives. There are at least ten new
positions in the reduced closure, by
[049zn](049zn-ten-active-positions.md). There can be just
one further basis beyond it, with three distinct supports
which must be selected on every colouring of the reduced
closure. If this basis is in Q, all three positions have
supports in P since T is unique. If it has just one
position in Q then the two others are also generated,
each having two neighbours there.

Use the following two tests. Write K for the retained
positions beyond P in the test, and put \(k=|K|\).
The padding by old terminals is as in 049zx and 049zy.

* **Full.** If the reduced set lies entirely in Q, keep
  that set and pad P to contain \(c=18-k\) terminal
  completions. All of K has degree at least three. Test
  for uncolourability.
* **Forced.** Otherwise use just the reduced closure,
  padding P to contain \(c=15-k\) terminal completions.
  Test the three forced selections. At most one is in T,
  so one can track an old position n missing from every
  colouring, using a neighbour in P of a forced selection
  outside T.

If padding supplies any member of T with a support, use
the previous exclusions. In the forced case these are the
three-selection tests in 049zr, 049zt, 049zv and 049zy.
Hereafter all three slots still lack old neighbours.
As in those notes, the nineteen-position case already gives
Conway–Kochen by [049q](049q-nineteen-fixed-vertices.md).

## 2. Contacts with the unknown basis

Take the union L of all bases wholly in K other than T,
using the 88 rational possibilities in
[049zn](049zn-ten-active-positions.md). Keep this initial
basis union recorded at all later steps. The positions
outside T are called ordinary. Every ordinary position not
in this union lies on a mixed pair at an old support.
All of K is generated from \(P\cup L\), even in the full
case with a further basis in L. If the union is empty,
take for L an ordinary position with at least two old
neighbours and its mate at an old pole. This is possible
using the first position generated outside P. As usual the
old neighbours determine that position among the 72 of D.

Let B be the set of ordinary positions having a neighbour in
T. Each has exactly one such neighbour and B is independent.
Indeed two adjacent members of B would either give a
four-cycle or create another exceptional basis.
For generation of the first slot we need two members of B.
For generation of the second we need at least one more.
In the full case the third slot has a third neighbour too.
Consequently
\[
 |B|\ge4\text{ in the full case},\qquad
 |B|\ge3\text{ in the forced case}.
\]

Throughout the search mark a subset A of \(B\cap L\).
A known ordinary position is eligible to belong to B only
if it has no neighbour in A and has not already been
excluded. Discard a branch if there are too few eligible
positions even including every undetermined ordinary one.
In the full case with all ordinary positions known, mark
each ordinary member of degree less than three in
\(P\cup L\).

## 3. Detecting a new contact

Let \(R=k-|L|-3\le9\) count the remaining ordinary
positions. Test a colouring of \(P\cup L\), including n
when testing an omission in the forced case. Count its
selections in A, say t. Use the test when
\[
 t\le 0\quad(R\ge7),\qquad
 t\le 1\quad(4\le R\le6),\qquad
 t\le 2\quad(R\le3).
\]
Use any such colouring found by the search. If none is
used go directly to §4.

Apply the propagation and conflict paths of
[049zq](049zq-fourteen-and-beyond.md) §3 to the remaining
ordinary pairs. Include ordinary conflicts by adding the
positions on a conflict path to L and restarting. In the
absence of such a conflict the reached selections are
consistent. Delete the ordinary pairs already hit.
Each pending endpoint is unblocked, since all implications
have been applied.

Some reachable selection must now be in \(B-A\). Indeed
otherwise at most t slots of T are blocked.

* With no blocked slot,
  [049zz](049zz-one-triple.md) applies since T is rational
  and at most nine ordinary positions remain.
* With one blocked slot, the other two form an exceptional
  pair in [049zw](049zw-one-exceptional-pair.md), with
  at most six ordinary positions left.
* With two blocked slots, choose the last one. A conflict
  from it alone would require at least four ordinary
  positions, as in 049zx §3, and at most three remain.
  After propagation, [049zp](049zp-eleven-pair-slots.md)
  fills all remaining ordinary pairs.

Each outcome would give the forbidden extension.
The same reasoning discards an attempt with fewer than
three eligible selected positions plus remaining ordinary
positions, after the ordinary conflict branches have
been taken.

Take the new contact v from a shortest possible trace,
counting the number u of new ordinary positions in the
trace. This includes \(u=0\) for selections already in L.
The [trace generator](yu_slot_traces.hpp) of 049zu tries
all such possibilities. Add the trace to L and mark v.
If \(u>0\), no member of \(B-A\) was already selected in L.
In the full case record these exclusions, and for \(u=0\)
optionally insist on the first new contact in the order
of the known selections.

There are three further shortcuts for \(u>0\).

1. Write \(r=R-u\). No earlier selection on the trace
   can be a new contact by shortestness. If \(r<2-t\)
   then even all remaining ordinary positions as contacts
   could block at most two slots of T, with at most one
   pending ordinary position. This is impossible.
2. Suppose \(r=2-t>0\) and \(u\ge2\). Every one of these
   r positions must itself be a reachable selection in B,
   by the same reasoning with at most two pending positions.
   None can be a cost-one selection, that is, a mate of a
   known unselected member of L at an unselected pole.
   So to force one of them by an implication requires a
   blocked endpoint among the u positions of the first
   trace. This endpoint occurs on two different pairs,
   hence has at least two old supports. Check for such a
   blocked endpoint on the trace.
3. For \(r=0\) the two known selections in A and v have
   to block three different slots. With integer
   representatives a,b,v, by 049zz §4 this requires
   \[
     \det[a,b,v]^2-4(a\cdot b)(a\cdot v)(b\cdot v)
   \]
   to be a nonnegative square. Use this extra test in the
   full case when the input coordinates have absolute value
   at most \(10^5\). The discriminant fits in signed
   128-bit arithmetic and the square test uses integer
   comparisons after a floating estimate.

## 4. Generation

Whenever no colouring is used for a test, take one more
generation step. If an ordinary position comes next,
either it is in D or it is determined by its one support
and a member of L. Add it with a mixed mate.

Otherwise the first slot of T, say x, is determined by two
eligible nonadjacent members of L. We can skip a pair
already having a common neighbour. If the next new position
is ordinary, also allow the common normal of its pole and x,
then add the position and its mate. If instead a second slot
of T comes next, it is the common normal of x and another
eligible member of L. This determines all of T.

Check all contacts with L, rejecting adjacent contacts and
missing or forbidden marks. Use the final completion test
of 049zq in the full case and that of 049zr in the forced
case. It is at this step that the geometry of the whole
basis T is imposed.

## 5. Verification

The [checker](yu_empty_basis.cpp) uses both modes of the
shared projection search. From this directory use
the [driver](yu_empty_basis.py).

~~~sh
python3 -B yu_empty_basis.py walk
python3 -B yu_empty_basis.py forced
~~~

| Mode | c | Starts | Lists tested | Projection calls | New contacts | T submitted | Complete lists |
|:---|---:|---:|---:|---:|---:|---:|---:|
| Full | 4 | 63,231 | 315,151,905 | 241,017,431 | 214,210,117 | 9,104,879 | 9,104,879 |
| Full | 5 | 144,869 | 193,547,117 | 124,393,566 | 108,614,576 | 2,436,954 | 2,436,954 |
| Full | 6 | 309,253 | 45,263,153 | 27,265,943 | 21,371,022 | 15,023,709 | 15,023,709 |
| Full | 7 | 54,047 | 14,368,799 | 6,368,681 | 5,283,725 | 17 | 17 |
| Full | 8 | 29,975 | 1,064,574 | 527,908 | 341,060 | 0 | 0 |
| Forced | 4 | 8,694 | 358,301,821 | 35,166,308 | 281,434,361 | 192,754,670 | 189,929,332 |
| Forced | 5 | 16,922 | 42,017,741 | 26,014,963 | 38,406,464 | 5,303,920 | 4,481,981 |

All full-mode lists admitted a colouring. In the forced mode
no complete list preserved three common selections. Each
case used signed overflow checks. The two modes were run
as separate sources and then combined with compile-time
selection. A preprocessor comparison checked the searches,
allowing for output formatting, constant expressions and
unused functions and counters.
