# Two unsupported members and three forced selections

Use the real full-graph notation of
[049zx](049zx-double-slot.md).

**Theorem, partly computer-assisted.** Suppose
\(|X|\le31,\ |X-P|\le14,\ Y\subseteq X\), and X is
uncolourable and different from Conway–Kochen.
If just one basis T of Q disjoint from P has a member
with no neighbour in P, **all three** members of T
have no neighbour in P.

Here Q is the closure of \(P=X\cap Z\) under common
perpendiculars present in X, where Z is Yu–Oh together
with the twelve terminal completions.

## 1. The remaining case

By [049zv](049zv-two-unsupported.md) the only case to
exclude is \(T=(x,y,z)\) with x and y unsupported and z
supported. Reduce outside P as in 049zx §1. Both x and y
and hence T remain in the reduced closure \(P\cup K\).
The proof in 049zx excludes the reduced set lying wholly
in Q, so three further positions remain, a basis whose
three distinct supports are selected in every colouring of
\(P\cup K\) by [049zn](049zn-ten-active-positions.md).
In particular \(k=|K|\) is ten or eleven.

Pad P with terminal completions to contain \(c=15-k\) of
them as in [049zt §1](049zt-anchored-positions.md).
Keep \(P\cup K\) as the set to be coloured. All its
positions are still generated from P. Its forced selections persist by restriction.
We need no assumption on colourability after padding.
The search stops with an error on any partial list without
a colouring. The nineteen-ray exception would give
Conway–Kochen by [049q](049q-nineteen-fixed-vertices.md)
on the padded uncolourable set of at most 31 rays.
If x or y gains a support, use the three-forced-selections
tests of [049zr](049zr-three-forced-supports.md), 049zt
and 049zv. Their proofs require generation in the padded
set of 28 rays, the three forced selections and the
degree condition before the final basis was removed.
They do not require that the final basis still lies outside
the closure after padding.

So x and y are still unsupported. Since at most one member
of T is forced selected, there is some \(n\in P\) which is
never selected. Indeed choose a neighbour in P of a forced
selection outside \(\{x,y\}\), using a neighbour in Y if
that forced selection is itself an old position.
Track the possible n, testing any colouring that would
select n, as in 049zv.

## 2. Finding the positions

Use the ordinary positions, anchoring cases and initial
lists in 049zx §§1–3. Once z is known follow 049zx §3,
with n required, preferring choices that also select z.
When no colouring selects n, take the next generation step.
There is no need to test the degrees of x and y in this
part of the argument.

If z is unanchored, write p for its unique support and L
for the known ordinary positions. As before, \(|L|\ge2\).
Use the same generation steps as 049zx §2 when no
colouring selects n. When there is a colouring selecting n
and omitting p, try selecting z, as in 049zx §2.
Even a single such colouring suffices to obtain the list
of possible positions of z or an ordinary conflict.
When n can be selected only with p, we need one new
argument. This includes \(n=p\).

## 3. When p is selected

The choice of p omits z and its possible mate. The
additional positions beyond L and T have room
\[
 R=k-|L|-3\le6.
\]
Propagate all ordinary implications to stability.
If they conflict, use the ordinary conflict path as usual.
Otherwise, since the exceptional pair x,y has to be met,
[049zw](049zw-one-exceptional-pair.md) shows that some
reachable ordinary selection v blocks one of them, say x.
In fact v cannot be an old position. It is not perpendicular
to z since it is distinct from y.

Choose a rational basis A,B of \(p^\perp\). Write
\[
 z=aA+bB,\qquad x=z\times v,\qquad
 y=(z\cdot z)v-(v\cdot z)z .
\]
Thus y is homogeneous quadratic in \(a,b\).
There are two cases.

1. Some reachable selection w also blocks y.
   Keep the union of the two paths leading to v and w.
   The condition \(w\cdot y=0\) gives a homogeneous
   quadratic. We can assign x to either blocked slot
   of the pair, so just one order of v,w is needed.
2. There is no such selection w. Remove the ordinary
   pairs already hit. No pending ordinary endpoint is
   blocked, so the remaining endpoints are disjoint from
   those of the path reaching v. Indeed each position
   added by that path is either selected or blocked.
   Let r be the remaining room after that path. Try y.
   This must give a self conflict as in
   [049zu §2](049zu-two-choices.md). Any ordinary pair
   requirements left over without a conflict can be
   filled by [049zp](049zp-eleven-pair-slots.md).

In the second case, \(r\le6\), so a shortest conflict path
has length two or three. Perpendicularity between two
of the selections starting at y and projected at old
poles gives a homogeneous quartic as in
[049zv §4](049zv-two-unsupported.md). A length-three path
with \(r=5\) must end at the first blocked position.
That position is then the common normal of the first and
third poles. Test that it is perpendicular to y, giving a
quadratic.

In all cases the equations used are nonzero, checked
at run time. The roots are tested as in 049zv, with an
optional modular sieve. An integer polynomial with leading
coefficient nonzero modulo a prime must have a root
modulo that prime if it has a rational root in the affine
chart. This follows by clearing the denominator, since
a reduced denominator divides the leading coefficient.
For any resulting T, use the completion check of 049zr §2
with the current subset of possible omissions.

## 4. Verification

The [checker](yu_forced_pair.cpp) uses the same
[projection code](yu_slot_traces.hpp) as in 049zx and
the [three-selection test](yu_marks.cpp). From this
directory run

~~~sh
python3 -B yu_double_slot.py forced
~~~

The [driver](yu_double_slot.py) runs the anchored and
unanchored cases separately. The table counts the times
a determined z is submitted for further search, the
number of times T is submitted **after** that step, the
number of complete lists considered including direct
submissions from §3, and how many such lists
still allow three forced selections.

| Case | c | Determined z calls including recursions | T after z step | Complete lists | Three forced |
|:---|---:|---:|---:|---:|---:|
| Anchored | 4 | 2,601,626 | 90,631,064 | 73,900,606 | 0 |
| Anchored | 5 | 3,088,333 | 21,378,983 | 16,263,003 | 0 |
| Unanchored | 4 | 130,792,322 | 114,271,595 | 101,729,300 | 0 |
| Unanchored | 5 | 71,511,640 | 12,507,771 | 8,219,711 | 0 |
