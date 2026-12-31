# The two neighbours of one unsupported position

Use the thirteen Yu–Oh rays Y, their twelve terminal
completions C and \(Z=Y\cup C\). Take all geometric bases
and perpendicularities on distinct real rays in dimension
three. For X containing Y, write \(P=X\cap Z\). Close P
inside X under taking the common perpendicular of any two
positions already present, when that perpendicular is in X.
Call the resulting set Q. A member of \(Q-P\) is **active**
if on a basis of Q and **supported** if perpendicular to a
member of P.

**Theorem, partly computer-assisted.** Suppose X is
uncolourable, \(|X|\le31,\ |X-P|\le14\), and X is not
Conway–Kochen. There is an active unsupported position in
\(Q-P\). If it is unique, call it x. The following all hold.

* There is a unique basis \(x,y,z\) of Q through x.
* Each of y and z has a unique support in P, say p and q.
  These supports are distinct and nonperpendicular.
* Neither y nor z occurs on another basis disjoint from P.
* If the mate \(p\times y\) lies in Q, its only support in P
  is p and it is on no basis of Q disjoint from P. The same
  holds for \(q\times z\).

The last two conditions concern bases of Q. In particular
the part of Q consisting of \(x,y,z\) and their possible mates
has at most five positions. Its basis constraints with the
rest are just the pairs at p and q where the mates occur.
There may be additional perpendicularities.

## 1. Keeping the original active positions

By [049zr](049zr-three-forced-supports.md) an unsupported
active position exists. Suppose there is just one. Then
[049zs](049zs-two-supported-bases.md) proves the first
bullet. The other slots y and z are supported. Any choices
p and q of their supports are distinct, since otherwise x
equals their common support. They are nonperpendicular by
the exclusion of four-cycles.

Keep P and delete other positions from X while preserving
uncolourability until every remaining outsider is essential.
Call the reduced set \(X_0\) and its closure \(Q_0\).
Every generation step persists in the original set, so
\(Q_0\subseteq Q\). By [049zn](049zn-ten-active-positions.md)
there are at least ten members of \(Q_0-P\), all active in
\(Q_0\), and \(X_0-Q_0\) is empty or a single basis with
three distinct supports forced in \(Q_0\). By 049zr applied
to \(X_0\), the position x and its whole basis survive.
The first position generated outside P in \(Q_0\) has at
least two supports in P.

Write K for the active members of \(Q-P\), and \(k=|K|\).
Keep **all** of K for the test. This ensures that additional
bases through y, z or their mates remain visible. Inactive
members of \(Q-P\) can be assigned zero.

* If \(X_0\subseteq Q\), then \(P\cup K\) is uncolourable.
  Each member of \(X_0-P\) lies on some basis of \(X_0\) and
  has degree at least three there by essentiality.
* Otherwise \(X_0-Q_0\) is a basis disjoint from Q. If one
  member were generated in Q, then each other member would
  have two neighbours there, so all three would be generated.
  The three specified supports are forced on \(P\cup K\).
  In this case \(10\le k\le11\), and K is generated from P.
  Indeed, if an inactive position was removed from Q,
  only ten positions outside P remain, all in \(Q_0\).

In the first case pad P with old terminals in C to get
\(|P\cup K|=31\), and in the second to get \(|P\cup K|=28\).
Keep the notation P for the padded set. Thus the number
\(c=|P\cap C|\) is respectively 4 through 8, or 4 through 5.
The earlier conditions of uncolourability or three forced
supports persist. In the latter case the three further rays
are disjoint from the padding, as they belong to \(X-P\)
for the original P.

If the nineteen-position pattern of
[049q](049q-nineteen-fixed-vertices.md) occurs, the padded
31 positions, adjoining the three further rays if necessary,
must be Conway–Kochen. They contain \(X_0\), so ray-criticality
of Conway–Kochen gives the same conclusion for X.
If x acquires a support in the padding, use
[049zq](049zq-fourteen-and-beyond.md) for the first case.
In the second case use the test of 049zr §2 on
\(P\cup(Q_0-P)\), adding further old terminals if needed
to reach 28. Here the degree-two test applies since at most
three members of \(Q_0-P\) can lose a neighbour on the last
basis. Thus assume x remains unsupported. Any failure of the
other bullets before padding remains a failure after padding.

## 2. An initial list of bases

Call a slot y of the special basis **anchored** if any of
the following holds, and allow the same test for z.

1. y has at least two supports in P.
2. y belongs to a second basis disjoint from P.
3. For some support p, the mate \(p\times y\) lies in K and
   has at least two supports in P or belongs to a basis
   disjoint from P.

Suppose some slot is anchored. All positions are rational by
generation. The 72 positions D with at least two supports
in Z and the 88 rational outside bases with three supported
slots are listed by [049zn §3](049zn-ten-active-positions.md).
They give the set W of 468 directions after taking mates at
old poles, as in [049zo](049zo-four-hundred-sixty-eight-directions.md).
This set is closed under taking further such mates.
Consequently the anchored slot, say y, lies in W.

Take each \(y\in W\) with a support in P, then each \(q\in P\).
Construct
\[
 z=q\times y,\qquad x=y\times z.
\]
Keep \(x,z\notin Z\) with x unsupported. Work up to the
signed coordinate permutations preserving P. For each
resulting basis take the union L with any collection of the
fully supported outside bases at these poles, within the
budget k. Include the case that every outside basis present
is used. The required anchor can be witnessed by two supports
at y or z, or by a fully supported outside basis through
one of y, z or their possible mates. If neither happens,
append a present mate with two supports to L. Any such mate
already on a fully supported outside basis would have been
covered by the preceding case.

There is a detail in enumerating unions. When an outside
basis adds no new ray, the union search skips adding it.
That basis can still witness an anchor, for example when it
contains y and both other slots are supplied by earlier
bases. A second pass checks all unions without a direct
witness for such a basis contained in the union.

## 3. Short remaining lists in the uncolourable case

Use these tests only in the first case of §1. Write
\(r=k-|L|\). Some member of K has at least two supports by
the first generation step in \(Q_0\). Thus at \(r=0\) such a
member is in L, and at \(r=1\) if still absent it has to be
a mate of a member of L. Indeed the only positions left lie
on mixed pairs.

By essentiality in \(X_0\), x has a neighbour t there
apart from y and z. This t has no support role for x in P.
It cannot be a mate of y or z because the common normal of
x and y is z and conversely. Where t is in L, it is therefore
a member of a fully supported outside basis in the union.

Otherwise t lies on a mixed pair of \(X_0\) with some mate w.
If w is in L, it too must be on a fully supported outside
basis. It cannot be y or z, nor can it be a mate of y or z
by exclusion of four-cycles. This tests the last possibility
at \(r=1\).

At \(r=2\) it remains to allow t and w both outside L.
There are poles \(a,b\in P\) with
\[
 t=x\times a,\qquad w=t\times b.
\]
One may take \(a=b\), and the checker allows more choices.
The degree of w in \(X_0\) is at least three. Apart from t
and b, it cannot touch x since t and w already have common
normal b, and it cannot touch y or z by square-freeness.
Thus it has a second support, touches a fully supported
outside basis in the union, or touches the appended mate if
one was used. The checker allows this last possibility
whenever such a mate is available.

## 4. Completion

At most eleven positions remain. Apply the projection
test of 049zq to the uncolourable case. In the case
of three forced selections apply 049zr §2. At least one of
the three forced positions has a neighbour in P since x
is the only unsupported position and all members of P have
neighbours in Y. Thus some old position is never selected.
Generation is available on \(P\cup K\), and the unsupported
position is already known. The degree-two filters in the
common completion code are disabled for both tests.

The [enumerator](yu_fixed_slot.cpp) shares the integer
[projection code](yu_walk.hpp), [completion search](yu_walk.cpp)
and [forced selections test](yu_marks.cpp). From this
directory run the [driver](yu_fixed_slot.py) as follows.

~~~sh
python3 -B yu_fixed_slot.py walk
python3 -B yu_fixed_slot.py marks
~~~

| Mode | c | Initial basis representatives | Direct starts | Additional starts | Projection calls | Full lists |
|---|---:|---:|---:|---:|---:|---:|
| Walk | 4 | 57,099 | 15,254,256 | 0 | 1,083,883,136 | 20,542,500 |
| Walk | 5 | 107,166 | 34,145,520 | 35 | 1,546,609,654 | 29,017,579 |
| Walk | 6 | 144,732 | 37,794,578 | 210 | 1,263,741,271 | 37,207,971 |
| Walk | 7 | 141,996 | 11,065,449 | 42 | 472,276,254 | 13,041,580 |
| Walk | 8 | 100,596 | 5,455,112 | 0 | 168,135,417 | 3,180,732 |
| Marks | 4 | 57,099 | 7,732,336 | 0 | 367,740,922 | 9,987,200 |
| Marks | 5 | 107,166 | 14,946,212 | 26 | 451,057,233 | 17,328,151 |

The initial basis count includes each representative once
for the given P. Direct and additional starts count the
unions retained by the two passes of §2. Projection calls
include the source calls and the last two columns sum the
passes. The counts measure work and may include overlapping
sets of positions.

No uncolourable branch survives the walk. In the case
of the final basis no full list has three common selections.
This excludes every anchor and proves the theorem.
