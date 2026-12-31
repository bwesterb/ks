# Two ways to choose a slot of one outside basis

Use the notation of [049zt](049zt-anchored-positions.md).
In particular Y is the thirteen Yu–Oh rays, P consists
of Y and the terminal completions present, and Q is the
closure of P under taking common perpendiculars within X.
All rays are real, in dimension three, with every geometric
basis and perpendicularity imposed.

**Theorem, partly computer-assisted.** Suppose
\(|X|\le31,\ |X-P|\le14,\ Y\subseteq X\), and X is
uncolourable and different from Conway–Kochen.
If exactly one active member of \(Q-P\) has no support
in P, then \(X-Q\) contains a basis.

More precisely, keeping P and deleting other positions until
uncolourability is minimal outside P must leave a final
ungenerated triangle, still ungenerated in the original X.
Thus, for example, if \(|P|\ge19\) or if X is generated from
P there are at least **two** active unsupported positions
in Q.

## 1. Reduction

Assume a unique active unsupported position x.
Let \(X_0\) be a reduction as in 049zt §1, and
\(Q_0\subseteq X_0\) its closure. By
[049zr](049zr-three-forced-supports.md), x is active also
in \(Q_0\). All ten or more members of \(Q_0-P\) are
active by [049zn](049zn-ten-active-positions.md). If
\(X_0-Q_0\) is nonempty, it is a single basis of rays each
having one support in \(Q_0\). If none of these three lies
in Q we are done, and if one lies in Q, all do by taking
common perpendiculars.

Suppose then that \(X_0\subseteq Q\). Put \(K=X_0-P,\ k=|K|\).
Every member of K has degree at least three in \(X_0\) and lies
on a basis there. Every member is rational since it lies
in Q, and every member other than x is supported. Thus any
basis \(X_0-Q_0\) as above is fully supported. We use only
the following two generation facts.

* Some member of K has two supports in P, by the first
  generation step in \(Q_0\).
* After specifying every fully supported basis in K,
  all members of K are generated from P and these positions.

Pad P with old terminals to \(c=18-k\) as in 049zt,
with \(4\le c\le8\). The exception of
[049q](049q-nineteen-fixed-vertices.md) finishes the proof
if it occurs on the padded set. It is still uncolourable.
If x gains a support, [049zq](049zq-fourteen-and-beyond.md)
applies. Otherwise the anchored tests of 049zt apply to
this padded set. Indeed the short remaining list tests there
use just the first generation fact and the degree bounds.

Thus x lies on just one basis \(T=(x,y,z)\). The unique
supports \(p,q\in P\) of y and z are distinct and
nonperpendicular. The possible mates
\(m_y=p\times y,\ m_z=q\times z\) have just one support
each when present. None of y, z or their mates belongs to
any fully supported basis in K. Call the members of K
outside T and these possible mates **ordinary**.
No mixed pair joins an ordinary to a nonordinary member.

## 2. Separating the two supports

Guess the union L of all fully supported bases in K using
the list of 88 rational bases from
[049zn §3](049zn-ten-active-positions.md).
When there is none, start L at some position with two
supports and a mate on an actual pair. These are ordinary
by §1. So \(|L|\ge2\), and the room for ordinary positions
outside L and the two possible mates is
\[
 R=k-|L|-3\le9.
\]
At every stage the first positions in L record that initial
union, possibly empty. In particular any new basis wholly
in L beyond that union invalidates the branch. All further
ordinary positions are on pairs at poles of P.

Consider any colouring on \(P\cup L\), with old selections
S choosing q and omitting p. Extend it provisionally by
choosing y and omitting x, z and both possible mates.
This meets all basis requirements involving them, whatever
the presence of the mates. Its new conflicts can only be
caused by y. We use a family of candidate old selections
consisting of the 24 colourings of Z restricted to P.
It is enough to use any one extending colouring of L for
a given S.

First propagate the ordinary requirements alone as in
[049zq §3](049zq-fourteen-and-beyond.md). Start at the
chosen members of \(P\cup L\) and the additional sources
forced by any unchosen member of L whose mate is present
at an unchosen pole. Whenever a chosen u blocks a position
a of a pair at an unchosen old pole d, the other end b
is forced and the pair is
\[
  a=u\times d,\qquad
  b=d\times a=(d\cdot d)u-(d\cdot u)d.
\]
We work with rays, so signs and nonzero scale factors have
no significance. Optional sources and both positions on
each such pair are recorded as required additions to L.
As in 049zq, propagation uses pairs entirely outside L after
the sources have been installed.

There are three possibilities for failure to extend.

1. An ordinary conflict is already reachable. Include the
   additions of an ordinary conflict path as in 049zq and
   restart with the enlarged L.
2. Some ordinary reachable selection v is perpendicular to
   y. Such a v may be in L or an optional source, and cannot
   be in P since p is unselected. It cannot be perpendicular
   to p, since then it would be the mate of y. This determines
   \(y=p\times v\).
3. There is a conflict from propagating y alone. Section 3
   recovers all possible y in this case.

For completeness, any clash between descendants of y and
ordinary sources also gives case 2. Reverse the implications
on the y branch starting from the clash. A forced b met by
a selected neighbour forces a instead, and a conflicts with
the preceding selection u. Thus an ordinary selection can
reach a conflict with y. When no clash occurs, unpropagated
pair requirements can be met by
[049zp](049zp-eleven-pair-slots.md), since there are at
most nine unknown ordinary positions. Endpoints of remaining
active pairs have no conflict with the already selected
positions.

The paths in case 2 may be taken shortest. All positions
introduced by the steps are distinct. A selected position
repeating a blocked one already gives an ordinary clash.
When a blocked position repeats, the source of the first
block can skip directly to the later pair. A repeated
selected position also shortens the path. So the required
positions, including an optional source if used, fit in R.

## 3. Recovering a self conflict by quadratics

Take a shortest conflict path starting at \(u_0=y\) and
using ordinary pairs at old poles \(d_1,\ldots,d_l\).
Write \(a_i,u_i\) for the blocked and selected ends at
step i. Stop at the first selection perpendicular to an
earlier one, say \(u_l\perp u_j,\ j\le l-2\). Consecutive
projections cannot be perpendicular since each projected
position is nonzero. As in 049zq §3 all newly introduced
positions are distinct except possibly \(u_l=a_i\) with
\(i\le l-2\). Thus \(2l-1\le R\) and \(l\le5\).

Take \(d_0=p\). Consecutive poles are distinct and
nonperpendicular. Equal poles would project a selection
already in the plane. Perpendicular poles would make the
next blocked position equal to the preceding old pole.
Each step is therefore an invertible linear map between the
two successive perpendicular planes.

Choose independent integral \(A,B\in p^\perp\). Start at
\(y=aA+bB\) and propagate the two coefficients separately
by the linear projection formula. For \(l\le4\), the
terminal condition \(u_l\cdot u_j=0\) is a homogeneous
quadratic in \(a,b\). The checker verifies that each such
polynomial is nonzero. It tries precisely the rational
roots in the projective line, including infinity. Only
rational roots are needed by §1.

At \(l=5\), the terminal position repeats some \(a_i\),
\(1\le i\le3\), and is perpendicular to both \(d_i\)
and \(d_5\). These poles are distinct, since a repeated
pole with the same endpoint would repeat the pair.
Thus \(u_{i-1}\perp(d_i\times d_5)\).
This is a nonzero linear equation in the starting point
by invertibility and \(d_{i-1}\cdot d_i\ne0\). Try its
unique projective solution and check that \(u_5=a_i\).

The self conflict table is generated independently of L
for each P. The old selection must omit p and every
projection pole. Both the position y and the additional
ordinary positions along its path are retained.

## 4. Joining the two orientations

For each feasible ordered choice of supports p and q, use
one old colouring extendible to L that selects q and omits p
if available. Try all enlargements of L from ordinary
conflicts of the chosen colouring. All other failures must
give one of the recorded values y from §2 or §3. These
determine
\[
  z=q\times y,\qquad x=y\times z.
\]
If we also have an old colouring selecting p and omitting
q, its ordinary conflicts are tried in the same way.
Any other failure in that orientation must supply a value z
by the same two rules with p and q exchanged. Then join the
two tables at the displayed equation and keep the union of
the required positions. Overlap between the paths is allowed.
A hash mask for each path gives a lower bound only on the
size of the union. Table lookups check exact coordinates.

When neither orientation is available and \(|L|\ge3\),
try an old colouring omitting both supports. Choose y.
If the mate \(m_z\) is present it too must now be
selected. This is just the projection of y at q, with
blocked endpoint z already included in T.

* A conflict of an ordinary reachable selection v with
  \(m_z\) fixes \(m_z=q\times v\), then z and y.
  Indeed v cannot be perpendicular to q as it would
  then equal z.
* Self conflicts starting at y may now use this initial
  step at q. They include clashes between descendants of
  y and \(m_z\), by reversing one branch. Use the same
  table as in §3, with room \(R+1\le k-5\) since z
  costs no extra position. No later ordinary step can
  use z or its mate. The other cases are as before.

If no such colouring was used, take the first still
unknown position generated from \(P\cup L\). There is one
by §1. If ordinary, try each position with two supports, or
the common normal of one old support and a member of L.
Include a mate at an old support, then restart with this
larger L. If the position is y or its mate, it must be
\(p\times v\) for some \(v\in L\), since p is its only
old neighbour. Take both choices for which member of this
pair is y. Apply the same rule for z. If x comes first,
try each common normal of two members of L and recover
y and z from x and their supports.

Once T is specified, include T and the required ordinary
positions in the known list and run the completion test of
049zq §3. This test takes account also of any remaining
mates at p or q. No further basis disjoint from P is
permitted beyond those in the initial union and T.
At two points we can discard short lists immediately.

* In the initial search, if at most one position besides T
  is still unknown, the required double support is already
  in L or can be a mate of a member of L. The two special
  mates have only one support.
* Once T is given, x needs a third neighbour besides y and
  z. If at most one position is unknown, this neighbour is
  known or is a mate of a known ordinary position. It cannot
  be a mate of y or z. Every ordinary position supplied by
  a path already has a mate in the known list. Any further
  mate at an old pole requires a double support, on the
  list D of 049zn.

## 5. Verification

The [checker](yu_two_choices.cpp) uses the common
[path generator](yu_slot_traces.hpp) and the existing
[completion test](yu_walk.cpp). Initial lists are taken up
to signed coordinate permutations fixing P as a set. No
such reduction is needed in later steps. From this directory
run the [driver](yu_two_choices.py) as follows.

~~~sh
python3 -B yu_two_choices.py walk
~~~


| c | Initial lists | Lists tested | Colouring trials | Reached selections | T candidates | Completion calls | Full lists |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 63,231 | 1,561,843 | 6,000,439 | 448,080,959 | 12,389,889 | 23,279,317 | 5,349,427 |
| 5 | 144,869 | 2,629,906 | 10,643,320 | 817,072,241 | 24,083,021 | 46,307,676 | 13,952,248 |
| 6 | 309,253 | 1,983,217 | 8,781,404 | 329,924,643 | 11,314,319 | 24,659,632 | 5,735,372 |
| 7 | 54,047 | 1,597,679 | 6,135,917 | 253,114,661 | 8,393,609 | 19,348,193 | 6,242,288 |
| 8 | 29,975 | 415,548 | 1,532,168 | 36,161,704 | 1,074,954 | 3,085,590 | 691,806 |

The counts measure work and may include overlaps. Lists
tested and completion calls include the initial calls.
A reached selection counts one path of the ordinary
implications, including the sources outside P. A T candidate
counts a choice submitted to the completion test. The total
run used about 61 CPU minutes with signed-overflow checking.

No uncolourable branch survives. This proves that the last
basis of §1 must be entirely outside Q.
