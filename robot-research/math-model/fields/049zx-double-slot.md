# One outside basis with two unsupported members

Let Y be the thirteen Yu–Oh rays, C the twelve terminal
completions and \(Z=Y\cup C\). Work with the full graph and
all geometric bases of a real set X in dimension three.
Set \(P=X\cap Z\). Generate Q from P by adjoining rays of X
perpendicular to two already present, and call a member of
\(Q-P\) active if it belongs to a basis of Q.

**Theorem, partly computer-assisted.** Suppose
\(|X|\le31,\ |X-P|\le14,\ Y\subseteq X\), and X is
uncolourable and different from Conway–Kochen.
Assume there is just one basis T of Q disjoint from P
having a member with no neighbour in P, and exactly two
of its members x and y have no such neighbour. Then
\(X-Q\) contains a basis.

The remaining case with that further basis is treated in
[049zy](049zy-forced-at-one-pole.md).

## 1. Generation and the initial positions

By [049zv](049zv-two-unsupported.md) the two active
unsupported positions x and y must both survive on reducing
X to a subset \(X_0\) minimal for uncolourability outside P.
Indeed generation and activity in the reduced set imply
the same in X. Their only basis \(T=(x,y,z)\) survives
as well. Write \(Q_0\) for the reduced closure.

By [049zn](049zn-ten-active-positions.md) there are at
least ten positions in \(Q_0-P\), all active there.
Any remaining part \(X_0-Q_0\) consists of a single basis
with a neighbour in \(Q_0\) at each slot. If one slot belongs
to Q then every slot belongs to Q. Assume \(X_0\subseteq Q\),
since otherwise the desired conclusion holds. Thus all
members of \(K=X_0-P\) are rational, have degree at least
three and belong to bases in \(X_0\). Also any basis
\(X_0-Q_0\) as above is fully supported by P.

Pad P with old terminals as in [049zt §1](049zt-anchored-positions.md)
to have \(c=18-k\) terminal completions for \(k=|K|\).
Here \(4\le c\le8\). The nineteen-ray exception of
[049q](049q-nineteen-fixed-vertices.md) already gives
Conway–Kochen. If either x or y gains a support in the
padding, [049zv](049zv-two-unsupported.md) applies since
every unsupported active position of the padded closure
must still be in \(\{x,y\}\). Keep P for the padded set.

Take the union L of all bases wholly in K with all slots
supported, using the list of 88 rational bases of 049zn.
In particular any final basis in \(X_0-Q_0\) is included.
The two facts needed about generation are now as follows.

* The first position generated outside P in the original
  \(Q_0\) has at least two supports in P.
* All K is generated from \(P\cup L\). This need only
  happen after the bases of L are given.

Call z anchored when it lies in L, has at least two
supports, or has a mate \(p\times z\) in K at a support
p which lies in L or has at least two supports. In the
last clause it is the mate that must lie in L or have two
supports. In these cases start with z fixed, adjoining
the mate also when needed. The 72 members of D in 049zn
suffice for every position with two supports. Take every
allowed z, continuing as in §3.

## 2. Finding z in the other cases

Here z has one support p, and if its mate at p is present
then that mate also has just this support. Neither is in L.
The ordinary positions are those outside T and this possible
mate. The mate has no basis requirement other than its pair
with z at p. If L is empty, begin with a position with at
least two supports and its mate on an actual mixed pair.
Both are ordinary by the present assumptions. At all stages
the original basis union is recorded separately.

Try each possible p. With
\(R=k-|L|-3\le9\), try a colouring of \(P\cup L\)
omitting p. Use the 24 colourings of Z restricted to P as
possible old selections, as in
[049zu §2](049zu-two-choices.md). Propose selecting z,
thus omitting x, y and the mate at p if present.
All remaining requirements are ordinary mixed pairs.
As in 049zu, each failure yields one of the following.

* An ordinary conflict reached from the old selections,
  the chosen members of L and optional sources. Enlarge
  L by the positions on such a path and restart.
* A reachable ordinary selection v blocks z. Then v is
  not perpendicular to p, since otherwise it is the mate
  of z. This gives \(z=p\times v\).
* A conflict arises by propagation from z alone. Use the
  quadratic and repeated-endpoint tables of 049zu §3
  with initial pole p.

When two such colourings are available, test the ordinary
conflicts of both and join their remaining tables at the
same z. Keep all required positions from both paths.

If no such colouring was used, apply the first unknown
generation step from \(P\cup L\). An ordinary position
is in D or is a common normal of one old support and
a member of L. Append it with a mate at an old support.
If z or its mate comes first, it is the common normal of
p and a member of L. Test both choices for z. If x or y
comes first, it is the common normal of two members of L.
Its common normal with p gives z.

If \(R\le1\), some member of L, or when \(R=1\) a
possible mate of a member of L, has to witness the
initial double support. This follows because every
additional ordinary position is on a mixed pair.

## 3. Finding the other two slots

Adjoin z and the ordinary positions already required to L.
The remaining room outside L and \(\{x,y\}\) is
\[
  R=k-|L|-2\le11 .
\]
Every remaining slot other than x and y belongs to a mixed
pair. This includes any mate of z. Keep the union of all
fully supported bases as an initial segment throughout.

If any old choice extends to \(P\cup L\) selecting z,
use such an extension. A failure must be witnessed by
an ordinary conflict path, since x and y may both be
omitted and the residual pairs are covered by
[049zp](049zp-eleven-pair-slots.md). Insert the positions
on a conflict path into L and repeat.

Otherwise take a colouring of \(P\cup L\), which now
omits z. At \(R>7\) use generation directly. Besides adding
a member of a mixed pair as in §2, we now have the option
that x or y is the first generated position. It has no
neighbour in P and z is known. Thus that endpoint is
\(z\times v\) for some member v of L other than z,
and the remaining endpoint is then determined.

At \(R\le7\) apply
[049zw](049zw-one-exceptional-pair.md) to the pair x,y
with its rational supported pole z. Either there is
an ordinary conflict as before or some reachable ordinary
selection v blocks one of x,y, say x. This determines
\[
 x=z\times v,\qquad y=z\times x .
\]
In fact v cannot be perpendicular to z since then it
would be y.

At \(R\le3\) the other endpoint y must also be blocked
by a reachable ordinary selection. Indeed if it were
not, try selecting y. Any clash with ordinary implications
can be reversed to reach a direct block on y, as in 049zu.
A self conflict from y would require at least two ordinary
projection steps and hence four positions, since a repeated
terminal needs at least three steps. If neither conflict
occurs, 049zp fills the remaining ordinary pairs. So at
\(R\le3\) intersect the two lists of direct blocks.

## 4. The final check

When T is completely specified, include all positions
required so far and run the projection completion test of
[049zq §3](049zq-fourteen-and-beyond.md). The only bases
allowed wholly outside P are those in the initial union
and T. If at most one position besides T and the lists
already known is still undetermined, y needs a third
neighbour already on the lists or among their possible
mates. The third neighbour cannot be a mate of z. Each
new position coming from a path already has a present
mate, so another mate there would need a second support.

The [enumerator](yu_double_slot.cpp) shares the
[path generator](yu_slot_traces.hpp) and
[completion test](yu_walk.cpp). Initial basis unions and
initial mixed pairs are taken up to signed coordinate
permutations preserving P. From this directory use
the [driver](yu_double_slot.py).

~~~sh
python3 -B yu_double_slot.py walk
~~~

The table counts checks with z known, including recursive
calls to that stage, followed by submissions of T and the
number of complete lists examined in the final check. No
list fails the colouring test.

| c | Initial basis unions | Starts with z anchored | Starts without z anchored | Checks with z known | No extension selecting z | T submitted | Complete lists |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 238,885 | 6,733,626 | 63,231 | 66,073,549 | 1,270 | 161 | 17 |
| 5 | 220,870 | 15,544,505 | 144,869 | 103,775,705 | 8,465 | 421 | 117 |
| 6 | 308,654 | 18,994,131 | 309,253 | 66,134,549 | 20,021 | 1,258 | 574 |
| 7 | 453,707 | 9,047,772 | 54,047 | 41,474,118 | 14,940 | 520 | 250 |
| 8 | 47,468 | 4,432,486 | 29,975 | 10,667,242 | 5,178 | 0 | 0 |
