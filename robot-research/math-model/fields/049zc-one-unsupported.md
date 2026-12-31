# One unsupported outsider

Take any set X of at most 31 distinct real rays containing the
thirteen Yu–Oh poles Y. Suppose exactly one outsider x has no
perpendicular in Y.

**Theorem, computer-assisted.** X has a colouring selecting a
body diagonal of Y.

We impose all geometric bases and perpendicularities. If x lies
on no basis, assign it zero after using [049s](049s-dominating-yu-oh.md)
on the remaining set. If it lies on two or more, apply
[049za](049za-two-bases.md). The remaining case is one basis
\(x,y,z\). We may assume neither y nor z is in the list
of 84 positions in [049zb](049zb-one-specified-slot.md).
They then have distinct nonperpendicular single supports p,q,
respectively. Try the five orbits of unordered pairs of such
poles as in 049za §1.

## 1. Keeping the positions of y,z unknown

Use the outside bases, C positions and pairs of 049s. Begin K
with every slot of every actual supported outside basis. Try
every subset of at most five of the twelve possible bases.
K counts only outsiders and excludes x,y,z and any mates of
y,z at their respective poles. The initial exclusion of the
mates follows from 049zb. Every initial ray of K is in a known basis.
When K is enlarged below, reject branches with additional
outside bases.

Write \(\mathcal S\) for the twelve body-selecting choices
on Y. Call a choice live if it extends to \(Y\cup K\).
Store one such extension per live choice. At least three are
live since \(k=|K|\le15\), by [049z](049z-sharp-losses.md).
As in 049s the remaining supported requirements have the
following forms.

* A singleton completing two known rays, of which at least
  one is a pole. Its position is known and it is mandatory
  if present with both known neighbours unselected. These
  are C positions and mates to the outside basis slots.
* A whole pair at one pole with both endpoints outside K.
  Set aside the possible pairs containing y and z. Call
  the others ordinary pairs in this proof.

Choose a live S and orient the pair of supports. Write p for
the first support, reversing p,q and y,z throughout if needed.
Require \(p\notin S\) and try selecting y, thus leaving x,z
at zero. Any mate of y is already accounted for. If \(q\notin S\)
and the mate w of z occurs, it must be selected. Count one
step for this possible mate,

\[
                z=q\times y,\qquad w=q\times z,
\]

where equality of rays ignores nonzero scaling. A whole
ordinary pair is active if its pole is unselected.

## 2. Three ways to witness failure

The choice of S and orientation made in §4 will ensure
that the active ordinary pairs, plus the step to w if needed,
number at most five. Start with the following sources.

* The selected outsiders in K and the required singletons
  which actually occur. These are known sources, with
  prospective singletons optional in the search.
* The selection y, and w if needed.

Whenever a selected ray v blocks one endpoint c of an unmet
active ordinary pair at a pole u, force the other endpoint d.
The positions are determined,

\[
                 c=u\times v,\qquad d=u\times c .
\]

After exhausting these steps without a conflict, the remaining
pairs have both slots available. By [049r](049r-six-independent-pairs.md)
they can be met, since their poles omit the selected body
diagonal. This would give a colouring of X.

Thus for an obstruction some path witnesses a conflict.
Use [049s §3](049s-dominating-yu-oh.md#3-generating-new-positions).
The forced selections form a forest, and a conflict is either
within a tree or between trees. Follow one branch out and the
other backwards. Reversing is valid because blocking d forces
c perpendicular to v. The resulting path uses distinct
ordinary pairs and either ends perpendicular to a selection
already on the path or reaches a conflict at a second source.
There are three possibilities.

1. **Known sources only.** Include in K the path's ordinary
   pairs and any optional sources needed at its ends. This
   is exactly a propagation option of 049s. It adds at least
   one new position. Continue with x,y,z still outside K.
2. **One known source and one of y,w.** Orient the path from
   the known source to a selection v perpendicular to y or
   to w. Recover y as \(p\times v\) in the former case. In
   the latter case recover \(w=q\times v,\ z=q\times w,\ y=p\times z\).
   The positions x,y,z are now determined. Include them,
   the ordinary pairs used, w if needed, and the optional
   source if used. Finish by §5.
3. **Only y,w.** Start the path at y. A conflict internal
   to the tree rooted at w can be reached by prepending the
   step from y to w. If the two trees conflict, follow
   the path from y up to a selection v perpendicular to w.
   Append one step at q, going from v through w to z, which
   is perpendicular to y. In either case just one step at
   the pair z,w is needed. Thus the path starts at y and
   ends perpendicular to an earlier selection on the path.
   Section 3 recovers its positions from a quadratic.

In all cases a path of length zero from a known source is
allowed. A selected pole cannot block an active ordinary
pair, because its endpoints have only their designated pole
as support. Nor can a selected pole block y or a required w.
A mandatory selection in K conflicting with an earlier path
step, or a conflict with an earlier selection on the path,
gives an immediate shorter option. A conflict with an optional
source must also be explored as if that source were absent.

## 3. Quadratic equations for the third case

Use integer vectors \(h,j\) spanning \(p^\perp\). Write
\(y=s h+t j\) with \([s:t]\) projective. A step at u acts
linearly on a selection v,

\[
                    L_u(v)=u\times(u\times v).
\]

A path of l steps has selected vectors \(v_i=A_i s+B_i t\)
for \(0\le i\le l\), starting with \(v_0=y\).
The conflict \(v_l\perp v_i\) gives the equation

\[
 (A_l\cdot A_i)s^2+
 (A_l\cdot B_i+B_l\cdot A_i)st+
 (B_l\cdot B_i)t^2=0 .
\]

Enumerate every such path of at most five steps, in both
orientations of p,q, requiring the pole at each step and the
starting pole to be unselected in some common choice of
\(\mathcal S\). Consecutive poles must be distinct and
nonperpendicular, as must the poles at the two ends of the
conflict. Perpendicular poles would make a square. With
identical poles the two selections would be mates at the
same pole. That would repeat a pair, or use the pair at y
which is already satisfied. The pole of \(v_0\) in these
conditions is p. Consecutive selections along a projection
are nonperpendicular, so only \(i\le l-2\) is needed.

**Nonzero polynomial.** Try all real roots, including at
infinity. Recover y,z,x and the endpoints at every step
up to a first conflict. Omit any overlap with z from the
extra cost of its pair. The other endpoints on actual
paths are distinct and outside the three initial positions.
Require the prescribed unique supports and the absence of
a support for x. Check also the exclusions of 049zb at y,z.
For each set of positions so obtained, finish by §5. This
part can be done **once for all K**, trying all sets of
supported outside bases disjoint from the recovered
positions, within budget. The disjointness holds since
every ordinary pair used here has both slots outside K,
and the remaining positions are x,y,z and possibly w.

**Identically zero polynomial.** This does occur, so the
absence of an equation cannot just be ignored. In every
such case there are exactly five steps using five distinct
poles. For any one starting support p and old choice S there
is at most one unordered set \(J(p,S)\) of the five step
poles producing an identity. Both facts are tested directly
during enumeration. We arrange that such a path cannot
occur in at least one of the trials made on K.

## 4. Finding a usable old choice and orientation

The two possible mates of y,z cost one position apiece.
Suppose the indicators of their presence are i,j.
The ordinary pairs consume two each. Thus the number of
ordinary pairs is at most

\[
                    \left\lfloor\frac{15-k-i-j}{2}\right\rfloor .
\]

This estimate ignores possible remaining C positions and
singletons at K. For a live S and orientation starting at y,
the step count h to be allowed is the number of ordinary
pairs at unselected poles, plus one if the mate of z is
present and q is unselected.

A trial of S in this orientation with limit L is sufficient
when all these tests pass.

* The starting support p is unselected and \(h\le L\le5\).
* If \(h=5\) and \(J(p,S)\) exists, its five poles are
  **not** contained in the set of available active step
  poles, including q if the step to w is available.

At \(k\ge5\), use \(L=\lfloor(16-k)/2\rfloor\), which
accounts for one step possibly costing just one. The checker
chooses one live S and an orientation with the starting pole
unselected, requiring \(J(p,S)\) absent if \(L=5\).
It verifies that such a choice is always found.

At \(k=0,3,4\), enumerate the two mate indicators and every
multiset of poles for the maximum number of ordinary pairs
given by the displayed formula. Smaller multisets are covered
by padding with arbitrary poles. Removing poles can only
decrease h, and cannot create an available identity at a
fixed h of five. For each such scenario and each eligible
choice of S and orientation, store h, with value six used
for an ineligible choice. Greedily choose trials covering
the scenarios by the two tests above. This uses only the
mask of live choices on K, so the result may be cached.
A trial may be chosen again with a larger L. In that case
retain the larger limit. The checker verifies that every
scenario is covered. No optimality of the trial list is
required.

For each trial use its one stored extension of S on K.
A projection from a known source at depth \(a\le L\) may
reach y. Reaching w this way requires \(a+1\le L\).
For failures solely from y,w use §3. Since for any actual
obstruction some trial is sufficient, it must appear in
one of the three searches in §2.

## 5. Once the positions are known

The new K now includes the entire basis \(x,y,z\), every
supported outside basis, and any positions used in the
witness so far. Its size is at least four. A known-source
path needs at least one position beyond x,y,z, even if its
only source is optional. A path from §3 uses at least two
steps. Any ray used in K lies in a basis on \(Y\cup K\).
Discard a branch with any additional outside basis.

The completion procedure of [049zb](049zb-one-specified-slot.md)
now applies without change. At four outsiders verify that
the live choices jointly cover all poles. Some choice leaves
at most six active whole pairs. At five or more outsiders
the count is automatic. An extension selecting x may start
paths from x itself. This matters because a failure after
prescribing x zero need not be an actual obstruction.

The arithmetic also allows the field from §3. A root is
rational or in one real quadratic field
\(\mathbb Q(\sqrt D)\). Use D=5 if that is the field
obtained. This is recognized by the discriminant being
five times a square. Otherwise a nonsquare discriminant
may be used as D without squarefree reduction. In each
individual branch only this one field and
\(\mathbb Q(\sqrt5)\) can occur, since later cross products
are always taken with rational poles. Store a ray as
\(a+b\sqrt D\) in one field, with first nonzero coordinate
rational and positive, and the six coefficients coprime
integers. Use the same field tag for every rational
position. Distinct irrational fields in one branch have
linearly independent product basis
\(1,\sqrt5,\sqrt D,\sqrt{5D}\), so all four dot product
coefficients must vanish for perpendicularity.

## 6. Verification

In this directory run

```sh
python3 -B yu_single.py
```
The [driver](yu_single.py) assembles the [new routines](yu_single.inc)
with the graph and known-source option routines of
[049s](yu_completion.cpp). Use `--source` to print the expanded
C++. Assertions and signed-overflow checks are enabled. Two
optional integer arguments give a half-open range of stages
within 0 through 9. Stages 0–4 are the searches from §3.
Stages 5–9 cover the other two types of failure and check
the choice and orientation rule. The first two pole labels
are zero-based indices in lexicographic order of primitive
height-one representatives with first nonzero entry positive.

| Stage | p,q | Distinct sets from §3 | With outside bases | Completion nodes |
|---:|:---:|---:|---:|---:|
| 0 | 8,11 | 47,716 | 1,407,636 | 1,990,541 |
| 1 | 8,12 | 54,456 | 1,656,390 | 2,380,383 |
| 2 | 9,11 | 44,250 | 1,250,188 | 1,749,687 |
| 3 | 11,12 | 50,736 | 1,541,916 | 2,195,509 |
| 4 | 10,12 | 57,760 | 1,823,012 | 2,607,681 |

In the second search test each of the 1,586 initial sets
of supported outside bases. Within one such set merge
repetitions of K when \(k\le12\). Here is the count of
nodes after checking the number of outside bases, then
the calls to start §5, then all nodes of §5 including the
starts.

| Stage | p,q | K nodes | Calls | Completion nodes |
|---:|:---:|---:|---:|---:|
| 5 | 8,11 | 35,137 | 3,412,654 | 8,978,628 |
| 6 | 8,12 | 37,538 | 3,740,635 | 11,250,445 |
| 7 | 9,11 | 36,783 | 3,400,091 | 7,722,513 |
| 8 | 11,12 | 34,388 | 3,303,774 | 8,722,606 |
| 9 | 10,12 | 38,137 | 4,160,418 | 11,530,606 |

No violation survives. Thus through order 31 a counterexample
to the Yu–Oh classification beyond 049s must contain at least
two unsupported outsiders.
