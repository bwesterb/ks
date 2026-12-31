# Thirty rays to need four colours twice

Use distinct real rays in dimension three. Covered means
each ray belongs to a perpendicular triple of the family.
An obstruction here is any subfamily with no proper
three-colouring of its perpendicularity graph. The obstruction
itself need not be covered.

**Theorem, partly computer-assisted.** The minimum size of
a covered family containing two disjoint obstructions is
**30**. At 30 there are **90** families up to orthogonal
transformation, described explicitly below. Every one has
four rays of degree two.

**Further conclusion at 31.** A covered family of 31 rays
containing two disjoint copies of Yu–Oh has at least three
rays of degree two. This is sharp.

## 1. The equality cases

Write Y for the thirteen rays represented by nonzero triples
from \(\{-1,0,1\}^3\). Take
\[
 t=\sqrt2 \text{ or }-\sqrt2,\qquad v=(t,1,2t-3),\qquad
 R=\frac{2vv^\top}{v^\top v}-I.
\]
Start with the disjoint copies Y and RY. The four rays
uncovered in their union are
\[
 (1,\pm1,1),\qquad R(1,\pm1,1).
\]
For each of the four, choose one of the three coordinates
in **its copy's own axes** and multiply it by \(-2\).
Adjoin that new ray. All \(3^4=81\) choices work for each
sign. The only identifications for fixed t are by exchanging
the two copies. This gives
\[
    2(81+9)/2=90
\]
families. The two signs give conjugate geometries with the
same perpendicularity graphs for corresponding choices.

## 2. Necessity

In a covered family of at most 30 minimise the two
obstructions separately. By [049zzd](049zzd-uncovered-fifteen.md)
the only possible orders below sixteen are 13 and 15,
with Yu–Oh the only one at 13. The larger of the two minimal
obstructions has at most 17 rays. Use
[049zzg](049zzg-disjoint-fifteens.md),
[049zzh](049zzh-twenty-four-sixteens.md) and
[049zzi](049zzi-seventeen-critical.md). These leave only
two disjoint copies of Y. Those three exclusions require
coverage of the ambient family alone.

Use §§1–3 of [049zze](049zze-two-yu-oh.md), also requiring
just coverage. Recall its calculation with the two copies
forming U. Among the uncovered bodies F of U, take all
common normals of pairs outside U, giving a list S.
Write J for the members of S present, put \(W=U\cup J\)
and let \(F'\) list the members of F still uncovered in W.
Every member of \(F'\) needs at least one further ray,
and no further ray can meet two members of \(F'\)
at right angles. Thus
\[
  s=31-|W|-|F'|\ \ge\ 31-|X|.
\]
For disjoint copies the table in 049zze gives \(s\le1\).
Exactly two relative positions allow \(s=1\). These are
the two signs of §1, each only with \(J=\varnothing\).
They have the stated four uncovered bodies. This also
proves the lower bound 30.

At order 30 the four new rays must each cover a different
body of F and must do so with a partner in U. Each body
has just the three possible partners in its own copy.
The resulting options are precisely those in §1. The twelve
possible new rays are distinct. Each chosen ray has degree
two in the completed family, and every member of either
copy has degree at least three.

## 3. Counting up to isometry

For every basis of each completed family check whether it
is the central coordinate frame of a Yu–Oh copy. Relative
to that basis the list of squared cosines must include
two occurrences of each permutation of \((0,1/2,1/2)\)
and four of \((1/3,1/3,1/3)\). These counts also suffice,
since they exhaust the available projective sign choices.
Exactly two frames qualify, so every isometry preserves
or exchanges the indicated copies.

The orthogonal symmetries of one copy are the signed
coordinate permutations, since the centre frame in that
copy is unique. The signed permutations preserving RY are
just \(I,-I\), and none sends the second copy for one sign
to the second copy for the other. The involution R exchanges
the given copies, so these checks suffice even allowing
interchange. This gives the count in §1.

## 4. One more ray

Now assume there are 31 rays and two disjoint Yu–Oh copies.
If \(s=0\) each remaining ray is specified by a body in
\(F'\) and one of its neighbours in W. Test all such
lists for coverage and the number of degree-two rays.

If \(s=1\), again \(J=\varnothing\). Assign a covering
basis to each of the four bodies. The four assignments
use disjoint sets of new rays.

* With four single additions we have a family of §1 and
  one further ray. This last ray must complete a
  perpendicular pair in the thirty.
* Otherwise exactly one body p uses two new rays x,y.
  Write V for U with the three single additions. If
  neither x nor y touches \(V-\{p\}\), all five new
  rays have degree two. Otherwise take a further neighbour
  q in V of, say, x. This fixes \(x=p\times q\) and
  \(y=p\times x\).

The remaining tests are finite. The table counts covered
records including repetitions, for each sign separately.
The third relative position only allows \(s=0\).

| Position | Case | Three degree two | Four degree two | Five degree two |
|---|---|---:|---:|---:|
| Either sign, per sign | \(s=0\) | 0 | 252 | 0 |
| Either sign, per sign | Single additions | 0 | 0 | 1,458 |
| Either sign, per sign | One double, further contact | 288 | 1,350 | 0 |
| Third position | \(s=0\) | 0 | 9 | 0 |

## Reproduction

Run [critical_thirty.py](critical_thirty.py) in this
directory with Python 3 and assertions enabled.

    python3 -B critical_thirty.py

The checker imports [two_yu_oh.py](two_yu_oh.py) for the
relative positions and exact arithmetic. It identifies the
two order-thirty positions by direct signed permutations.
Allowing transposition of the relative matrix in the
enumeration does not affect that test because both R are
symmetric.
