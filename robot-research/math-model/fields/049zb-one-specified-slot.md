# One unsupported outsider and a specified slot

Take a set of at most 31 distinct real rays containing the
thirteen Yu–Oh poles Y. Suppose x is the only outsider
without a perpendicular in Y and forms a geometric basis
with two other rays y,z. Write \(\mathcal A\) for the
following list of positions, fixed by Y.

* The twelve C positions, each completing a pair of poles.
* The 36 slots of the twelve possible outside bases with
  all three slots supported by Y.
* The 36 mates of those slots, each the cross product of
  a slot and its unique supporting pole.

These are 84 distinct positions, by
[049t §1](049t-invariant-quadrants.md#1-the-finite-positions).
The list is defined even when the remaining positions of a
basis are absent from the actual ray system.

**Theorem, computer-assisted.** If y or z is in \(\mathcal A\),
there is a colouring selecting one of the body diagonals of Y.

## 1. The possible bases

By [049za](049za-two-bases.md) assume x is on exactly one
basis. Suppose \(y\in\mathcal A\). As z has a support
\(q\in Y\), its position must be \(z=y\times q\).
Discard positions in Y, form \(x=y\times z\) and reject x
with a support. Try all 84 times 13 possibilities and identify
the unordered pair y,z up to signed coordinate permutations.
This gives 26 possibilities, three from C, ten from the outside
slots and thirteen from the mates. Even if the basis originally
giving y is absent, its field is one of \(\mathbb Q\) and
\(\mathbb Q(\sqrt5)\), so the entire new basis is in the
latter field.

## 2. Completing each possibility

For each case use [049s §§2–4](049s-dominating-yu-oh.md).
The known outside set K initially contains x,y,z and the
positions in every actual supported outside basis. Try
every subset of at most five of the twelve possible supported
outside bases, always taking unions in case of shared slots.
Reject a branch if there are additional outside bases, since
x has just one basis and the others were all included initially.

Every remaining requirement is either a whole pair at a pole
or a singleton completing a pole and a known perpendicular
ray. The same projection options as in 049s therefore apply.
The position x has no support. If selected, x can be the
source of a conflict path like any other selected outsider.
If unselected, no additional singleton can be generated from it.

For \(|K|\le4\) the checker verifies that the extendible choices
on Y selecting a body diagonal jointly cover all poles. Some
such choice leaves at most six active whole pairs, since
at most seven whole pairs are possible. Use one extension of
each choice in such a covering family and try the union of
their lists of options. For larger K at most six whole pairs
remain automatically, so one extension of any such choice
suffices. As in 049s include each possible option in K and
restart. No branch loses all the choices.

## 3. Verification

In this directory run

```sh
python3 -B yu_anchor.py
```
The [driver](yu_anchor.py) reuses the [049s checker](yu_completion.cpp)
for the ray arithmetic, full graph, propagation options and
initial data. Its `--source` option prints the expanded C++.
Assertions and signed-overflow checking are enabled. The
run visits 1,051,701 nodes in about half a minute on one core.
