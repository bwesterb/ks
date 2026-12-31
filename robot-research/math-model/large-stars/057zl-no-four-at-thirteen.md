# Four occurrences require at least fourteen geometric bases

**Theorem, computer-assisted.** Every uncolourable family of at
most thirty distinct real rays in dimension three satisfies the
following bounds on multiplicity in its geometric bases.

| Number of geometric bases | Order | Maximum multiplicity |
|---:|:---|---:|
| 12 | through 29 | 2 |
| 12 | 30 | 3 |
| 13 | through 30 | 3 |
| 14 | through 30 | 4 |
| 15 or more | through 30 | 5 |

In particular the bound **r(v) ≤ T−10** holds except possibly
at twelve bases on 30 rays. Here T and r(v) count all
geometric bases and those through v respectively. No
criticality assumption or requirement to impose all geometric
constraints is needed for these conclusions.

By [056x](../base-types/056x-twelve-through-thirty.md)
one needs at least twelve geometric bases. The additional
upper bounds to check are at T = 12 through 29, at
T = 13 without criticality and at T = 14. For T = 14 use
[057zk §6](057zk-two-large-stars.md). The other rows use
[027c](../zero-arcs/027c-nine-required.md) and
[030c](../active-extension/030c-eighteen-nonorthogonal.md).

## 1. Three occurrences at twelve bases through order 28

Pass to an inclusion-minimal uncolourable subset, imposing
all geometric constraints. At T = 12 this keeps every
original basis by 056x. Suppose X occurs three times.

By 057zk §6, the order must be 28. Write wings for bases
through X. All other rays have multiplicity one or two.
Call these private and ordinary respectively. There are no
extra neighbours of X, and exactly three of its mates
are ordinary. These three mates must be on three separate
wings by [057zj](057zj-eight-off-frame.md), since the
multiplicities in any basis sum to at most six.

The nine bases away from X consist of six untouched triples
and three cuts, each with a mate of X and two active rays.
Here active means distinct from and nonorthogonal to X.
The 24 active slots use 21 distinct rays, including just
three ordinary active rays.

### Removing a private wing from case G

These are precisely the data of case G in
[057zi §§3–5](057zi-thirteen-bases.md) with one fewer wing.
That case had four wings, three of the form (X,Y,Z) with
Y ordinary and Z private and one with two private mates.

Choose an (X,Y,Z) wing with the most ordinary active mates
of Y, then the greatest k(Y)+k(Z) to break ties, using the
notation of 057zi. Use that wing as the coordinate axes.
The number of bases disjoint from the axes is eight. The
side counts are two at X and one or two each at Y,Z by
057zh as in 057zi. All incidences, octant data and sign
tests in the **frame generation** in 057zi are unchanged,
except for the one fewer pair of unused normals at X.

For clarity one can add a formal unused pair of normals at X
solely for this generation. This creates only the triangle of
its wing, and neither its normals nor its wing participates in
the side or interior assignments. Any signs of the pair can
be obtained by naming its two members. The initial comparison
of ordinary active mates in the choice of frame involves
only the other three wings. Thus the original generator covers
the current case after removing the unique wing containing
two private mates. No geometric or uncolourability hypothesis
on this enlarged family is used.

### Contact tests

Apply the 057zi §4 tests on the nine bases. These tests are
unchanged. In particular with X of multiplicity three the
[056ar](../base-types/056ar-transferring-nine-bases.md)
inequalities still have right sides 8 and 5+ε. In a cut
(h,v,w) with r(v)+kₐ(v) = 6 the final count at h is now

    r(h)+k(h) = 3+r(v)+r(w) ≤ 6,

again giving r(v)+r(w) ≤ 3. The proof of at most one low
cut uses only the nine bases, three shared active rays
forming a forest, and the fact that every wing touches the
mate of X in a cut.

Apply the full search of 057zi §6 with twelve bases. Thus
use r(v)+k(v) ≤ 6 and k(u)+k(v) ≤ 8 at extra pairs.
For Rule B the initial term in the count of entirely
interior bases is eleven. Compare the chosen wing with
the other two wings at X. The sum of the contributions of
its basis mates to k(Y)+k(Z) before extra contacts is
five plus the number of ordinary active mates of Y.

Run [three_wings.py](three_wings.py) in this directory with
assertions enabled and a C++20 compiler.

```sh
python3 -B three_wings.py
```

The 22,062 signed frames require 19,625,689 nodes. No
terminal contact graph remains for the interval test.

This excludes the order-28 case.

For order 29, a ray-critical subset again keeps every basis.
If smaller it is covered by the preceding argument, and if
of order 29 apply
[056ag](../base-types/056ag-flatness-at-twenty-nine.md).
In both cases every ray occurs at most twice.

## 2. Four occurrences at thirteen bases

Suppose now that X occurs four times and T = 13.
By 057zk §6 the order is thirty and X has exactly
three ordinary mates and no extra neighbours. All other
rays occur at most twice. By 057zj no two ordinary mates
share a wing, since the total multiplicity on a basis
is at most seven. Every ray belongs to a basis. Indeed
the nine bases away from X already require 21 distinct
active rays by 056ar, exhausting the thirty rays together
with X and its eight mates.

Pass to a ray-critical uncolourable subset. It must lose
exactly one geometric basis by 056x and
[057zi](057zi-thirteen-bases.md). The lost basis must
be a wing, by 027c at twelve bases. Thus X still occurs
three times.

If the lost wing had two private mates the remaining order
is 28, contradicting §1. Otherwise it had just one private
mate, and we have 29 rays, two ordinary mates of X on
separate wings and an extra neighbour of X, the formerly
ordinary mate on the lost wing. This is impossible by
[056af](../base-types/056af-three-sides-and-two-ordinary-mates.md).
This proves the remaining bound.
