# Twenty nonorthogonal companions at every real ray

**Theorem, computer-assisted.** Let X be any direction and U any
finite uncolourable family of distinct real rays in dimension three.
At least **twenty rays of U lie outside X and X⊥**. There are no
hypotheses on order, criticality or number of bases. X may be absent.

Equivalently, start with at most nineteen rays outside a plane and
its normal. We can add the normal and any finite set of rays in the
plane and still colour the whole family, requiring every geometric
basis and forbidding selection of a perpendicular pair.

For X in a family of order N this gives

    2r(X) ≤ d(X) ≤ N−21,

where d counts all perpendicular neighbours and r counts geometric
bases through X. Each such basis uses two distinct neighbours,
shared with no other basis through X.

| N | Maximum allowed degree | Maximum allowed multiplicity |
|---:|---:|---:|
| 26 | 5 | 2 |
| 27 | 6 | 3 |
| 28 | 7 | 3 |
| 29 | 8 | 4 |
| 30 | 9 | 4 |
| 31 | 10 | 5 |

In particular fivefold rays are impossible through order 30.
At 29 a fourfold ray and at 27 a threefold ray have no further
perpendicular neighbours. Through 26 the family would be flat,
so the flat calculation of [048g](../frame-budget/048g-twenty-six-rays.md)
and the earlier lower orders suffice for a lower bound of 27.
This gives no exclusion of an entire new order by itself.

## 1. Two ways to colour the pole

Impose all geometric bases and pairs. Adjoin X if absent.
Call the rays in X⊥ horizontal and those outside X and X⊥
active. There are at least nineteen active rays by
[030e](030e-nineteen-companions.md). Suppose there are nineteen.

Giving X one fixes every horizontal at zero. A basis missing X
is either an active triple or consists of two active rays and
their horizontal normal. The latter requires one selection from
an orthogonal pair spanning X. Keep all t active triples and a
minimal sublist of k such pairs for which no independent
selection meets all the requirements. The pairs form a matching.
By [030f](030f-all-nineteen-are-essential.md) deleting any active
ray permits a solution, even if further horizontal rays are
added. By [030i](030i-twelve-at-any-order.md),

    k ∈ {5,6,7},           t+k ≥ 12.

As in [030h §2](030h-eleven-at-equality.md), minimise the extra
active perpendicularities needed for the contradiction. Search
all bare diagrams, then cover their transversal rows by extra
perpendicularities subject to the same deletion and geometry
tests. The first stage uses a formal horizontal normal for each
pair. Two such normals may coincide.

Now give X zero. The surviving diagrams no longer prescribe all
the constraints, so use the extension test of
[030g §3](030g-ten-at-equality.md). Any active pair spanning X may
be relevant, including pairs on vertices not yet matched.
For each candidate independent selection S meeting the active
triples, a missed pair of this kind requires its normal at one,
and a horizontal neighbour of a selected ray is forced to zero.
A horizontal perpendicular pair must have complementary values.
If no conflict occurs, the remaining horizontal choices can be
made independently on each pair or singleton. In particular
one can add all possible pair normals temporarily and later
restrict a successful colouring.

The point of the second test is that **one and the same placement
must obstruct every S**. For each S form the row of possible
conflicts of 030g. Suppose every row is hit. Add the incidences
for the chosen events together and refute by exact necessary
conditions. No previous restrictions on smaller diagrams are
used in this extension search.

## 2. Results

| k | Bare diagrams | Cover nodes | Passing deletions | Surviving | Grouped | Extension nodes |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 8,724,172 | 3,917,125,900 | 166,874,881 | 2,361 | 2,358 | 17,127 |
| 6 | 8,785,438 | 5,432,074,652 | 129,559,903 | 3,759 | 3,758 | 38,989 |
| 7 | 4,567,231 | 2,421,176,347 | 25,882,355 | 1,216 | 1,216 | 17,508 |

The survivors before grouping split as follows.

| k | 12 requirements | 13 | 14 | 15 |
|---:|---:|---:|---:|---:|
| 5 | 1,724 | 469 | 168 | 0 |
| 6 | 1,599 | 1,782 | 372 | 6 |
| 7 | 335 | 776 | 78 | 27 |

The ordinary simultaneous test closes all but five grouped
diagrams, three at k = 6 and two at k = 7. For these use
`strengthen` in [above_ten.py](above_ten.py). Test each individual
conflict before branching and remove an event only when its
necessary incidences are impossible. Retain the inclusion-minimal
rows, since hitting one also hits its supersets. Repeat the
simultaneous test after these reductions, increasing the interval
depth for individual events through 1, 4, 12 and 24 as needed.
This closes every remaining diagram. Hence there is no placement
with both values of X obstructed.

## 3. Replay

Use Python 3 with assertions enabled and a C++20 compiler.
For the full check, including the classification, run here

~~~bash
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
python3 -B above_ten.py 12 5 6 7
~~~

For just the grouping and extension steps, run

~~~bash
TMPDIR="$HOME/tmp" python3 -B above_ten.py 12 5 6 7 \
    --logs active19-5.xz active19-6.xz active19-7.xz
~~~

The three files contain all first-stage survivors. They are
intermediate results. Rechecking completeness requires the full
command. The classifier source is unchanged from 030i. The
calculation restarted at bare diagrams 7,040,000, 6,320,000 and
4,400,000 respectively, numbered from one. The prefixes stop just
before those indices, and all overlapping output bytes agree.
For k = 6 we distributed diagrams 7,020,000 through 8,785,438
over 256 residue classes, checking each count and the combined
multiset of survivors. The logs use −1 for the unused count of
minimal covers because the restart counters omit that statistic.
