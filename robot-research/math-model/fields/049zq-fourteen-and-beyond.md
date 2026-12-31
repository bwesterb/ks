# Completing the rational outside bases at Yu–Oh

Work in dimension three over the reals. Let \(Y\) be the
thirteen Yu–Oh rays, represented by all nonzero vectors of
\(\{-1,0,1\}^3\) up to sign. Take \(C\) to be the twelve
terminal completions, represented by signed permutations of
\((1,1,2)\). Write \(Z=Y\cup C\). A set X of rays has all its
geometric bases and perpendicularities imposed. Put \(P=X\cap Z\)
and call a basis disjoint from P an outside basis.

**Theorem, computer-assisted.** Let X contain Y and have
at most 31 rays. Suppose that on every outside basis

1. the three slots have rational representatives in the
   coordinate system of Y, and
2. each slot has at least one neighbour in P.

Then uncolourability forces X to be Conway–Kochen, up to a
signed coordinate permutation.

In particular **if every basis meets P, there are no further
hypotheses**. Rays not on outside bases can start at arbitrary
real positions. The proof only has to recover their positions
when the colouring test needs them. A second result in
[049zr](049zr-three-forced-supports.md) removes some more
hypotheses when at most fourteen positions lie outside P.

## 1. Reduction

Retain P and delete other vertices while preserving
uncolourability until every remaining outsider is essential.
Each essential vertex lies in a basis and has degree at least
three, by [049zd §1](049zd-fourteen-rays.md).
Both hypotheses are inherited by the reduction.

Two perpendicular members of Z have their common normal in Z.
This follows directly by taking cross products. Thus a basis
with a slot outside Z is either an outside basis or has exactly
one pole p in P and two slots outside. Call the latter two
slots a pair at p. All remaining outsiders have supports in P,
where a support is a perpendicular ray. A pair member can
occur on several pairs, possibly also on outside bases.

Let b be the number of remaining outsiders. If \(b\le9\),
[049zn](049zn-ten-active-positions.md) rules out the system.
If \(b=18\) then \(P=Y\) and
[049s](049s-dominating-yu-oh.md) gives the result. Hence
\(10\le b\le17\). Adjoin members of C if necessary to
arrange \(c=|P\cap C|=18-b\), so \(1\le c\le8\). The
system remains uncolourable. The outside bases, supports
already present, and degree lower bounds persist. We now have
exactly 31 rays. If the padded system is Conway–Kochen, so
is X by the ray-criticality of that system.

Several finite lists are available.

* The 24 colourings of Z and their restrictions to P are
  given in 049zd. Twelve select a body diagonal of Y. Each
  body diagonal occurs in three of those twelve choices,
  each other member of Y in four, each member of C in five.
* D is the list of 72 positions outside Z having at least
  two neighbours in Z. Each has at most three. There are
  88 possible outside bases by [049zn §3](049zn-ten-active-positions.md),
  using rationality and the support hypothesis.
* Form W from D and the members of these 88 bases, also
  adjoining all their mates at poles in Z. There are
  468 positions. The list is closed under taking such mates.
  Indeed any mate outside the starting list has a unique
  support in Z, so the next step takes it back.

The nineteen fixed positions of
[049q](049q-nineteen-fixed-vertices.md) already give the
conclusion. We may reject that case whenever it occurs, using
the six placements in [049zg](049zg-two-new-bases.md).
By [049zo](049zo-four-hundred-sixty-eight-directions.md)
we may also reject systems entirely in \(Z\cup W\). Any
outsider off W belongs to a pair, and its mate is also off W.
Thus we need at least two outsiders off W.

## 2. Initial known positions

Work up to signed permutations of the coordinates on P. For
each representative, take as a known list L the union of
**all** the actual outside bases. Try every such union from
the finite list, using only bases supported by P and at most
\(b-2\) distinct positions. The empty union is allowed.
No later position can be on an outside basis.

While more than eleven outsiders remain unknown, enlarge L
by either of the following steps.

* If a remaining ray x has two or more supports in P, try
  its position in D and include it together with a mate at
  one of its supports.
* If x has just one support p and touches a member u of L,
  its position is \(p\times u\). Include x and its mate at p.

In both steps a mate already in L costs no new position. If
neither step is possible, the remaining outsiders have no
contacts with L, and each occurs on just one pair. In particular
their number is even. They may have further perpendicularities
among one another. We next show that this case always admits a
colouring.

For empty L there are six, seven or eight pairs. On average
the twelve body-selecting choices select at least a quarter
of the poles of these pairs, counting repeats. Unless there
are eight pairs with all poles body diagonals, some choice
leaves at most five pairs active, meaning that their poles are
unselected. For eight pairs use strictness of the quarter
bound at every other pole. The remaining active pairs have
at most ten endpoints and can be met by
[049zp](049zp-eleven-pair-slots.md). Their unique supports in P
are unselected. In the exceptional count some choice leaves
at most six active pairs, all at poles in Y and avoiding the
chosen body diagonal, so [049r](049r-six-independent-pairs.md)
applies.

For nonempty L there are six or seven pairs. Use the old
choices which extend over L. At every such initial step
tested, every p in P occurs in a nonempty set of these
choices. For seven pairs, the checker also verifies that
one cannot find seven poles whose sets of choices are
pairwise disjoint. Thus one can select at least one pole
out of six, or at least two out of seven counting repeats.
Again 049zp finishes.

## 3. Projection with overlapping pairs

Now let \(R=b-|L|\le11\). Take a colouring of \(P\cup L\)
extending one old choice, or report a counterexample if none
exists. The search imposes all perpendicularities and all
bases on this known set. It rejects any further outside basis
acquired after §2 started with its full list. Call selected
members of \(P\cup L\) mandatory sources. Each of the following
possible positions r is an optional source.

* If \(p\in P\) and \(a\in L\) are perpendicular and both
  unselected, then \(r=p\times a\), if present and still
  unknown, must be selected. It suffices to include a position
  once even if it is required several ways.

All other unmet bases have two unknown endpoints at an
unselected pole. By [049zp §4](049zp-eleven-pair-slots.md),
failure of this colouring to extend requires a clash of
forced selections. Indeed once propagation stops without a
clash, every unmet pair has both endpoints available and
049zp completes the selection. That lemma permits overlaps.

Here is a precise short witness even with overlaps. Start
with the mandatory sources and all optional sources present.
For every active pair \(x,y\) with both slots unknown, allow
an implication \(u\to y\) when \(u\perp x\). If two reachable
selections clash, some path from a source reaches a selection
perpendicular to a source. To see this, take the two paths to
the clashing selections and work backwards along the second.
If the last step of the second path was \(u\to y\) using x,
then a selection perpendicular to y forces x, perpendicular
to u. Repeat. This works even if a reversed step is trivial.

Choose a shortest path from any source to a conflict with
any source. With the notation

\[
 y_0,\quad x_1,y_1,\quad x_2,y_2,\ \ldots,\ x_l,y_l,
 \qquad
 x_i\parallel p_i\times y_{i-1},\quad
 y_i\parallel p_i\times x_i
\]

the selections are the y's, starting at a source, and the x's
are the blocked endpoints.

* The selected positions are distinct, since a repeated
  section could be removed. The blocked positions are
  distinct as well. If \(x_i=x_j\) with \(i<j\), one could
  force \(y_j\) directly from \(y_{i-1}\), even if the poles
  differ. Likewise \(x_j\) for \(j>1\) cannot be perpendicular
  to a mandatory source.
* Truncate at the first selection perpendicular to a previous
  selection or to a source. No \(x_j\) in this prefix can
  equal an earlier y, since that would have given a clash
  with \(y_{j-1}\) sooner. A \(y_j\) can equal an earlier
  \(x_i\) only on the last step, because of \(y_{i-1}\).
* For a last step with \(y_j=x_i\), the pole must be
  different from \(p_i\), otherwise \(x_j=y_i\). Thus
  \(x_i\in D\), and only its other supports are possible.
  Also \(i\le j-2\), since a nontrivial projection is
  nonperpendicular to its immediate predecessor.
* Every step is a nontrivial projection. Consecutive poles
  cannot be perpendicular, since together with \(y_{i-1},x_i\)
  they would form a square.

An option consists of the positions used in the prefix plus
the optional sources needed at its ends, each paid once.
The search also handles direct conflicts between sources.
An optional source clashing with a mandatory one gives a
one-position option and can then be left out of the other
searches. At a clash with an optional source the path search
also continues as if it were absent.

The formulas determine all positions by rational arithmetic
from the chosen poles and starting source. Include one option
in L and repeat. If the actual system has no colouring,
one branch stays inside it. Each step strictly enlarges L.
At a full list the checker requires a colouring or one of
the earlier exclusions. All computed branches close.

## 4. Verification

The [driver](yu_walk.py) reads the old choices, terminal orbits
and 88 bases from the earlier generators. The [common code](yu_walk.hpp)
and [search](yu_walk.cpp) use integer dot and cross products,
with division by a common divisor and sign normalization. Signed
overflow checking is enabled. From this directory use

~~~sh
python3 -B yu_walk.py walk
~~~

Any subset of the eight terminal counts can be appended as
arguments. Counts are cumulative over the terminal orbits at
each c. The first list count records starts with at most eleven
remaining slots. A walk node counts a projection recursion call,
including sources. Full lists count those which reached the
terminal colouring check after the pruning tests.

| c | Orbits | Starts | Walk nodes | Full lists |
|---:|---:|---:|---:|---:|
| 1 | 1 | 20,753 | 56,529,093 | 7,485 |
| 2 | 5 | 106,859 | 358,575,746 | 80,399 |
| 3 | 13 | 92,713 | 336,736,586 | 239,620 |
| 4 | 27 | 362,474 | 477,378,720 | 509,407 |
| 5 | 38 | 253,924 | 92,533,504 | 626,770 |
| 6 | 48 | 384,804 | 95,502,636 | 642,058 |
| 7 | 38 | 519,093 | 20,103,522 | 220,661 |
| 8 | 27 | 61,931 | 5,947,560 | 79,212 |

The terminal count zero case uses 049s directly. The theorem
does not classify configurations with unsupported slots in a
rational outside basis.
