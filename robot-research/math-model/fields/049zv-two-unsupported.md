# Two unsupported positions are necessary

Use the notation of [049zt](049zt-anchored-positions.md).
In particular Y is the thirteen Yu–Oh rays, P consists
of Y and the terminal completions present, and Q is the
closure of P under taking common perpendiculars within X.
All rays are real, in dimension three, with every geometric
basis and perpendicularity imposed.

**Theorem, partly computer-assisted.** Suppose
\(|X|\le31,\ |X-P|\le14,\ Y\subseteq X\), and X is
uncolourable and different from Conway–Kochen.
There are at least **two distinct** positions in \(Q-P\)
on bases in Q and having no neighbour in P.

In particular the conclusion holds for any other
uncolourable completion through order 31 of a covered
seventeen-ray obstruction from
[073](../three-colours/073-seventeen-to-need-four.md).

## 1. The last three rays

Assume a unique active unsupported position x.
Keep P and delete other positions from X until every
remaining outsider is essential. By
[049zu](049zu-two-choices.md) the reduced set consists of
its closure together with a single basis of three further
rays, each having one support in that closure. The supports
are distinct and always selected in the closure by
[049zn](049zn-ten-active-positions.md). Write \(P\cup K\)
for this reduced closure. It contains x by
[049zr](049zr-three-forced-supports.md), and \(k=|K|\)
is ten or eleven.

Pad P with old terminals to \(c=15-k\), as in 049zt §1.
As there, the nineteen-position exception of
[049q](049q-nineteen-fixed-vertices.md) would already give
Conway–Kochen. Padding preserves the three forced supports.
If x acquires a support in the padding, the proof of 049zr
§2 applies. Otherwise the anchored cases are covered by
049zt, using its test for three forced supports. Indeed
all k positions are generated, x is the only one without
an old support, and at least one old position must be
omitted on every colouring, by taking a neighbour of
any supported forced selection.

Thus use the same outside basis \(T=(x,y,z)\), poles p and q,
possible mates \(m_y,m_z\), ordinary positions and initial
list L as in 049zu §§1–2. In particular \(|L|\ge2\) and
\[
 R=k-|L|-3\le6.
\]
At every stage the first positions in L record exactly the
union of all ordinary bases disjoint from P.

## 2. When x has degree two before adjoining the last basis

In the reduced uncolourable set every position of K has
degree at least three. If x has no neighbour in K other than
y and z, it must therefore be one of the three forced
supports. Every attempt at selecting y or z must fail on
\(P\cup K\).

Use both separating orientations of 049zu §§2–4 where
available. Namely, when a colouring of \(P\cup L\)
selects q but not p, try y. With p but not q, try z.
Intersect the two tables of possible positions when both
orientations are available. An ordinary conflict is also
possible in each case, and leads to a larger L. When no
orientation is available apply the generation rule of
049zu §4 directly. Once T is given, reject any known
third neighbour of x, then use the forced selections test
of 049zr with the full set P of possible omissions.

## 3. When x has another neighbour in K

We can now use the short-list test for a third neighbour of
x from 049zu §4. In exchange we have to allow all three
choices on T. For each unordered pair of possible supports
keep a set of candidate old positions which might be missing
on every colouring. This starts at P. For a candidate n,
take any colouring of \(P\cup L\) selecting n, if possible.
It cannot extend to \(P\cup K\) if n really is missing.
Several candidates may be tested with the same colouring.

The possibilities are as follows.

* If just one of p and q is selected, say q, try y as
  before. An ordinary conflict adds positions to L and
  restarts the test for the same candidates. Otherwise
  use contact with a reachable selection or a self conflict
  as in 049zu.
* If neither support is selected, try y allowing the extra
  first projection from y at q, as in 049zu §4. The table
  now allows \(R+1\le7\) positions besides y to include z.
* If both p and q are selected, the only choice is x.
  Section 4 covers its possible failures, again allowing
  ordinary conflicts.

When no colouring selects n, use generation. As soon as
T is specified, apply 049zr §2 with the current set of
candidates for an omission. All ordinary conflicts and
all completions are tested on actual rational coordinates.

## 4. A quartic for the unsupported choice

When both p and q are selected, y, z and their possible mates
are all zero. Write \(y=aA+bB\), where \(A,B\) are independent
rational vectors in \(p^\perp\). Then
\[
 z=q\times y,\qquad x=(y\cdot y)q-(q\cdot y)y.
\]
If a reachable ordinary selection v blocks x, the condition
\(v\cdot x=0\) is a homogeneous quadratic in \(a,b\).
There is no direct block by an old selection since x has no
neighbour in P.

For a self conflict project x along a sequence of unselected
old poles, using the linear projections of 049zu §2. Every
selection on this path is homogeneous quadratic in \(a,b\)
up to a nonzero scalar factor. As before a shortest conflict
path of length l needs at least \(2l-1\) new positions.
Now \(R\le6\), so \(l\le3\). A perpendicular pair of
selections on that path gives a homogeneous quartic.

The program checks that all quadratics and quartics used
here are nonzero. The quadratic test uses the discriminant,
checked by integer comparisons after a square-root estimate.
For a quartic take \(t=b/a\), testing first the roots at
zero and infinity. After removing zero factors, any rational
root expressed in lowest terms has numerator dividing the
constant term and denominator dividing the leading term.
Test each by exact division. Reversing the polynomial and
replacing t by its reciprocal if \(|t|>1\) keeps the
division intermediates small.

## 5. Verification

The [projection code](yu_slot_traces.hpp) is shared with
049zu. The [first test](yu_two_choices.cpp) uses its
forced-selection mode, while the
[second](yu_forced_support.cpp) allows a third neighbour.
Both use the [completion test](yu_marks.cpp). From this
directory run the [driver](yu_two_choices.py) as follows.

~~~sh
python3 -B yu_two_choices.py forced
python3 -B yu_two_choices.py contact
~~~

The table counts work at successive stages of the search.
In each case there are **zero** complete lists with
three forced selections.

| Case | c | Initial lists | Lists tested | Colouring trials | Reached selections | T candidates | All context visits | Complete lists |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| Forced | 4 | 8,694 | 279,842 | 517,170 | 27,957,239 | 7,572,819 | 9,711,972 | 7,560,385 |
| Forced | 5 | 16,922 | 224,990 | 562,268 | 15,203,094 | 5,563,141 | 7,602,570 | 4,342,876 |
| Contact | 4 | 8,694 | 260,689 | 1,248,804 | 62,284,208 | 99,702,488 | 157,905,678 | 44,805,257 |
| Contact | 5 | 16,922 | 316,914 | 1,514,958 | 37,973,196 | 53,833,974 | 100,730,723 | 26,036,058 |
