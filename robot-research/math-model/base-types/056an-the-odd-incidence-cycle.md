# An odd incidence cycle with three full triples

**Hand theorem.** Prescribe a real ray x at one in dimension three.
Require at most one selection on each perpendicular pair and exactly
one on each listed orthogonal triple. Count each triple once. Drop
triples through x and discard slots orthogonal to x from the
others. Call the resulting contexts full or binary according to their size.

Suppose there are **three full contexts and at most six binary
contexts**. If the incidence graph of contexts and eligible rays
has a simple cycle using an odd number of contexts, x can be
selected.

Consequently [056al](056al-splitting-repeated-slots.md) permits
independent choices at repeated slots in any obstruction of this
size. There is also a computer-assisted route to that conclusion
via [028b](../active-audit/028b-context-search-and-rigidity.md)
and [030](../active-extension/030-seventeen-nonorthogonal.md).
Here the proof uses the elementary part of
[056ak](056ak-fifteen-binary-pairs.md) on recording angular
extremes of projections. It uses no classified graphs.

## 1. Three possible starts

By 056al §2 any odd cycle requires all three full contexts and
two binary ones. Indeed consecutive binary contexts cannot share
an eligible ray, and a cycle of three contexts is impossible.
In cyclic order the five contexts are

    ab,     bcu,     cd,     dev,     eaw.

The five joining rays a,b,c,d,e are distinct. There are at most
four **external pairs**, meaning the remaining binary contexts.

It suffices to select **any one** of u,w,v together with x while
meeting just the binary contexts. Indeed u forces a and d since
b and c are unavailable. Selecting w forces b and then d. Selecting
v forces c and then a. In each case all three full contexts are met.

Take unit representatives oriented towards x. Let h(y) = (x·y)²
and write

    p = h(b),     q = h(c),     t = h(u),     p+q+t = 1.
    s = h(e),     f = h(w) = p−s,               g = h(v) = q−s.

The second row follows from h(a) = 1−p and h(d) = 1−q. Expand x in
b,c,u. Its projections away from b and c lie on a and d respectively.
As e is perpendicular to both projections, the products

    (x·b)(e·b),     (x·c)(e·c),     (x·u)(e·u)

are respectively √s, √s, −√s. Hence

    s = 1/(1/p+1/q+1/t) ≤ 1/9.                                    (1)

Suppose for contradiction that none of the three starts works.

## 2. Two projection estimates

Write each eligible ray y as (Y,1) in coordinates with x vertical.
Use capital letters for the planar slopes. Put

    L(Y) = |Y| = √(1/h(y)−1).

Conflicts have planar dot product −1. A binary pair has slopes
T and S = −T/|T|² with |T| ≥ 1. Break ties once and call T long,
S short. The pairs are disjoint since either slot determines the
other and the original triple.

Start at one prescribed slope R. Follow arrows from R or any long
option to a different pair's long option T for which the source
conflicts with S. From R itself include all such arrows, even an
identity projection onto a coincident long slot. Every arrow is
an orthogonal projection in the plane. Between distinct pairs
it strictly shortens length. If the reached long options and R
have no conflict, select them and complete the other pairs by
their short options, which cannot conflict with each other.
Thus each start R = U,W,V gives a conflict in this construction.

Choose one incoming arrow at each reached long option, keeping
a tree from R. Lift directions to real angles starting at zero
with turns of absolute value below π/2. For two conflicting
vertices, take the paths from R. On the path ending farther in
the positive direction mark each new strict maximum starting
from zero. On the other path mark each new strict minimum.
A shared initial segment cannot mark a vertex twice.

With m marks we have, by 056ak §§1–2,

    h(r) ≤ zₘ = yₘ/(1+yₘ),        yₘ = cos(π/(m+1))^(m+1).         (2)

Indeed the positive improvements in the records and the angle
arccos(1/(|P||Q|)) at the two conflicting slopes P,Q sum to at
least π. Their cosines multiply to at least 1/|R|² since the
turn cosines telescope on each path. Apply concavity of log cos.
In particular at least two marks are needed. We use strict
upper bounds for z₃,z₄,z₅,z₆ of .201,.258,.297,.326 as in
[056ai](056ai-ten-binary-pairs.md).

**One path.** For any path from R to Y, let θ be their ordinary
unsigned separation. Count the marks in the direction in which
the endpoint lies in the lift. The sum of their increments is
at least θ. If there are at most k such marks then

    |Y|/|R| ≤ cos(θ/k)^k.                                         (3)

This is the same argument using the single path and padding with
zeros. We will apply the following two exclusions for R·Y ≤ −1.

| k | Maximum L(R) | Minimum L(Y) | Maximum L(Y) |
|---:|---:|---:|---:|
| 5 | 1.696 | 1.132 | 1.800 |
| 4 | 1.976 | 1.204 | 1.800 |

Here the columns refer to planar lengths. In either row (3)
is impossible. For k = 5, initially θ > 1.8 using the two
upper bounds. Thus (3) gives |Y|/|R| < .75. Now
|R||Y| ≤ .75 · 1.696² gives θ > 2. But

    cos(2/5)^5 < .663 < 1.132/1.696.

For k = 4, initially θ > 1.84 so |Y|/|R| < .65. Now
|R||Y| ≤ .65 · 1.976² gives θ > 1.96 and

    cos(1.96/4)^4 < .607 < 1.204/1.976.

All comparisons follow by bounding cos z from above by
1−z²/2+z⁴/24 and from below by that expression minus z⁶/720
on the displayed arguments.

## 3. Who must use all four external pairs?

Applying (2) to all starts gives t,f,g < .326. Thus by (1)

    p,q < .438,     t > .124,     p,q > .236,     s > .060.

In particular B,C are long with lengths between 1.132 and
1.800. A,D are short.

**Starting at U.** We have t < .258. Otherwise |U| < 1.696.
A path to the first of B,C reached would use at most five
arrows since there are just four external pairs. Both B,C
conflict with U, so the first row of (3) excludes this.
With neither reached, (2) with four marks gives t < .258
anyway.

**Starting at W.** We claim f < .297. In fact whenever
f ≥ .258, C is unreachable. Choose B directly from W since
w is perpendicular to a. A path from B to C would mean B
itself is obstructed by at most five pairs, giving p < .297
by (2). This contradicts p = f+s. Any path from W to C
avoiding B has at most five steps. The ray w has negative
inner product with c, since

    √f w = √p b − √s e.

Thus W·C < −1, so the first row of (3) excludes this path too.
We are left with at most five marks from B and the external
pairs, giving the claim. By symmetry g < .297.

Now

    p,q < .297+1/9,       t > .406−2s,        s ≤ t(1−t)/(1+3t).

The last inequality follows by fixing p+q in (1). Thus t > .204,
since t + 2t(1−t)/(1+3t) is increasing up to .204 and less than
.406 there. In particular |U| < 1.976 and |B|,|C| > 1.204.

* From U, if B or C is reached, follow a path to the first
  one reached. By the second row of (3) it has at least five
  marks of one sign, so it uses **all four** external pairs
  in one direction. Otherwise the conflict from U must mark
  all four external options by (2), since t > .201.
* Interchange b,c if needed so p ≥ q. Then p > .371 by
  t < .258, giving f > .258 by (1). Thus from W, C is
  unreachable and the conflict must mark **all four** external
  options and B. Use B directly from W as above.

In either conflict tree these two paths of marked vertices
can share only the starting vertex. Indeed a shared first
step would already give an obstruction from that first new
vertex, using at most three remaining pairs in the U case
or four in the W case. Its height is at least that of the
starting ray, contradicting (2). Consequently successive
steps on either arm of either start must advance strictly
in that arm's direction.

## 4. The first two external pairs

Order the external long options by decreasing length, breaking
ties arbitrarily. Call the first two P,Q. Both starts U,W must
use both options on the paths just obtained. Each arrow into
them comes from the starting ray, an earlier long option, or
possibly B for the start W.

P is projected directly from U. It cannot be projected also
from B. The short partner of P would then be perpendicular to
u,b and therefore equal c, which is long. Thus P is projected
directly from W too.

P is the perpendicular foot from the origin to the line through
U,W. It lies strictly inside the segment. Indeed

    U·W = s/(t f)−1 = q/(p(1−p))−1,

using the expansion of √f w and (1). This dot product is positive
since q > 1−.258−(.297+1/9) > 1/4. It is less than both squared
lengths by s ≤ 1/9, t > .204, f > .258 and t,f < .297. Choose
orientation so the turn from U to W is positive. Starting at U
the angles of P,W are strictly between 0 and π/2 in that order.
The angle of B is between π/2 and π since U·B = −1 and
W·B = |B|². In particular P is on the positive arm from U
and the negative arm from W. B is on the positive arm from W.

Finally consider the two immediate predecessors of Q. From U
the predecessor is U or P. From W it is W, B or P.

* The combination U,B was already excluded for P and the same
  proof applies. Any two distinct slopes among U,W,P
  represent rays perpendicular to the short partner of P. They cannot both
  project to Q, which would give a second common perpendicular.
* P,P is impossible. The step from P to Q must advance in
  the positive direction for U and the negative direction for W.
* This leaves P,B. Now Q is the perpendicular foot to the line
  through P,B. As P lies strictly between U,W and
  U·B < W·B = |B|², we have P·B < |B|². Thus the foot lies
  strictly along the ray from B towards P. In particular the
  turn from B to Q is negative. But B was on the positive arm
  from W.

All possibilities fail. One of the three starts therefore
extends to the binary pairs and finishes the required selection.
