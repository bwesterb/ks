# Two choices at thirty rays when every basis has a neighbour

Take 30 distinct real rays in dimension three, imposing all
perpendicularities and exactly thirteen geometric bases.
Each ray is ordinary (in two bases) or private (in one).
Suppose

* every basis contains one or two ordinary rays,
* any two perpendicular ordinary rays share a basis.

**Theorem.** Two nonorthogonal ordinary rays can be chosen
to mark **at most five slots** on the nine missed bases
while leaving **at least four duplicated rays** available.
The proof of this matching statement is by hand. By
[090g](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md)
therefore some such choice extends to hit at least twelve
of the thirteen bases.

Neither criticality nor uncolourability is assumed. The
example of [090h](../matching-cuts/090h-three-repeats-fail-on-thirty.md)
shows the difficulty at just three duplicated rays. It
has three isolated bases.

## 1. Seven patterns and one sum

An ordinary ray is an edge of the graph on bases joined at
ordinary rays. There are nine edges. Edges not sharing an
endpoint give compatible choices by hypothesis. For such
a pair let ζ count other ordinary rays adjacent to at least
one choice in the perpendicularity graph. Exactly **7−ζ**
ordinary rays remain available, each appearing twice. Indeed
any ordinary neighbour of a choice is already in a hit basis
and every other ordinary ray occurs only in missed bases.

The graph is a union of four paths and possibly a cycle.
All paths have at least two vertices. Each cycle has at least
five since a triangle of bases or a square would contradict
uniqueness of common perpendiculars. Thus a cycle is possible
only with four paths of size two.

By [107u](107u-matching-two-ordinary-rays.md) at least two
different compatible pairs each mark at most five slots.
Count all compatible pairs at ζ = 4, the only way to have ζ > 3. Both
ordinary rays must be internal edges, with no common
neighbour in the line graph. In particular two lying in
the same path must have line-graph distance at least three.

| Path orders | Cycle order | Compatible pairs with ζ = 4 |
|:---|:---|---:|
| 2,2,2,2 | 5 | 0 |
| 2,2,2,7 | – | 1 |
| 2,2,3,6 | – | 0 |
| 2,2,4,5 | – | 2 |
| 2,3,3,5 | – | 0 |
| 2,3,4,4 | – | 1 |
| 3,3,3,4 | – | 0 |

Only the fourth row could lose both good pairs. Its line
graph is two isolated vertices a,b and two paths

    p – x – q,         r – y – z – s.

Write k(u) for the number of bases missing u but containing
a neighbour of u, and K for its sum over ordinary rays.
Equation (1) of 107u reads

    2K + G + D = 66.

Here G counts compatible ordinary pairs with no common
neighbour, and D is nonnegative with a contribution one
from each isolated vertex of the line graph. Hence K ≤ 32.

Suppose every compatible pair with ζ ≤ 3 marks at least six
slots. The pairs p,q and r,z and y,s each have a common
ordinary neighbour. Each needs k sum at least eight, since
this neighbour reduces the mark count by two. The three
pairs among x,a,b each need k sum at least six. All six
pairs have ζ ≤ 3. Adding gives

    K ≥ 8+8+8+(6+6+6)/2 = 33,

a contradiction. This completes the proof.

## 2. A small value of k without the hypotheses on ordinary rays

Keep thirty covered rays, thirteen geometric bases and
multiplicities one or two. Now allow full and isolated
bases and extra pairs between ordinary rays. Suppose the
system is uncolourable. If **any** ordinary ray x has
k(x) ≤ 1 there is a compatible ordinary pair leaving at
most five marks.

Indeed the family is ray-critical by
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
By [046f §1](../winner-backup/046f-both-mates-and-high-rays.md)
an ordinary ray with at most one ordinary mate needs an
extra neighbour. Thus x has exactly five private neighbours
and no ordinary neighbour. If the conclusion fails, each of
the other eight ordinary rays has k ≥ 5 and shares no
neighbour with x, by the upper bound k ≤ 5 of
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
and the mark formula in 107u §2.

Let a(v) count the neighbours of v among these eight.
Each of the eight has neighbour multiplicities summing
to 4+5 = 9. Thus

    2 Σ_ordinary a(v) + Σ_private a(v) = 72.

Only eight ordinary and sixteen private rays can have
a positive count. On the first group use
binom(a,2) ≥ 2a−3 and on the second binom(a,2) ≥ a−1.
Consequently

    Σ_v binom(a(v),2) ≥ 72−3·8−16 = 32.

But every pair among the eight has at most one common
perpendicular. The upper bound is 28. Thus even with
extra ordinary contacts the alternative of six marks
at every compatible pair forces k ≥ 2 throughout.
