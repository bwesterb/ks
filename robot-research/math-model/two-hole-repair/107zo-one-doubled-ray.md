# One doubled ray and three marked slots

Take **29** distinct real rays in dimension three. Give a
specified ray x weight two and every other ray weight one.
Assume that **at least 22 of the unit-weight rays** belong
to geometric bases on the given rays.

**Theorem.** There is an independent selection of weight at
least **ten**, allowing all perpendicularities. The argument
uses the comparison estimate of [077](../independence/077-ten-on-thirty.md)
and only elementary counts after the incidence bound of
[104d](../projective-incidences/104d-seventy-five-on-thirty.md).
The doubled ray need not be covered.

**Application.** In eleven distinct real bases mark at most
three slots, marking all occurrences of any marked ray. If
at most **29** distinct rays remain available, an independent
choice avoiding the marks meets at least ten bases. Indeed
[107zh](107zh-averaging-in-layers.md) already handles fewer
than three marks or fewer than 29 available rays. At equality
there are 30 unmarked occurrences, so exactly one doubled
ray. At least eight bases are intact, giving at least 22
unit-weight rays in full bases as required. This leaves only
**30 different available rays** for the three-mark question
at eleven. In particular any independent selection leaving
eleven bases and making at most three marks extends to hit
all but one whenever there are at most 31 rays in total and
the selection is nonempty.

## 1. Counting the first average

Use the notation of 107zh for the decreasing convex function

    p(d) = 1 − d f(π/d),         f(t) = (2/π) asin(sin(t/2)/√2)

at d ≥ 1 and p(d) = 1−d/2 below one. Let L be the line
through (4,p(4)) and (6,p(6)). Prices in the following table
are **millionths**. Write γ = L(5)−p(5). Use
[one_double.py](one_double.py) for the numerical comparisons,
with the directed arithmetic of 077.

| Expression | Strict lower | Strict upper |
|:---|---:|---:|
| γ | 794 | 795 |
| L(4)−L(5) | 2,623 | 2,624 |
| 30 L(24/5)−6γ−9 | −885 | −884 |
| p(3)−L(3) | 4,987 | 4,988 |
| p(7)−L(7) | 1,530 | 1,531 |
| 2(p(7/2)−L(7/2)) | 3,293 | 3,294 |
| 2(p(9/2)−L(9/2)) | −1,378 | −1,377 |
| 2(p(5)−L(5)) | −1,589 | −1,588 |
| 2(p(11/2)−L(11/2)) | −1,048 | −1,047 |

Let m count perpendicular pairs, and d the degree of x.
By 104d we have m ≤ 72. At a unit-weight ray of degree j
the winner probability is at least p(j) ≥ L(j)−γ.
If it belongs to a geometric basis the probability is at
least **L(j)**. Indeed the mates split its circle into
halves of length 90°. A half with k gaps contributes at
most k f(π/(2k)) to the loss, by concavity. Thus the
probability is at least the mean of p(2k) over the two
halves, and p(2k) ≥ L(2k) by convexity and integrality.

By [077f §§1–2](../independence/077f-counting-bases-on-one-circle.md)
we may sum these probabilities with the expected score of
x, at least 2p(d/2). Each edge counts just once at each end
in the list lengths there, since there is just one doubled
ray. The resulting lower bound on maximum independent weight
is

    30 L(2m/30) − 6γ + 2(p(d/2)−L(d/2)).                         (1)

Suppose this weight is at most nine. The last term of (1)
is above −1,589 millionths, by convexity and the table.
Each edge below 72 gives more than 5,246 millionths back,
so **m = 72**. The degree d is at least eight, since at
seven or below the last term is greater than 3,293
millionths. All other degrees are at least four. A degree
at most three would gain more than 4,987 millionths on
(1), by using p(j) at that ray.

## 2. At the degree bound

By the correction in 104d the sum over degrees j of

    11(j−5)(j−6) − 10[j=4] − 20[j=3]

is at most **150**. In fact d = 8. At d ≥ 9 the correction
at x alone would be at least 132, and at least five vertices
of degree four would be needed to keep the degree sum at
144. They each cost twelve.

Now the last term of (1) vanishes. No unit-weight degree
can be at least seven, since a gain of 1,530 millionths is
enough. The correction at x is 66, so there are at most
seven degree-four vertices. There are four more degree-four
vertices than degree-six, by the degree sum. Hence at least
**eighteen** vertices have degree five, at least twelve of
them covered.

At most four degree-five vertices can be adjacent to x.
Indeed among the eight neighbours of x the sum of their
degrees minus one each is at most 28, since different
neighbours have no common perpendicular other than x.
Each contributes at least three, and each of degree five
contributes four.

## 3. Comparisons among the unit-weight rays

At each covered unit-weight ray choose one geometric basis
to split its circle as in §1. The total slack above the
line bound on these rays cannot exceed 885 millionths.
Consequently all their halves have two or three gaps and
all their gaps exceed 8°, by the explicit estimates of
[077 §1](../independence/077-ten-on-thirty.md#1-the-first-average).
Call the former gaps long, the latter short, with targets
45° and 30° respectively. At any covered vertex of degree
five the two positions of the splitting mates are **mixed**,
having one gap of each type.

Compare the two adjacent gaps at each end of an edge
between covered unit-weight rays, making four comparisons.
At a mixed end exactly two comparisons have different types.
There are at least 2·12 mixed ends, at most four of them
on edges to x by §2. All others lie on edges to covered
unit-weight rays since the chosen mates belong to a basis.
Hence there are at least **twenty** different-type
comparisons, allowing two mixed ends on a single edge.

Use [077 §§2–3](../independence/077-ten-on-thirty.md#2-comparing-gaps-across-an-edge)
on just these comparisons. The proof there needs the gap
conditions only on the two participating circles. Each
comparison gives more than 57 millionths in combined
probability of an addition and charges of one quarter
of the tangent slack of the two gaps. No gap is charged
more than four times. The absolute strength order still
permits all these additions simultaneously in the weighted
estimate. As in 077f §3, delete each unique stronger
neighbour y of a proposed addition before applying the
weighted order estimate. This costs zero since y has
unit weight and the comparison witnesses a stronger
neighbour of y. None of the additions are deleted since
they are independent. Each gains one and all remaining
scores can only increase. In particular the doubled ray
may be the witness beating y.

Thus we recover more than 20·57 = **1,140 millionths**,
above the deficit of 885. This contradicts the assumed
maximum of nine and proves the theorem.
