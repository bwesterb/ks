# Two joined threefold stars are also impossible

**Theorem.** Eleven distinct required orthogonal triples covering 29
distinct real lines in dimension three admit a colouring if two
threefold rays share a triple. All perpendicular pairs in the union
are forbidden to receive two 1s, even those outside the required list.

Together with [023](023-two-stars-impossible.md) and
[019](../four-bases/019-no-four.md), this shows that in an
uncolourable system with eleven required triples covering at least
29 rays, **at most one ray occurs three times, and none more often**.
No search bound on smaller KS sets is needed.

## Geometry and counting

Let the common base be v,w,y, with v,w the threefold rays. They use
all four excess incidences. Each centre has two more bases with four
private leaves. Six bases are loose. There is no edge between the
two four-leaf sets, since in coordinates along v,w,y their inner
products are products of nonzero y-components.

Let m,t,u count loose bases touching v,w,y respectively, where
touching means an orthogonal pair. Disjoint bases admit at most one
cross pair, hence m+t+u ≤ 6. Assume m ≤ t. A loose base touching v
has no edges to its four private leaves, since this would be a
second pair into one of its bases. Each other loose base sends at
most two edges to these leaves. Write a for the shortfall from
12−2m edges into the four leaves, and b for the corresponding
shortfall at w. Write e for the number of unjoined pairs of loose
bases, out of 15. A join means an orthogonal pair between the bases.

## A sharper allowance at a shared ray

Apply winner selection as in [019](../four-bases/019-no-four.md).
For a shared ray the possible beaters are its extra neighbours and
its shared base mates. Write F and P for the shared and private upper
bounds in 019, with private increments A=0.0155524, B=0.002624.

For a **single** beater of a winner in any of k bases, the
probability is bounded by

    V(k) = ((k+1)G(k/(k+1)) − kG(1))/2,
    G(x) = (4/π) asin(sin(πx/4)/√2).

Indeed at height parameter x from [011](../twelve-bases/011-bowtie-bound.md)
the winning azimuths have period 1 on a circle of circumference 2.
In each unit interval their length is at most k(1−x). The beating
arc has length x ≤ 1, so the intersection has length at most
min(x,k(1−x)). Integrate against −G''(x)/2 as in 011.

If the beater is the shared mate, the winner cannot have won the
common base. Thus each centre with m extra neighbours has allowance

    C(0) = 0.02349371 ≥ V(2),
    C(1) = 0.05157350 ≥ V(2)+V(3),
    C(m) = F(3,m+1) for m ≥ 2.

This treats the mate and a lone extra neighbour separately. At larger
degrees we retain the joint bound.

The charge needed for uncolourability is at least one, whereas our
upper bound before shortfalls is

    Q = C(m) + C(t) + P(1,u) + P(4,12−2m) + P(4,12−2t)
        + P(18,54−m−t+u).

The last degree sum includes 30 from the loose joins, m+t+u from
the common base, and 24−2m−2t from the private leaves. Only these
rows have Q ≥ 1.

| m | t | u | Q |
|---:|---:|---:|---:|
| 0 | 2 | 4 | 1.00202842 |
| 1 | 1 | 2 | 1.00070460 |
| 1 | 1 | 3 | 1.00595260 |
| 1 | 1 | 4 | 1.01120060 |
| 1 | 2 | 2 | 1.01174021 |
| 1 | 2 | 3 | 1.01698821 |
| 2 | 2 | 1 | 1.00459942 |
| 2 | 2 | 2 | 1.02277582 |

Every missing pair recorded by a,b,e saves at least 2B across its
two private endpoints. When m=2 the four leaves have degree sum
at most eight, so every unit of a saves A instead of B on their
side. The same applies to b when t=2. The remaining slack is at most

    Q − 1 − 2B(a+b+e) − (A−B)(a [m=2] + b [t=2]).

## When both stars have two common saturating bases

A loose base saturates v if it meets all three of the star's leaf
pairs, including w,y. By the orbit lemma of 023 these bases lie in
one four-element orbit around v. At most two touch y. Those two
are opposite in the orbit, related by a half-turn about v. The two
positions touching w are adjacent to both positions touching y.
The same reasoning applies to w.

Consequently a,b ≥ max(0,u−2). The number of saturating bases at
v is at least t+u−a, and at w at least m+u−b. At least u−a−b bases
touch y and saturate both stars.

**Common saturation lemma.** Suppose two bases touching y saturate
both stars. If the numbers of saturating bases at v,w are r,s ≥ 3,
then

    e > 2(min(r,s)−2).

Let D be one of the two common bases. The half-turns about v,w both
take D to the other. Their product, the half-turn about y, preserves
D. Exactly one ray p of D is perpendicular to y. The other two must
be interchanged, as neither is parallel or perpendicular to y.
Put h=|p·v|² with unit representatives. Since p is perpendicular to
y, the squared heights of the three rays in D relative to the two
centres are

    v     h,     (1−h)/2, (1−h)/2
    w     1−h,   h/2,     h/2.

Here 0<h<1. For a star with these heights H,J,J, an adjacent join
in its orbit requires H=J² by the quarter-turn matrix calculation
in 023. Indeed the other possibility HJ=J is impossible. An opposite
join requires H=1/2 by the half-turn calculation.

One star has H ≥ 1/2 and hence lacks every adjacent join. This costs
at least 2(min(r,s)−2) missing joins between bases touching y and
bases touching the opposite centre. At the other star either an
adjacent join is missing too, or H=J²<1/4 there and the opposite
join between the two bases touching y is missing. In either case
we have a further distinct missing join, proving the lemma.

## Five rows and the angular loss

Keep only nonnegative slack and apply the common saturation lemma
using the lower bounds for r,s. Swap v,w when m=t to have a ≥ b.
The exhaustive arithmetic leaves the following rows.

| m | t | u | a | b | e | slack at most |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 1 | 0 | 0 | 0.00649221 |
| 1 | 2 | 2 | 1 | 0 | 1 | 0.00124421 |
| 1 | 2 | 2 | 2 | 0 | 0 | 0.00124421 |
| 2 | 2 | 1 | 0 | 0 | 0 | 0.00459942 |
| 2 | 2 | 2 | 1 | 0 | 0 | 0.00459942 |

Always t=2 and b=0, so the four private leaves at w have total degree
eight. Every leaf must have degree exactly two. Any other distribution
loses at least A−B > 0.0129 from the pooled allowance, since one leaf
then has degree below two. Also the two blockers at each leaf must
lie in different angular quarters delimited by its mates, since two
in one quarter lose more than 0.0129 by 023.

At least three loose bases saturate w. In their orbit, the squared
height c in the direction w of the ray meeting any given leaf pair
is constant. Thus a private leaf pair of height c has at least three
blockers of that height across its two leaves. Each such blocker
occupies its own quarter and saves at least

    L(c) = 2f(π/4) − f(α) − f(π/2−α),
    α = asin(√c),     f(x) = (2/π) asin(sin(x/2)/√2)

by the private polygon calculation of 023. Concavity of f makes L
decreasing up to c=1/2. We use L(1/6)>0.0032 and L(1/3)>0.0006.

In rows one, four and five both stars have at least three saturating
bases, all pairwise joined, with at least one common saturating base
touching y. For each star the three squared heights are
{1/2,1/3,1/6} by 023. The heights of the ray perpendicular to y in
the common saturating base sum to one over the two centres, so each
is 1/2. Hence a private leaf pair at w has height 1/6, saving more
than 3 · 0.0032, enough for all three rows.

In rows two and three it suffices to find a private leaf pair at w
of height at most 1/3, since 3 · 0.0006 exceeds the slack. If all
three bases saturating w are pairwise joined this follows from the
height multiset just given. Otherwise only row two applies. Its one
missing join must be between the two bases touching y, because the
two adjacent joins occur together by rotation. They cannot both
saturate v by the common saturation lemma. Hence v is saturated by
one base touching y and two touching w, all joined. The common
saturating base has its ray perpendicular to y of height at most 1/2
at v, hence at least 1/2 at w. The two remaining heights at w sum
to at most 1/2, so one is at most 1/4. This finishes the proof.

Run `python3 -B check_joined.py` from this folder to check the directed
bounds and the finite tables. The geometric steps are hand arguments.
The case of a single threefold ray and two twofold rays on 29 rays
remains outside the theorem.
