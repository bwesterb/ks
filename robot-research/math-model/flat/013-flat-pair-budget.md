# A lower bound on extra pairs in every flat real KS system

Use only rays in bases. Write n for their number, T for the number
of bases, E for the orthogonal pairs outside bases, and w = 3T−n
for the number of rays in two bases. Assume flatness, so every
other ray is private to one base. If a base B contains d(B) shared
rays, put W = Σ_B binomial(d(B),2).

**Necessary condition**

    311048 E + 231628 W + 158840 w ≥ 10000000.

For each row below, L = 2w−T is the least W allowed by incidence
counting. Indeed W = L + number of loose bases + number of bases
with all three rays shared.

| rays | bases | L | E at least for W = L, L+1, L+2, L+3, L+4 |
|---|---|---|---|
| 29 | 12 | 2 | 28, 27, 26, 25, 25 |
| 29 | 13 | 7 | 22, 22, 21, 20, 19 |
| 30 | 12 | 0 | 30, 29, 28, 27, 27 |
| 30 | 13 | 5 | 24, 24, 23, 22, 21 |

Thus with 12 bases and W=L on 29 or 30 rays, the conjectured
[rule of 23](../../notebook/17-motions-and-left-field.md) holds,
since pairs minus bases minus rays is E+2T−n. This leaves flatness
open, including all these profiles if enough extra pairs occur.
This is a hand proof with [directed numerical checks](check.py).

## Winners

As in [011](../twelve-bases/011-bowtie-bound.md), with the selection
rule of [Kirchweger, Peitl and Szeider](https://doi.org/10.5281/zenodo.25687697),
select every shared ray winning some base, then the private winners
in the remaining uncovered bases. Every base is met. If two selected
rays conflict within a base, both are shared. If they conflict outside
bases, they form an extra pair. Charge the weaker endpoint. Thus
some winner is beaten by one of its m extra neighbours or, for a
shared winner, one of its z shared base mates. All probabilities use
a uniform direction, with strength equal to absolute projection.

Use units of 10⁻⁷ and let A=155524 and C=39710. A private winner
costs at most mA by 011. We claim a shared winner costs at most

    (m+z)A + (4−z)C.

Use the notation G of 011. With k=m+z arbitrary blockers the
two-base bound there is

    U(k) = ((4+k)G(4/(4+k)) − 4G(1))/2

in ordinary units. At k=2,3,4 it is bounded respectively by
2A+4C, 3A+3C and 4A in our integer units. For k≥4 this implies
U(k)≤kA in the same units since U is concave and U(0)=0.
Concavity follows from taking the perspective of concave G.

**One extra blocker.** On the azimuth circle of circumference 2
from 011, a blocker covers an arc of length u ≤ 1 and the winning
region has period 1. Hence it meets at most half the winning region,
so the intersection has length at most min(u,2−2u). Integrating
against −G''(u)/2 from 0 to 1 gives

    (3G(2/3)−2G(1))/2 < (A+2C) · 10⁻⁷.

**One shared mate.** A winning ray beaten by this mate can only
have won its other base. Thus its cost is at most A by the private
single-blocker calculation.

If m=0 use the mate bound z times. If m=1 and z≤2,
use one extra blocker and z mate bounds. For k≥4 use the general
bound. This leaves (m,z) = (2,0), (2,1) and (3,0), all covered by
U(2) and U(3). This proves the claim. Summing m gives 2E and
summing z gives 2W. The total must be at least one, yielding the
displayed inequality.

## The single-pair question in round 15

For disjoint bases the [matching rule](../../notebook/15-flat-systems.md)
chooses the winner of each. The sharp upper bound in its Claim 2
follows by partitioning the event that perpendicular rays a,b win
according to which of the two is weaker. Each half is bounded by the
exact private single-blocker probability G(1/2)−G(1)/2.
Both bounds are attained simultaneously when each pair of mates
bisects the other ray and the common normal. In coordinates a=x,b=y,
if |x|≤|y| and √2|x|≥|y|+|z| then √2|y|≥|x|+|z| automatically.
The total is 0.03110477… and gives E≥33 irrespective of T.
