# Eleven bases with at most two counting neighbours need 32 rays

**Theorem.** Suppose eleven required real orthogonal triples have no
colouring, with perpendicular 1s prohibited on their union. Suppose
every incidence has at most two counting neighbours, as in
[round 35](../../notebook/35-taking-over.md). Then either all bases are
loose or there is just one bow-tie and nine loose bases. In particular
there are at least 32 rays. This does not assume any lower bound
from enumeration.

The stability here concerns the spherical cover by **winner failure
events**. It uses both the angular and colouring conditions. For the
bare 45-degree cover of [round 21](../../notebook/21-the-covering-conjecture.md)
we do not know a corresponding theorem.

## Quantitative version

Let d(B,v) be the number of neighbours of v outside B occurring in
a required triple missing v. Put D = Σ_(B,v) max(0,d(B,v)−2).
For uncolourable families we obtain the following necessary conditions.
The last column instead assumes d ≤ 2 throughout and bounds the
probability of a successful colouring by the rule below.

| rays in union | necessary D | success probability at D = 0 |
|---|---:|---:|
| 29 | ≥ 3 | ≥ 0.0344300 |
| 30 | ≥ 2 | ≥ 0.0192079 |
| 31 | ≥ 2 | ≥ 0.0039858 |

On 29 rays, if any ray lies in at least three bases then D ≥ 6.
The bounds on D count excess incidence degrees, so one ray can
contribute more than once. [check.py](check.py) proves the numerical
steps with directed integer arithmetic. These are hand arguments with
a small finite calculation and no Lean formalisation.

## Cost of a shared winner

Choose a random unit direction. Select every shared ray with the largest
absolute projection in at least one incident base. Then select the private
winners in the bases still uncovered. If a pair selected within one base
conflicts, both rays are shared. Otherwise a conflict is an extra pair,
meaning perpendicular but missing from the required triples as a pair.
In either case its weaker endpoint wins a base but loses to a counting
neighbour of that base. Thus the union of such loss events covers every
unsuccessful direction up to a null set. See
[011](../twelve-bases/011-bowtie-bound.md) and [013](../flat/013-flat-pair-budget.md).

Use units of 10⁻⁷. For a ray in k bases write m for its extra degree,
zᵢ for the number of shared mates in base i, and z = Σ zᵢ.
Each pair of bases has at most one ray in common. Thus dᵢ=m+z−zᵢ.
We use two bounds from 011 for the event at this ray.

* Sum J(dᵢ) over its bases, where J(t) = A min(2,t)+B max(0,t−2),
  A=155524 and B=26240. This is the polygon bound with the two
  base mates included, valid separately at every incidence.
* Count the winner once against all blockers, using
  U(k,m+z) with U(k,h) = 10⁷ ((2k+h)G(2k/(2k+h))−2kG(1))/2,
  where G(u) = (4/π) asin(sin(πu/4)/√2).
  This bound integrates the smaller of the total winning and blocking
  arc lengths and is increasing in h.

For k=2, also use U(2,m)+zA since a shared mate can only beat the
ray when it wins the opposite base. In both bounds using U(2,1),
replace it by the sharper value 10⁷ (3G(2/3)−2G(1))/2 from 013.

## Proof at D = 0 for arbitrary union size

Start from an allowance 2A per incidence. The excess over a full cover
is 33 · 2A − 10⁷ = 264584. Savings below refer to the difference between
this allowance and an upper bound on the loss probability at a ray.

For k≥3, the inequalities dᵢ ≤ 2 imply m+z ≤ 2 except possibly
k=3 with all zᵢ=1 and m=0. Indeed m+z≥3 would require all zᵢ≥1,
hence dᵢ≥k−1. Outside the exception, U(k,2) saves more than 264584
for 3 ≤ k ≤ 11, by the directed check. In the exception U(3,3)
saves at least 228332. Two such rays are impossible. A shared mate
of the exceptional ray must therefore have k=2 and one zᵢ=1.

Here are conservative savings from the above bounds for k=2. For
each row substitute m=2−max(z₁,z₂), the largest possible value.

| z₁,z₂ up to order | savings at least |
|---|---:|
| 0,0 | 152221 |
| 0,1 | 231000 |
| 0,2 | 311048 |
| 1,1 | 76000 |
| 1,2 | 155524 |
| 2,2 | 0 |

In particular the exceptional case is impossible too. We now have a
simple graph on the eleven bases with one edge for each shared ray,
the edge's endpoints having degrees z₁+1 and z₂+1. Its girth is
at least five. A triangle would make three shared rays mutually
perpendicular, forcing two different bases with the same pair.
A four-cycle would give two distinct rays perpendicular to the same
two distinct rays.

An isolated edge consumes 152221 of the slack so there is at most
one. Any other leaf edge either exceeds the budget itself or costs
231000 and has a second edge at the degree-two end costing at least
76000. Degree-two vertices without leaves cannot occur either.
A component consisting of such vertices is a cycle costing at least
5 · 76000. In a component mixing degrees two and three the number
of edges between the two classes is even by summing degrees on the
degree-two side, hence at least two, costing at least 2 · 155524.

A remaining cubic component has at least ten vertices by counting
distances 0,1,2 from a vertex. Its size must be even, hence ten.
Every ray of that component has z₁=z₂=2 and m=0, so no extra edge
can touch it. It has a perfect matching. Indeed the six second
neighbours form a six-cycle by girth and regularity. Choose adjacent
vertices on it and match them to their distinct parents, match the
third parent to the root, and match the remaining four along their
path. The matching gives a colouring, and the remaining single
isolated base can also be coloured. This rules out the cubic case
and proves the theorem.

## Reproducing the quantitative version

The multiplicities of shared rays satisfy Σ(k−1)=33−n ≤ 4.
List these partitions and list the subsets of two or three shared
rays in common bases. Their bipartite incidence graph is a forest.
Otherwise a shortest cycle would use at most four shared rays,
excluded by the same uniqueness and girth arguments above. Thus
with s shared rays there are at most s−1 such subsets. Fill out the
remaining multiplicities with bases each containing just one shared
ray, then with loose bases. This gives 18, 7 and 3 distinct profiles
of (k, sorted list of zᵢ) for n=29,30,31 respectively.

For each shared ray try all m from 0 to 11−k. An extra neighbour
belongs to at least one outside base and two extra neighbours of the
same ray cannot lie in one base, since that ray would be its third
member. Keep the highest total cost at each total excess D for
shared rays. Each private ray contributes at most 2A plus B per
unit of its own excess. Thus any remaining cost needed to reach
10⁷ requires at least that much divided by B, rounded up, in private
excess. Dropping all consistency constraints between extra degrees
only enlarges the possible totals. The separate calculation at D=0
subtracts the maximum total from 10⁷ to bound successful directions.
Run `python3 check.py` from this folder to see the individual profiles.
