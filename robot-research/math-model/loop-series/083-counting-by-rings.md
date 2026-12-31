# A signed sum of rings and branches for real KS systems

Use finitely many distinct real rays in dimension three. Require
one selection on each listed orthogonal triple, at most one on
each other perpendicular pair. Put one **site** on each listed
basis and each of the remaining pairs. Count k(x) sites at the
ray x. Delete unused rays. A colouring is an independent set
meeting every listed basis.

The method is a specialisation of the loop series of
[Chertkov and Chernyak](https://arxiv.org/abs/cond-mat/0601487).
Here a choice of positive local probabilities is free, at the
cost of weighting the colourings. No fixed point equation
needs to be solved. [083b](083b-reading-the-deletions.md)
recovers the distribution after **every single deletion**
from the same calculation. All the identities below are proved
directly.

## 1. The expansion

Choose numbers 0 < pₓ < 1 summing to one on every listed
basis, with sum strictly below one on the remaining pairs.
Uniform thirds always work. A point on the sphere gives a
second choice pₓ = (u·x)² for generic unit u and unit rays.

Start independently at each site. Select x there with
probability pₓ. At a pair leave both unselected with the
remaining probability. Write BₓF for the bit at site F, and
qₓ(b) for the probability of bit b at x. For a set U of
rays put

    Z(U) = E ∏_{x in U} [all k(x) bits agree] qₓ(bₓ)^(1−k(x)),

using the common bit bₓ when they agree and a zero factor
otherwise. The weight makes one variable with k independent
copies count just once. Z(U) is always nonnegative. At U = X,
it is a positive weighted sum over all colourings and therefore
vanishes exactly for a KS family.

Take any subgraph L of the bipartite graph of rays and sites,
using only incidences at rays of U. Write d for degrees in L.
A **loop** here means that d is never one. A component may
have branches. Use the empty subgraph too, with weight one.

**Exact formula.** With wₓ = pₓ/(1−pₓ) we have

    Z(U) = Σ_L W(L),
    W(L) = ∏_sites a(d) ∏_rays fₓ(d),
    a(0), a(1), a(2), a(3) = 1, 0, −1, 2,
    fₓ(d) = pₓ + (1−pₓ)(−wₓ)^d.                              (1)

In particular fₓ(0) = 1, fₓ(1) = 0, fₓ(2) = wₓ and
fₓ(3) = wₓ(1−wₓ).

To prove the formula, take an independent bit Aₓ of mean pₓ
at each ray of U. At an incidence multiply by

    1 + ((Aₓ−pₓ)/(1−pₓ)) ((BₓF−pₓ)/pₓ).

This is zero on a disagreement and 1/qₓ(b) on agreement
at b. Integrating out the A bits gives the definition of
Z(U). Expanding the product first gives one term per
subgraph. A ray contributes fₓ(d). At a site, on multiplying
d factors (BₓF−pₓ)/pₓ, all products of two or more B bits
vanish. The constant and d linear terms give (−1)^d(1−d).
This proves (1).

At uniform thirds the weight of an actual colouring S in
Z(X) is particularly simple. Put R = Σₓ(k(x)−1), m equal
to the number of sites. Every local outcome has probability
1/3, hence

    Z(X) = 3^(R−m) · 2^(−R) · Σ_S 2^(Σ_{x in S}(k(x)−1)).      (2)

## 2. A sharp bound on a single ring

A simple ring through l rays and l sites contributes

    (−1)^l ∏ₓ wₓ.

At uniform thirds this is (−1/2)^l. With squared projections
onto u the geometric mean of the magnitude over the sphere
is **4^(−l)**, for every ring. Indeed |u·x| is uniform on
[0,1] and the integral of log(t²/(1−t²)) is −log 4.

For an odd ring we have the sharp pointwise inequality

    ∏ₓ wₓ ≤ cos(π/l)^l.                                        (3)

Orient all its rays to have positive product with u. Their
unit horizontal projections vᵢ satisfy

    vᵢ·vᵢ₊₁ = −√(wᵢ wᵢ₊₁)

by orthogonality. Alternating signs on these projections
gives a spherical path ending at the antipode of its start.
The l distances sum to at least π and are below π/2 for
generic u. Apply concavity of log cos to these distances.
For equality put c = cos(π/l) and use rays at common squared
height c/(1+c) with successive azimuths differing by π−π/l.
They close because l is odd. The sharpness refers to a ring
in isolation. If a pair is required to have positive probability
of the empty state, one can take a limit when necessary.

The same proof of (3) works for pₓ = xᵀQx from any positive
semidefinite Q of trace one. In the space of real matrices
with the Frobenius inner product replace vᵢ by

    (xᵢxᵢᵀ−pᵢ I) Q^(1/2) / √(pᵢ(1−pᵢ)).

These again have norm one and the same adjacent products.
In particular, no rank assumption on Q is needed.

## 3. What criticality adds

Suppose X is ray-critical KS, with all geometric constraints.
Then Z(U) is **strictly positive for every proper U**. Indeed
choose x outside U and colour X minus x. At each site involving
x choose the bit of x separately to extend the remaining bits.
All these local choices have positive probability.

In (1) at X separate the connected component L through x.
Write V(L) for its rays and D(L) for its sites. The remaining
sum is a partition function on the unused incidences. To say
this precisely, delete the rays V(L) from the sum and omit
the sites D(L) altogether. Retain the old p values and the
marginals of the site laws on the remaining slots. Denote the
result by Z_L. It is nonnegative, by the same expansion with
the new degrees. Rays left with no sites contribute one.

    0 = Z(X minus x) + Σ_{L connected through x} W(L) Z_L.    (4)

Thus **each ray lies in a connected negative loop**. For
pₓ ≤ 1/2 throughout, negativity requires an odd number of sites
of degree two. At any ray with pₓ = 1/2 the degree must be
even for the weight to be nonzero. A negative loop can have
branches connecting two otherwise disjoint rings.

## 4. A limitation of counting simple rings

Use uniform thirds. The second column below retains the
empty term and every union of vertex-disjoint simple rings,
with signs. The third sums absolute values of **all** terms.
The full signed sums vanish exactly.

| System | Simple rings only | All terms in absolute value |
|---|---:|---:|
| Conway–Kochen 31 | −0.624927 | 29,722.56 |
| Peres 33 | −0.034499 | 8,746.44 |
| Cubic 39 | +0.122258 | 433,270.40 |

So even the **sign** of the correction from branching varies.
A bound obtained by just adding absolute values would discard
very large cancellations. A more local use of (1) is to keep
only prescribed incidences at one ray, as in 083b.

Run `python3 -B loops.py` here. [The program](loops.py)
contracts integer tables indexed by subsets of incidences,
summing over the common indices whenever two tables are
combined. Each ray table is scaled by 2^(k(x)−1) to clear its
denominators. Replacing the vertex tables by absolute values or
zeroing degrees above two gives the two columns. The inputs are
the exact [example frames](../tensor-geometry/code_counts.py).
