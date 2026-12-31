# A local identity for the colourings after a deletion

Use the sites and positive local probabilities of
[083](083-counting-by-rings.md). Require all geometric bases.
Assume ray-critical uncolourability. Separate all the copies
of a ray x while leaving every other ray glued, as in
Z(X minus x). Normalise these weights to a probability law.
Outside x one gets exactly the colourings of the deletion,
all with positive probability. Write πₓ(y) for the probability
of selecting y under this law.

**Local identity.** Suppose x is private, meaning on just one
basis F. Take any extra pair xy. Among the loops in 083 sum
just those using **exactly F and xy at x**, obtaining Rₓᵧ.
Then

    Rₓᵧ / Z(X minus x) = (pᵧ − πₓ(y))/(1−pᵧ).                (1)

Thus the sign is determined by the change in frequency of
one particular blocker. On the right every deletion colouring
counts with a known weight. On the left the subgraphs use the
original system. The other incidences of x are absent from
each summand. In §3 we apply (1) with a geometric choice of p.

## 1. Opening one ray

Let N be the set of sites at x. Instead of the ray table
fₓ(d) in 083 take an arbitrary function on subsets of N.
The contraction now has the form

    Σ_{J ⊆ N} table(J) Aₓ(J).

For ordinary tables, a subset J means the exact incidences
used at x. The coefficient includes every factor except
the one at x. From the proof of 083,

    Aₓ(∅) = Z(X minus x),
    Aₓ(J)/Aₓ(∅) = E ∏_{F in J} (BₓF−pₓ)/pₓ,                  (2)

where the expectation is for the separated law above. Indeed
expanding on all other rays and inserting just these factors
at the sites of x gives precisely the coefficient in question.
The bits are binary, so these moments recover the entire
joint law of the local bits by an invertible linear change
of basis on each bit.

On a basis through x the bit is one exactly when neither
mate is selected. On an extra pair xy the bit is forced to
zero if y is selected. Otherwise its conditional mean is
pₓ/(1−pᵧ). Hence

    Aₓ({xy})/Aₓ(∅) = (pᵧ−πₓ(y))/(1−pᵧ).                       (3)

For private x, its unique basis F is always missed on the
deletion. Otherwise one could restore x at zero, contrary to
uncolourability. Thus BₓF = 1 always. Using (2), multiplication
by fₓ(2) = pₓ/(1−pₓ) cancels the extra factor for F, giving
(1). The coefficient in (3) allows x as a leaf. Formula
(1) uses only subgraphs without leaves.

For completeness, to read any y different from x, even a
non-neighbour, force the empty incidence set at x and replace
the factor fᵧ(d) by **pᵧ for every d**. The resulting sum is
πₓ(y) Z(X minus x). Indeed in the proof of 083 one now
requires Aᵧ = 1, for which the normalised factor on the
ray side is one. Here degree one at y is allowed.

## 2. Weighting the deletion colourings

At uniform thirds the weight of a set S of selected rays
after deleting x is proportional to

    2^(Σ_{y in S}(k′(y)−1)),

where k′ counts sites in the deletion. To see it, a basis
through x becomes an extra pair, still with the uniform local
law. An extra pair xy incident to x leaves one unconstrained
copy of y of mean 1/3 and integrating this copy changes
the exponent at y by one. Now use 083 (2) on the deletion.
In particular the law need not be uniform on its colourings.

The [integer check](loops.py) reads all Aₓ simultaneously by
differentiating the binary tensor contractions in reverse order.
Each contraction is just a sum of products. For an independent
check it enumerates all the deletion colourings including
choices on uncovered rays. It verifies (2) for **every** J at
**every** x, including its normalisation. The code keeps the
integer scales of 083 and sums both possibilities of a free bit.
On an unblocked extra pair they are equally likely at thirds.

| System | Deletion colourings | Private x, extra xy | Rₓᵧ < 0 | Rₓᵧ = 0 | Rₓᵧ > 0 |
|---|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | 350 | 32 | 32 | 0 | 0 |
| Peres 33 | 936 | 48 | 48 | 0 | 0 |
| Cubic 39 | 5,910 | 75 | 72 | 0 | 3 |

The last four columns use ordered pairs, allowing the same
extra pair at two private ends. Both small examples have
πₓ(y) > 1/3 for every such pair. The third has three
exceptions. Compare [068](../deletions/068-who-can-be-one.md)
for support without weights.

## 3. A connected subgraph through a prescribed basis

**Theorem, by hand.** At a private ray x take the extra
neighbours y in x⊥ and count them by m. Write αᵧ for their
angles modulo π in this plane. If

    m − |Σᵧ exp(2iαᵧ)| < 4,                                    (4)

there is a connected subgraph of the incidence graph with
the following properties.

* It has no leaves. At x it uses just its basis F and one
  extra pair xy.
* An odd number of sites have degree two.
* The neighbour y can actually be selected on the deletion
  of x.

This holds at **every private ray with m ≤ 3**. For m = 4
the only possible exception to the hypothesis has two
perpendicular pairs among the four planar neighbours, which
would give extra bases at x. Thus the conclusion holds for
**m ≤ 4**. At m ≥ 5 the test depends on the angles.

Moreover when m ≤ 2 one may prescribe **either mate u of x**.
The subgraph can then be chosen to avoid u and have even
degree at every neighbour of u. When m = 3 this is possible
for at least one of the two mates.

**Proof.** Every deletion colouring selects at least one extra
neighbour of x. Otherwise restore x at one. Thus Σᵧ πₓ(y) ≥ 1.
Choose a unit u in x⊥ and take

    pᵥ = (1−(u·v)²)/2.

These are nonnegative, at most 1/2 and sum to one on each
basis. The minimum over u of Σᵧ pᵧ equals the left side of
(4) divided by four, by the double-angle formula. Under (4)
take a nearby u with sum still below one, avoiding every
ray and every extra normal. Then all required probabilities
are positive. Some y satisfies πₓ(y) > pᵧ and (1) is negative.

Group its terms by the connected component through x as in
083 (4). The remaining partition function is nonnegative.
Some such component has strictly negative weight. Since all
p are at most 1/2, ray factors are nonnegative. Negativity
requires an odd number of degree-two sites.

If four unit complex numbers sum to zero, they come in
opposite pairs. Indeed the unordered ends of a chord of
the unit circle are determined by its nonzero midpoint.
Apply this to the first two numbers and the negatives of
the last two, treating midpoint zero directly. Thus failure
of (4) at m = 4 produces perpendicular neighbours, as claimed.

Finally choose u to be an actual mate. Now pᵤ = 0 and
all other probabilities are positive. Every extra pair
has positive probability of an empty choice, since a
perpendicular pair in u⊥ lies in a basis through u.
At u fix every bit to zero, or equivalently use fᵤ(d) = 0
for d > 0 by continuity. The normalising factor on the
deletion stays positive since all its colourings give u
zero. Equations (1) and (2) at x still hold, as does the
component argument. Every neighbour of u has p = 1/2
and hence can only have even degree. For each y its
probability is strictly below 1/2, proving the assertion
at m ≤ 2. Summing its two probabilities for the two
choices of mate gives 1/2. For m = 3 at least one choice
therefore gives total at most 3/4.
