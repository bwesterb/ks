# Twenty-seven extra pairs on 30 rays with twelve flat bases

**Theorem, computer-assisted.** Let twelve listed orthogonal bases
cover 30 distinct real rays in dimension three, each occurring once
or twice. Impose exactly one 1 per listed base and at most one per
perpendicular pair. If this system is ray-critical uncolourable,
there are **at least 27 extra perpendicular pairs** outside the
listed bases, hence at least **63 perpendicular pairs in all**.

Together with [056t](056t-twenty-five-extra-pairs.md), this gives

| Rays | Extra pairs | Total pairs |
|---:|---:|---:|
| 29 | ≥ 25 | ≥ 61 |
| 30 | ≥ 27 | ≥ 63 |

The two remaining cases in [056r](056r-blocked-candidates.md)
are at E = 26. The tree falls by a simple extension of the
angular argument. For the pentagon we first bound the extra
degrees. The surviving profiles are checked by generating
the contacts within six loose bases, then the minimal sets of
slots that block every independent choice on these bases.

The arguments allow geometric triples outside the list. In
particular, the final search permits triangles of extra pairs.

## 1. Types and prices

Retain the notation of 056r and 056t. A private ray occurs once
and a centre twice. A loose base has three private rays and a full
base three centres. The code ij at a centre lists its counts of
centre mates in its two bases, higher count first. Write m for
the extra degree, M for its sum on centres, d = 52−M and
H = Σ_private (m−2)₊. There are six centres and 24 private rays.
A deficit means a private ray of m = 1. There are
δ = 48+H−d = M+H−4 deficits.

Use the two inequalities of 056r §1 in units of 10⁻⁷. The
calculation `allowed` from its checker supplies the surviving
(M,H,δ) for each of the two systems. In both, the total number
of directed marker charges is Z = 14. We can split M in all
ways among six labelled centres, subject to m ≥ 1 for a centre
with at most one centre mate.

If three deficits occur together, use the deleted loose base
inequality (5) of 056t. In testing each possible set of centre
targets, impose positive m there and at most one target per base.
This applies at any H, since an arbitrary private degree k
can still use the raw cost 155524 k after deletion.

## 2. A tree with two full bases

Call the two full bases {x,a,b} and {x,d,e}. The other bases
containing a,d,e have two private mates each. The other base
of b contains a sixth centre t and a private ray. The second
base of t has two private mates. There are five loose bases.
In order x,a,b,d,e,t the codes are 22,20,21,20,20,10.
Here and only in this section d also names a centre.

The following general observation uses only 056r §2 and the
chain saving of 056t §2. Use V = 122963 and the half
probabilities C(z), H(z,y) of 056t for the marker directed
from z towards x. Let Y(z,y) = C(z)−2H(z,y).

**Complementary angles.** For any two of these expressions with
complementary angles between z and y in the plane normal to x,

    Y₁+Y₂ ≤ 2(V−57000).

Indeed (4) of 056r is an upper bound depending on that angle
alone. Its paired bound applies even if the z rays coincide
or their other mate frames are unrelated.

Suppose m(x) = 0. For each of z = a,b take the two forced
paths z,x,d and z,x,e. Both d,e end at a base with two private
mates, so we may deduct both H terms by 056t §2. Their events
are disjoint. Since the angles are complementary,

    C(z)−H(z,d)−H(z,e) = (Y(z,d)+Y(z,e))/2 ≤ V−57000.

In the other direction take d,x,a and e,x,a. As C ≤ V,

    C(d)+C(e)−H(d,a)−H(e,a)
      = (C(d)+C(e)+Y(d,a)+Y(e,a))/2 ≤ 2V−57000.

Thus the four directed prices towards x save **3·57000**.
No part of these prices was assigned to an extra neighbour in
056r §1 since m(x) = 0. Savings at another destination use
different directed prices.

Here is the arithmetic using `tree_check` in
[pentagon_profiles.py](pentagon_profiles.py). The possibilities
from 056r have H = 0, M from four through seven. For each
degree split take the least savings possible at δ in each
inequality separately, as in 056r §6. All surviving splits have
m(x) = 0. The deleted-base test excludes all occurrences of
three deficits together. Recompute the minima allowing at most
two deficits per base. The last column gives the maximum residual
in (2) of 056r before dividing by 25.

| M | Surviving splits | Residual |
|---:|---:|---:|
| 4 | 22 | 630845 |
| 5 | 26 | 711402 |
| 6 | 35 | 1172623 |
| 7 | 13 | 1253180 |

Every entry is below 8·3·57000 = 1368000. This proves the
tree exclusion.

## 3. One leaf on a pentagon

Write Bᵢ = {xᵢ,xᵢ₊₁,fᵢ} modulo five as in 056t. Only f₀ is a
centre, occurring also in {f₀,u,v}. The six listed bases just
named form the core. There are six more bases, all loose. The
codes of x₀,…,x₄,f₀ are 21,21,11,11,11,20.

For a fixed degree split distribute the deficits by base.
We can sort the deficit counts of the six loose bases.
Test (1) of 056t using the same definitions of W and L. The
chain terms are exactly the two from x₄,x₂ ending at f₀.
There is no other leaf. Where three deficits occur together,
apply the two preliminary residual tests before angular terms,
then use each permitted row of (5) of 056t instead.

**An extra condition on a particular choice.** Consider the
perfect matching on the six core bases selecting

    S₀ = {x₂,x₄,f₀}.

Suppose these three rays block all three slots of a single
loose base. They must hit different slots, one each. In the
coordinates (3) of 056t put p = 1−t₀, q = 1−t₁. The absolute
inner products of the three rays are √p, √q, √(pq). By the
Gram determinant test in
[056p §5](056p-eleven-bases-through-twenty-eight.md),

    p+q+3pq ≤ 1.                                                   (1)

Indeed in that loose basis each inner product is a single
coordinate product. We may flip the sign of one factor so
the product of the three inner products is nonpositive without
changing their magnitudes. Use the resulting Gram determinant.

The [angle checker](pentagon_cells.cpp) uses the directed
tables and box bounds of 056t, including the 80500 cost for
an odd cycle. On the square of t₀,t₁ descend to depth seven
and keep every row that might pass its inequalities on any
remaining box. Also record if any such box could meet (1),
using the lower endpoints for p,q. Of **1523** distinct
inequality rows the surviving rows correspond to **844**
distinct records of H, centre degrees and deficit counts.
Only **83** records could permit (1). In every record H ≤ 1.
No angular approximation to an actual graph is needed.

## 4. Internal pairs and crossing capacities

The only possible extra pairs internal to the core are from
one of u,v to one of x₃,f₂,f₃. Indeed among the five xᵢ and
five fᵢ every pair outside a base either would create a square
of perpendicularities or must be nonperpendicular because the
two rays have a common mate in different bases. In the latter
case perpendicularity would force one of them to equal the
third member of the other's base. From u or v, the same arguments
exclude x₀,x₁ and the mates of these two besides f₀.

There is **at most one** internal extra pair. Two could not
share an end. For u,v their common normal is f₀. For a pair
among x₃,f₂,f₃ the common normal is one of x₂,x₃,x₄. Two
disjoint such pairs involving x₃ would create a square.
For pairs from u,v to f₂,f₃ the projections of f₂,f₃ on the
plane perpendicular to f₀ would have to be perpendicular.
Use the orientation of 056t §4 with fᵢ = xᵢ × xᵢ₊₁.
Then f₂·f₃ = −x₂·x₄ < 0 and both f₂·f₀ and f₃·f₀ are positive.
The projected dot product is strictly negative.

Thus we try three types up to reflection of the pentagon and
exchange of u,v.

| Type | Internal extra pair |
|---:|:---|
| 0 | none |
| 1 | f₂,u |
| 2 | x₃,u |

Order the twelve core rays as x₀,…,x₄,f₀,…,f₄,u,v. Compute
each private degree as two minus its deficit indicator, trying
both placements on u,v. If H = 1 either one core private
ray without a deficit has degree three, or the excess is on
a loose ray. Subtract the internal pair at both ends if present.
The resulting nonnegative vector c gives exactly the number
of crossing contacts from each core ray to loose rays. Write
h for the remaining excess on loose rays. The number of
extra pairs between loose bases is

    U = 26 − [type ≠ 0] − Σ c.

For each choice S of core rays meeting all six core bases once
and avoiding the internal extra pair, we must have

    Σ_{x in S} cₓ ≥ 3,               #{x in S with cₓ > 0} ≥ 2.     (2)

Every independent transversal of the six loose bases would
otherwise be blocked by at most two rays of the loose bases,
or only by contacts to a single selected core ray. In the
first case prescribe a common perpendicular to those at most
two loose rays. In the second case prescribe the single
selected core ray. Either prescription can be met together
with the loose bases by [027c](../zero-arcs/027c-nine-required.md).
Keeping only its selected loose slots and combining them with S
gives a colouring.

The function `capacity_rows` applies (2) and the remaining
symmetries. The reflection fixes x₃,f₀ and interchanges x₀,x₁,
x₂,x₄, f₁,f₄ and f₂,f₃. Use it at types 0 and 2. The exchange
of u,v remains available at type 0. For equal capacities keep
the more permissive flag about (1).

| Loose excess h | Rows | Range of U |
|---:|---:|:---|
| 0 | 1864 | 7 to 11 |
| 1 | 71 | 8 to 12 |

## 5. Blocking all independent transversals

The [loose graph generator](pentagon_loose.hpp) and
[crossing checker](pentagon_crossings.cpp) perform the last
finite check. Here is its coverage argument.

**The six loose bases.** There is at most one perpendicular
pair between two disjoint bases. First choose the simple graph
on these six bases with edge count in the indicated range.
Keep the least adjacency record over the 720 permutations.
For each base partition the incident edges among at most three
slots, trying a new slot only after using the previous slots.
Insert the perpendicular pair when both slots are known, checking
that the graph of rays stays free of four-cycles. Discard any
partial graph whose sum of excess above degree two on loose
slots already exceeds h, counting only extra pairs.

An edge to a given neighbouring base is unique, so the three
sets of neighbour labels at the slots specify a base up to
slot permutations. Sort these sets, written as masks. Use the
automorphisms of the simple graph to minimise the list of such
records. One can discard a prefix as soon as the image of
a known part would make a smaller prefix.

**Small blocking sets.** In this loose graph list every
independent transversal. A blocking set T is a set of slots
meeting every such transversal. Generate the inclusion-minimal
ones of size at most six by taking the first remaining transversal
and branching on its first slot in T. At a slot of current extra
degree two, a crossing would spend one further unit of h. A slot
of current degree three is unavailable. Thus we need only T
that could receive at least one crossing per slot. Every such T
has size at least three in a realisable graph by the common-normal
argument in (2).

**Choosing crossings.** For any S as in (2), its loose neighbours
must form a blocking set. When its capacity sum is at most six
they must contain one of the computed minimal sets T. Consider
all these S. At any stage discard an S already blocked, meaning
that its current neighbours include such a T. Ignore a T consisting
of an entire base for S₀ if the flag excludes (1). This is safe
even when S₀ could hit more slots. That particular base would
itself require (1).

For each remaining S filter out every T which cannot fit. A
missing slot of T needs an allowed contact from S and all of them
together must fit the remaining capacity of S. If T consists of
an entire base, its missing slots need at least that many different
rays with capacity left in S. Choose an S with few extensions,
branch on each T still possible, and assign a crossing from S
to every missing slot. The score for ordering sums products of
numbers of possible core ends. Only a zero score can give a
rejection.

Track unused capacities and the remaining excess h. Discard
contacts that would create a square. In particular, after a new
pair x,y with x in the core we can immediately discard a proposed
core-to-loose pair i,j in any of these situations.

* i = x and y,j have a common neighbour in the loose graph.
* i,x are neighbours in the core and j,y neighbours in the loose graph.
* j = y and i,x have a common neighbour in the core.

Also discard the new pair itself from further consideration.
Every core ray must have enough remaining possible neighbours
to reach its capacity. Every loose slot must already have an
extra pair or be able to receive one by criticality.

**Finishing.** When every small requirement is met, test all
pairs S,L of core choices and loose transversals. If a pair is
still independent, branch on an allowed crossing between them,
choosing a pair with few options. If no pair remains independent,
even the currently required perpendicularities must have a
realisation. Test these alone with
[squared_intervals.hpp](../squared_intervals.hpp) at depth two.
A refutation still applies after adding more edges. All terminal
graphs are refuted, completing the proof.

## 6. Reproduction

Run in this directory with assertions enabled.

    g++ -std=c++17 -O3 -march=native pentagon_cells.cpp -o /tmp/ks-cells
    g++ -std=c++17 -O3 -march=native pentagon_crossings.cpp -o /tmp/ks-crossings
    python3 -B pentagon_profiles.py /tmp/ks-cells /tmp/ks-crossings

The script checks the tree and runs the angular and crossing
calculations. The second part is the larger one. Counts of
profiles tried below exclude the immediate shortcut for a
capacity-three S₀ with no permitted blocking set of size three.

| h | Loose graphs | Profiles tried | Small-cut nodes | Interval refutations |
|---:|---:|---:|---:|---:|
| 0 | 121242 | 35374591 | 2615498433 | 80647 |
| 1 | 449413 | 1717931 | 364686695 | 1513 |

These are search counts. One geometry can be represented in
several branches and distinct partial graphs can give the same
interval obstruction.
