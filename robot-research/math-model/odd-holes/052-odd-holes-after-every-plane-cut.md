# Odd holes survive every plane cut

Let G be the perpendicularity graph of finitely many distinct real rays
in dimension three. Fix T required bases. A colouring selects one ray
in each required base and no perpendicular pair. Write r(x) for the
number of required bases containing x. Assume no colouring exists.

An **odd hole** is an induced odd cycle of length at least five. It
has no chords. A set S meeting all odd holes satisfies, for every
unit vector p,

    Σ_{x∈S} r(x) (p·x)² ≥ 1.                                    (1)

Here and below use unit representatives. Equivalently

    Σ_{x∈S} r(x) xxᵀ ⪰ I.

This is a hand proof using the strong perfect graph theorem.
It holds without any minimality or size assumption and allows
orthogonal triples that are not required bases.

* Delete **all the rays in any one plane through the origin**. An
  odd hole survives. In particular any two specified rays can be
  avoided together. At a ray v, deletion of v **and** its neighbours
  leaves an odd hole, since v is isolated after deleting its neighbours.
* If only the rays of an odd hole C are available as a hitting set,
  the same matrix inequality applies to C. Failure gives another
  odd hole **disjoint** from C.
* Write ℋ for all odd holes. A uniform spherical average gives

      Σ_{C∈ℋ} max_{x∈C} r(x) ≥ 6 + 3√2.                        (2)

  The left side is an integer, so at least 11. In particular there
  are at least eleven odd holes for disjoint required bases, six if
  r ≤ 2 and four if r ≤ 3. By [027c](../zero-arcs/027c-nine-required.md)
  the last two bounds apply to eleven and twelve required bases,
  respectively. A sample can have many more cycles.

The conclusion about odd holes is separate from the [four or five
surviving triangles](../single-centre/024e-rigidity-any-multiplicity.md)
at a ray. One cannot iterate the deletion by just assuming that the
remaining graph is itself KS. The argument keeps track of how many
requirements are lost.

## 1. Perfect graphs and marginal probabilities

An independent set has no edge between its vertices. A graph is
perfect if every induced subgraph has chromatic number equal to
clique number. By the
[strong perfect graph theorem of Chudnovsky, Robertson, Seymour and Thomas](https://arxiv.org/abs/math/0212070),
it suffices that neither the graph nor its complement contain an
odd hole.

There is no four-cycle in G, even with chords, by uniqueness of the
common perpendicular of two distinct rays. The complement of a
five-cycle is a five-cycle. The complement of a cycle of length
at least seven contains a four-cycle on positions 1,2,4,5. Thus
deleting S leaves a perfect graph.

We use the following standard consequence, including its proof.
If nonnegative weights on a perfect graph sum to at most one on
every clique, there is a random independent set whose inclusion
probabilities are those weights. For rational weights aₓ/D make
a clique of aₓ copies of x, joining two cliques completely when
the originals were adjacent. This preserves perfection. Indeed
an induced odd hole or its complement cannot contain two such copies,
since no two adjacent vertices in either graph have identical
neighbours outside the pair. Thus any obstruction to perfection
would already be on the originals. Each clique has at most D members.
Colour the copies properly in D colours and take a uniform colour
class, mapped to the original vertices. For real weights approximate
from below and use closedness of the convex hull of finitely many
independent set indicators.

## 2. A bound for every direction

Set wₓ = (p·x)². Every clique is orthogonal, so the weights sum
to at most one on it, with equality on every required base. Take
a random independent set on G−S as in §1. It hits base B with
probability exactly Σ_{x∈B−S} wₓ by disjointness. Its expected
number of missed bases is therefore

    Σ_B Σ_{x∈B∩S} wₓ = Σ_{x∈S} r(x) wₓ.

Every outcome misses at least one base. This gives (1).

In fact **any nonnegative weights** with the stated clique
inequalities and base equalities work. One may also take S
to meet all odd holes in the support of the weights and then
apply §1 to the remaining support. Thus a test on a proposed
graph is to minimise the left side over this linear program for
a chosen S. A value below one certifies colourability.

A useful refinement at v keeps wₓ = (v·x)², removes v and its
neighbours and deletes all bases through v from the list. Retain
each other base as a context on its two or three remaining rays.
It has weight exactly one. A component with no odd hole has an
independent set hitting all its contexts, since the expected
number missed is zero. Moreover **every possible choice on one
clique having positive probability under the marginals extends**
in that component. A prescribed member x has probability wₓ
and the empty choice on the clique has probability one minus
the sum. This is a type statement in the sense of the
[original paper](../../../paper/main.tex).

At least one component must be contradictory, since otherwise
one could select v as well. Within **each such component**
the same proof gives (1), with S meeting only its own odd holes,
p fixed at v and r counting only its own contexts. In particular
this conclusion holds within any subfamily of contexts which
itself rules out v = 1.

## 3. Averaging the cost of hitting each odd hole

For each direction p choose in each C a vertex minimising
r(x)(p·x)². The union is a transversal, possibly counting the
same vertex several times on the right below. Thus

    1 ≤ Σ_{C∈ℋ} min_{x∈C} r(x)(p·x)².                            (3)

For **any** odd cycle of perpendicular rays we claim

    𝔼_p min_{x∈C} (p·x)² ≤ (2−√2)/6.                             (4)

Partition the sphere by the signs of p·x on C. Boundaries have
measure zero. Each cell has spherical diameter at most π/2.
Indeed suppose p,q in one cell are farther apart. Orient each
ray so both dot products are positive. Project these representatives
onto span(p,q). The projections are nonzero and lie in an open
sector of angle π−dist(p,q) < π/2. Adjacent projections therefore
have positive dot product. Their components normal to this plane
must be nonzero with opposite signs to give orthogonality. This
is impossible around an odd cycle. This extends the diameter
argument of [045b](../threshold/045b-odd-cycles.md) to all signs.

We use the [spherical isoperimetric inequality of Lévy](https://yufeizhao.com/pm/sp19/pmnotes.pdf#page=86).
Among sets of a given area the spherical cap has the smallest
area of its t-neighbourhood. Let ρ be the radius of a cap of the
same area as a cell. Its open π/4-neighbourhood has area at most
a hemisphere, since the corresponding neighbourhoods of the cell
and of the antipodal cell are disjoint. Hence ρ ≤ π/4.

Inside the cell, let D be the distance to the complement. This
is minₓ asin |p·x|. The open t-neighbourhood of the region D > t
is contained in the cell. Applying Lévy again gives

    Pr[D > t | cell] ≤ (1−cos(ρ−t))/(1−cos ρ),       0 ≤ t ≤ ρ,

and zero thereafter. The ratio increases with ρ. Its square root
is cos(t/2)−cot(ρ/2) sin(t/2). Thus every cell gives

    𝔼[sin² D | cell] ≤ ∫₀^{π/4} sin(2t) (1−cos(π/4−t))/(1−cos(π/4)) dt
                      = (2−√2)/6.

This proves (4). In (3) bound each summand by the largest
multiplicity on its cycle times the least squared projection.
Taking expectations and inverting (4) gives (2).

## 4. Local counts and saved special cases

On any odd cycle some wₓ is **strictly below** 1/2. Otherwise
equality holds at both ends of every edge, since adjacent weights
sum to at most one. Every neighbouring pair then spans p. Its
two members are unique perpendicular mates in that plane, so
the next ray repeats the preceding ray. Equivalently, if p is
in the span of each of two successive edges, it is their common
ray or those edges have the same span. Either case is impossible.

Consequently, in a component ruling out v = 1, write r′ for
the restricted context counts and take its induced odd holes.
The same minimum-cost choice as in (3) gives

    Σ_C max_{x∈C} r′(x) ≥ 3.

In particular **at least two odd holes survive deletion of the
closed neighbourhood of every ray in a flat KS family**, where
flat means r ≤ 2. At least three survive for disjoint contexts.
All must occur even if one looks only at a minimum contradictory
subsystem of active contexts and their induced graph. Count the
nontrivial contexts only, omitting any rays outside them.

## 5. How many in the two examples?

The optional [checker](count.py) uses the exact input coordinates of
[047b](../interior/047b-twelve-forces-conway-kochen-or-peres.md).
Run `python3 -B count.py`. These counts concern the full graphs.

| Example | C₅ | Induced C₇ | C₉ | C₁₁ | C₁₃ | C₁₅ | C₁₇ | Total | Surviving v and neighbour deletion |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | 70 | 184 | 248 | 340 | 276 | 126 | 20 | 1,264 | 48–374 |
| Peres 33 | 72 | 84 | 128 | 216 | 24 | 0 | 0 | 524 | 24–216 |

Only induced cycles are counted, once each, regardless of starting
point or orientation. In **both** examples the maximum number of
vertex-disjoint odd holes is **five**, and the fewest vertices
meeting every odd hole is **nine**.

The program extends induced paths from their least vertex until
a closing edge appears, testing the order of the two neighbours
of the start to remove reflection. The packing search tries each
possible next hole and removes those meeting it. Every new hole
consumes at least five vertices. For the minimum hitting set,
branch on a member of one remaining hole and discard the holes
it hits. A greedy disjoint packing of the remaining holes gives
a lower bound on further cost. All of these counts are independent
of the proof above.
