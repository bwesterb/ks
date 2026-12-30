# When one more ray suffices, complex placements are real

**Theorem.** In dimension three suppose a graph contains a triangle
B and one more vertex u from which all vertices are obtained by
repeatedly adjoining a vertex with at least two known neighbours.
Then **every** representation by distinct complex rays respecting
the indicated orthogonal pairs is unitarily equivalent to a real one.
The three rays of B are included at the start. Extra orthogonalities
in the representation are allowed.

In particular any KS system that has no real representation needs
at least two starting rays beyond **every** base. A real exclusion of
a graph generated from a base and one ray also excludes that graph
over ℂ, even when the exclusion uses a spherical average over ℝ.

**Proof.** Take B to the three coordinate axes. Multiply each
coordinate by a phase to make the three entries of u real and
nonnegative, choosing the phase arbitrarily at a zero. This unitary
fixes the axes as rays. Two known neighbours of a new vertex are
distinct and have real representatives. Their common perpendicular
is the complex line through their ordinary real cross product.
Induct. ∎

In any successful construction on more than four vertices that
reaches an interior ray, u has three nonzero coordinates. Otherwise
all the known rays are the axes or lie in one fixed coordinate
plane. Common perpendiculars preserve that property. Every
ray-critical KS system has an interior ray for each frame by
[033](../frame-skeleton/033-frame-forest.md#getting-rid-of-the-planes).

## Just two scalar variables

Set u = (x,y,1) with x,y positive. Each new representative is a
vector of integer polynomials in x,y. All unused graph edges give
polynomial equations by dot products. The inequalities exclude the
zero vector and proportional pairs. This description is exact for
placements respecting the listed edges. Add nonzero dot products for
the unlisted pairs if an exact orthogonality graph is required.

The equations reduce to two **squared** variables X = x² and Y = y².
Indeed changing the sign of one input coordinate is an orthogonal
reflection R. Every constructed representative transforms to its
image under R up to a sign fixed by the instruction list, since

    (Ra) × (Rb) = det(R) R(a × b).

This starts with the axes and u and propagates at every step. Thus
each dot product has definite parity separately in x and y. Remove
the common factor 1, x, y or xy. The remainder is in ℤ[X,Y].
Squared norms and squared norms of cross products are already in
that ring. In particular a required dot product whose nonzero
coefficients all have the same sign gives an immediate obstruction
even over ℂ.

One need only find a **subgraph** generated this way to use the
test on that subgraph. Distinct rays in a partial representation
suffice. This is separate from the [seven-ray bound](../skeleton-general/034-seven-starting-rays.md)
which applies to the whole graph.

## A 13-ray rigid part of Conway–Kochen

[Trandafir and Cabello, Theorem 2](https://arxiv.org/pdf/2501.11640#page=4)
already prove rigidity of Conway–Kochen 31. Here is a small certificate
for distinct rays in dimension three, using a different 13-vertex
subgraph from Yu–Oh. Use zero-based row indices of
[ck31.txt](../../experiments/local-minimality/ck31.txt) after its field
header. The subgraph consists of a frame, one seed and nine further
rays. It has 23 edges. Yu–Oh has 24.

Use axes 15, 3, 0 in that order. Start from ray 8. The vertices
0, 10, 20 are a base and 8 is perpendicular to 20. If 8 were
perpendicular to 0 it would equal 10. Nor can it equal 0. Rays
8, 11, 20 are another base. The first two coordinates of 8 are
nonzero, since otherwise 20 would be one of the first two axes
as the common perpendicular of 0 and 8. Thus write 8 as (x,y,1)
with x,y positive. Put Z = x²+y².

| New ray | Two old neighbours | Representative |
|---:|---|---|
| 6 | 8, 15 | (0,1,−y) |
| 20 | 0, 8 | (−y,x,0) |
| 10 | 0, 20 | (−x,−y,0) |
| 11 | 8, 20 | (−x,−y,Z) |
| 4 | 11, 15 | (0,Z,y) |
| 14 | 3, 11 | (Z,0,x) |
| 22 | 6, 10 | (−y²,xy,x) |
| 16 | 3, 14 | (x,0,−Z) |
| 19 | 4, 10 | (y²,−xy,xZ) |

Two more edges determine the seed.

    19 · 16 = x(y²−Z²) = 0,
    19 · 22 = Z(x²−y²) = 0.

Hence x = y = Z = 1/2. This determines all thirteen rays. The
remaining eighteen are common perpendiculars in turn, as checked
over exact coordinates by [examples.py](examples.py). This proof
uses only 3 + 2·27 + 2 = 59 of the 71 Conway–Kochen edges to force
the coordinates, including in complex dimension three. It says
nothing about dropping edges while preserving uncolourability.

In fact from **each** of its seventeen bases one more ray suffices
for Conway–Kochen. In [Peres 33](../../experiments/local-minimality/peres33.txt)
**each** of the sixteen bases needs exactly two more rays. This
uses only steps inside the graph, without auxiliary vertices.
The latter graph is known to admit a continuous family of complex
representations, see [Gould and Aravind](https://users.wpi.edu/~paravind/Publications/GouldPKA-FP.pdf).
The negative one-ray result here is checked on the graph itself.

Run `python3 -B examples.py` to check the frame counts, the 23 edges,
the nine constructions at the solution and the eighteen subsequent
steps. Both input files use exact coefficients in ℚ(√2).

## How often does a second ray help?

For a graph and a base B write k(B) for the least number of additional
vertices from which repeated closure by two known neighbours reaches
the whole graph. This is a question purely about the graph. Use only
edges present in the input, without presuming a placement exists.
Any extra vertices are allowed, including vertices adjacent to B.

The following counts restrict to minimum degree at least three. Each
column gives the minimum and maximum of k over all bases of the same
graph. There was no value k ≥ 3 on these inputs.

| Graph file | (1,1) | (1,2) | (2,2) | Total |
|---|---:|---:|---:|---:|
| [25](../../data/order25/candidates.g6) | 22 | 7 | 2 | 31 |
| [26](../../data/order26/candidates.g6) | 518 | 542 | 7 | 1,067 |
| [27](../../data/order27/candidates.g6) | 256 | 264 | 4 | 524 |
| [28](../../data/order28/candidates.g6.gz) | 50,962 | 101,557 | 1,472 | 153,991 |
| [Eleven bases, 232 inputs](../../experiments/interval-test/eleven.g6) | 111 | 59 | 18 | 188 |
| [Eleven bases, 417 inputs](eleven417.g6) | 225 | 126 | 20 | 371 |
| [Real controls](../../experiments/interval-test/real.g6) | 38 | 11 | 1 | 50 |

In particular the real-placement reduction applies to 152,519 of
the order-28 inputs. The 417 inputs are the graph6 fields of the
[006](../../for-math-model/006-lean-and-search.md) archive
`agents/mathmodel/WALK/w/cert11.txt`, one per record in file order.
The two eleven-base lists overlap. Some rows on either list have
minimum degree two. These can fail the two-ray test.

Run [census.cpp](census.cpp) with C++17, assertions enabled, one
graph6 stream at a time.

    g++ -std=c++17 -O3 census.cpp -o /tmp/ks-cost
    gzip -cd ../../data/order28/candidates.g6.gz | /tmp/ks-cost
    /tmp/ks-cost < eleven417.g6

Output columns are minimum degree, minimum k, maximum k and count.
The first three columns are truncated at three. The program checks
square-freeness. For every base it tries every singleton until one
works, then if necessary every pair. The axes alone cannot reach
any other vertex, since the common perpendicular of any two axes
is the third.

**Open.** Does every base of a minimum KS system on at most 30
rays have k ≤ 2? The input files give evidence only. They are
filtered lists, and the sample at orders 29 and 30 is especially
limited. A positive answer would leave at most four real parameters
after rotation. The number of discrete choices of instructions is
a separate problem.
