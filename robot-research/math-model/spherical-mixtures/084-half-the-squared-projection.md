# How much of a squared projection can a random colouring reproduce?

Take distinct real rays in dimension three, with every perpendicular
pair and geometric basis imposed. Every ray must be covered by a
basis. A colouring selects at most one ray of each perpendicular
pair and exactly one of each basis. For a unit direction u, ask
for a probability distribution on colourings with marginals

    pₓ(u) = (1−s)/3 + s (u·x)²,            0 ≤ s ≤ 1,           (1)

using unit representatives. The distribution can depend on u,
but must realise all the marginals simultaneously.

**Theorem, partly computer-assisted.** The following values of s
work for every such family up to the stated order, for every u.
All four bounds are sharp.

| Order at most | Largest guaranteed s |
|---:|---:|
| 7 | 1 |
| 8 or 9 | 1/(3√5−5) ≈ 0.58541 |
| 10 | **1/2** |
| 11 through 16 | **0** |

For example, through ten covered rays we can select x with
probability 1/6 + (u·x)²/2. With eleven rays a single implication
can rule this out even for arbitrarily small positive s.

The underlying question is whether adding uniform noise puts
the quantum predictions inside the classical polytope. Compare
[Cabello, Severini and Winter](https://arxiv.org/abs/1401.7081)
on the graph formulation and
[Klyachko, Can, Binicioğlu and Shumovsky](https://arxiv.org/abs/0706.0126)
on the pentagon. We use the face where every basis sum is one.
[084b](084b-coupling-the-pieces.md) applies the answer to
separate pieces of a proposed KS system.

## 1. An exact finite description through ten

For every **square-free graph covered by triangles on at most
ten vertices**, the following system describes exactly the convex
hull of the colouring vectors. Here square-free excludes even a
four-cycle with extra chords. This part is independent of real
realisability.

1. Nonnegative entries, sum one on each triangle, sum at most
   one on each other edge.
2. Sum at most two on each pentagon.
3. For the terminals x,y of each eight-vertex Clifton gadget,
   pₓ + pᵧ ≤ 1. Use the two disjoint bases in
   [016](../yu-oh/016-virtual-cliques.md). In each, x and y
   block different members and the two remaining outputs are
   adjacent.
4. Suppose a vertex x has three distinct neighbours y₁,y₂,y₃,
   each adjacent also to the corresponding aᵢ of a triangle
   a₁,a₂,a₃ outside x. Then

   2pₓ + p(y₁) + p(y₂) + p(y₃) ≤ 2.                       (2)

The constraints are necessary. In the last case, selecting x
forbids all three neighbours. With x unselected, the three
neighbours together would block the whole triangle. In the
Clifton case, selecting both terminals would force the two
adjacent outputs.

For sufficiency run [small_hulls.py](small_hulls.py) with
`python3 -B small_hulls.py` and a C++20 compiler. The graph
generation is that of [051g](../connectivity/051g-low-degree-mates.md).
The check uses these numbers, counting the final vertices of
the polytopes across all graphs of each order.

| Order | 3 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Graphs | 1 | 1 | 2 | 2 | 4 | 11 | 26 |
| Polytope vertices | 3 | 5 | 17 | 17 | 53 | 198 | 497 |

Start with a separate probability triangle per basis. The
vertices of their product are independent choices of one slot
per basis. Intersect first with the equalities identifying
repeated rays and then with each remaining half-space. After
each cut keep the old vertices that satisfy it, and intersect
each strictly crossing edge with the cutting plane. This gives
all vertices of the new polytope. Indeed a point inside a face
of dimension at least two cannot become a vertex by a single
cut through it.

Store the tight inequalities as a bit mask at each vertex.
Two old vertices are adjacent exactly when no third one satisfies
all their common tight inequalities. These inequalities specify
the smallest face containing both. The new vertex inherits
the intersection of the two masks and the cutting plane.
All arithmetic is integral in homogeneous coordinates. Finally,
compare with independent enumeration of the colourings. The
two vertex lists agree in every case. The checker also verifies
that pentagons are absent through seven and Clifton gadgets
through nine.

## 2. Testing (1)

Basis and edge constraints are automatic. For (2) put Pᵥ = vvᵀ.
Since yᵢ is perpendicular to aᵢ,

    Σ P(yᵢ) ≤ Σ (I−P(aᵢ)) = 2I.

The left side kills x. Thus it is at most 2(I−Pₓ), proving (2)
even at s = 1. For Clifton terminals the absolute overlap is
at most 1/3 by 016. Therefore Pₓ + Pᵧ has largest eigenvalue at
most 4/3. At s = 1/2 this gives pₓ + pᵧ ≤ 1.

On a pentagon indexed cyclically put vᵢ = (u·xᵢ)xᵢ and
D = Σ ‖vᵢ‖². Consecutive products vanish. Weight the vectors by
the vertices of a regular plane pentagon, taking the squared
norm of the sum of tensor products. With c = cos(π/5),

    0 ≤ D − 2c Σᵢ vᵢ·vᵢ₊₂.

Hence

    D² = (u·Σ vᵢ)² ≤ ‖Σ vᵢ‖² ≤ (1+1/c)D = √5 D.

This gives 5(1−s)/3 + s√5 ≤ 2 precisely up to the second
threshold in the table. The result through ten follows by
convexity with the uniform point. Through sixteen the uniform
point is always available by selecting a uniform label of a
proper three-colouring from
[073](../three-colours/073-seventeen-to-need-four.md).

## 3. Sharpness

For a pentagon take the five rays

    (cos(4πi/5), sin(4πi/5), √c),         i = 0,...,4.

Consecutive pairs are perpendicular. Add the normals to pairs
01, 23 and 40, also 12 if nine rays are wanted. These lines
are distinct since no three pentagon rays are coplanar and
there is no perpendicular triangle among them. For the vertical
direction the five squared projections sum to √5. This
attains the bound of §2.

For ten start with

    A = (1,1,1),     B = (−1,1,1),    (0,1,0),      (0,0,1),
    (1,1,0),         (−1,0,−1),       (1,−1,0),     (−1,0,1).

These give the Clifton gadget at equality on A,B. Adjoin
(1,1,−2) and (−1,1,−2) to cover the terminals. Taking the
direction of A+B, using the displayed signs, gives a sum
4/3 of the two squared projections. Thus s ≤ 1/2.

For eleven keep the original eight and add instead

    (1,1,−2),          E = (0,−1,1),          F = (2,1,1).

Selecting A excludes B and E, so forces F by the basis B,E,F.
Any distribution must satisfy p(A) ≤ p(F). At u along A,
(1) violates this as soon as s is positive, since A,F are
distinct. The checker verifies coverage and the implications
in both integer examples.
