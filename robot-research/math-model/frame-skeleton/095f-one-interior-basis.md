# Fifteen interiors with exactly one interior basis

Fix any orthonormal coordinate frame, with its axes present or
absent. An interior ray is one with no zero coordinate. A side is a
pair of perpendicular interiors whose span contains an axis,
whether or not the normal to the pair is present. Use all geometric
bases and all perpendicular pairs of the given real ray set.

**Classification, computer-assisted.** The following eight sets,
up to signs and permutations of the coordinates, are exactly the
ray-critical KS sets with fifteen interiors and **one** basis among
those interiors. There is no order restriction. The seven graphs
have eight real placements in all, even if an embedding is allowed
to create extra perpendicularities.

| Set | Rays | Sides | Interior pairs | All pairs | Bases | Squared-cosine field |
|---|---:|---:|---:|---:|---:|---|
| A | 34 | 8 | 12 | 77 | 18 | ℚ |
| B | 34 | 8 | 13 | 76 | 18 | ℚ |
| C | 34 | 8 | 14 | 76 | 18 | ℚ(√2) |
| D | 34 | 8 | 14 | 76 | 18 | ℚ(√2) |
| E | 34 | 9 | 13 | 80 | 19 | ℚ |
| F | 35 | 9 | 15 | 82 | 19 | ℚ |
| G | 36 | 8 | 13 | 80 | 19 | ℚ |
| H | 36 | 8 | 13 | 82 | 19 | ℚ |

[Coordinates](one_interior.txt) start each block with the first six
columns of the table. Read each coordinate pair a,b as a+b√2.
C and D have the same graph with two inequivalent placements,
interchanged by conjugation. Each of the other graphs has a unique
placement up to isometry. The classification is relative to the
given frame. No claim is made to priority for the individual graphs.

**Consequence through 30 rays.** In an uncolourable family, for
every frame there are at least sixteen interiors or the fifteen
interiors contain **at least two bases**. Indeed, impose all
geometric constraints and pass to a ray-critical subset.
[047f](../interior/047f-fourteen-interiors.md) forces retention
of all fifteen interiors in the equality case. Use
[095e](095e-fifteen-interiors-need-a-basis.md) to exclude zero
interior bases, then the table to exclude one. In particular at
any basis x,y,z attaining

    d(x)+d(y)+d(z) = N−12

there are two different bases entirely nonorthogonal to x,y,z.
They may share a ray. Here d is degree in the perpendicularity graph.

## 1. The graphs and the records

Use G as in [095b](095b-fifteen-interiors-need-four-trees.md),
including every side and the three edges of the interior basis.
Further perpendicularities are allowed outside G. There are no
isolated vertices in G, since every ray in a critical set belongs
to some basis. Hence the twelve interiors outside the triple
require at least six sides. By
[095c](095c-four-trees-and-fifteen-interiors.md) and
[095d](095d-five-trees-and-fifteen-interiors.md), ten or more
sides at fifteen interiors give four systems, all with zero
interior bases.

Generate the side forests of maximum degree three as in 095b.
Add just one triple, keeping the three new edges out of four-cycles.
Apply the same root restrictions, octant and projection choices,
logarithmic order tests and plane graph interval exclusions.
The only change to graph generation is to stop after the first
triple. Counts of records retain repetitions.

| Sides | Graphs G | After logs | After intervals |
|---:|---:|---:|---:|
| 6 | 1 | 157 | 141 |
| 7 | 7 | 175 | 132 |
| 8 | 49 | 683 | 352 |
| 9 | 303 | 1,729 | 877 |
| Total | 360 | 2,744 | 1,502 |

## 2. Recovering the coordinates

Start with the exact affine elimination in units of log(√2)
of [047f §3](../interior/047f-fourteen-interiors.md).
Propagate the remaining relations from fixed rays.
A recorded perpendicularity to a fixed ray gives a normal.
A projection equality on a coordinate plane gives a normal there
as well. Given a fixed x and an axis a, this normal is x × a for
parallel projections and (x × a) × a for perpendicular projections.
The two octants specify which, as in the log equations. In
particular on a side the projections perpendicular to the side
label are parallel. With two distinct known normals take their
common normal. Reject a forced collision or a forced plane ray.

| Records | Result |
|---:|---|
| 967 | Include the twelve interiors of Conway–Kochen |
| 270 | Include the twelve of Peres |
| 92 | Include the thirteen of Integer 34 |
| 16 | A plane ray forced |
| 1 | Two forced rays coincide |
| 134 | Fifteen rays fixed outside those cases |
| 2 | Eleven rays fixed |
| 20 | Twelve rays fixed, one free basis |

The first three rows cannot contribute, by
[047g](../interior/047g-three-more-interiors.md). All its
critical systems have ten or eleven sides.

For the two records fixing eleven, use zero-based indices.
Slot 9 is perpendicular to (1,−1,0), slot 10 to (1,0,−2).
Their side has label 1. Write slot 9 as (1,1,z). Then slot 10
is proportional to (−1−z²,1,z). Its perpendicularity gives
(z+1)² = 0. Slot 9 would coincide with the fixed slot 12.

For the twenty records fixing twelve, the other three are an
orthogonal frame u,v,w, with a known rational perpendicular A,B,C
respectively. In each case A·B ≠ 0. For u in A⊥ one must have

    v ∥ u × B,     w ∥ u × v,
    (B·u)(C·u) − (B·C)(u·u) = 0.

The first cross product is nonzero since A·B ≠ 0. The last
equation comes from w perpendicular to C. In a rational basis of
A⊥ this is a nonzero binary quadratic. Choose the first basis
vector where it is nonzero, so there is no missing projective root
in the affine chart with second coordinate one. All real roots in
these records are in ℚ(√2). Keep **both** when distinct, dropping
only plane rays and collisions. It is harmless for these candidates
to violate other relations in the record.

## 3. Checking every plane extension

The last step leaves 57 different sets of fifteen interiors after
signed permutations. For each, the only plane rays needed in a
critical system are the axes, the plane normals of interiors and
their mates, as in [047 §1](../interior/047-twelve-interior-rays.md).
Use [minimal_planes](../interior/eleven_sides.py) with exact
arithmetic in ℚ(√2). Starting with all available plane rays, remove
one at a time while preserving uncolourability. Recurse on omitting
each member of the resulting minimal plane set, since any other
minimal set omits one of them. At each minimal plane set check
whether all fifteen interior deletions restore colourability.

| Order | Minimal in plane rays only | Ray-critical |
|---:|---:|---:|
| 34 | 27 | 5 |
| 35 | 0 | 1 |
| 36 | 23 | 2 |

There are eight distinct critical results. For each, the checker
recomputes the actual sides and all actual bases without using
the record. Each has exactly one interior basis. It independently
checks uncolourability and all single-ray deletions by branching on
an unmet basis and forbidding all neighbours of its chosen ray.

## 4. All placements of the surviving graphs

Each listed system contains the thirteen Yu–Oh rays Y. Even as a
labelled subgraph this fixes the positions, by the first argument
of [049s](../fields/049s-dominating-yu-oh.md). To see the labelling,
align the three axes and choose signs so the specified (1,1,1)
has positive coordinates. The three plane ratios at this body
diagonal are positive with product one. Each other body diagonal
switches two ratios to their negative reciprocals. Thus every pair
of positive ratios has product one, fixing all three at one.
All plane diagonals and other body diagonals follow.

Now add vertices with two already placed neighbours, taking common
normals. In A,E,F,H this fixes every vertex. In B,C,D,G exactly
one triangle remains. At each of its slots there is one known
perpendicular. Apply the binary quadratic of §2 again, this time
allowing plane rays. In B and G the other root forces collisions
with the fixed set. In C and D both roots give distinct-ray
placements with exactly the original graph.

Refine the vertices by degree, then repeatedly by current colour
and the multiset of neighbour colours. On all eight sets the
resulting classes are singletons. Thus each graph has trivial
automorphism group and the sorted adjacency lists in this order
identify isomorphic copies. Only C and D agree. Their canonical
coordinates under frame symmetries differ and the labelled
Yu–Oh frame is fixed, so the two placements are inequivalent
even without labels.

For instance the C ray (1,−4−2√2,−3−2√2) has squared cosine
1/(42+28√2) with the first axis. Conjugation gives the other
value in D. These are irrational, so the graph admits **no**
realisation by rational rays, even after changing the frame.
All its squared cosines are in ℚ(√2) directly from the positions.
This conclusion concerns a 34-ray graph.

## 5. Replay

Use [one_interior.py](one_interior.py), [the surviving records](one_interior.xz)
and [the eight systems](one_interior.txt) from this directory.
The first command after setup checks just the eight examples and
their placement spaces. The second runs the recovery and all
plane extensions as well. The last also regenerates all the
records and checks equality with multiplicities. It needs C++20
with 128-bit integers and takes substantially longer.

    mkdir -p ~/tmp
    export TMPDIR="$HOME/tmp"
    python3 -B one_interior.py --systems
    python3 -B one_interior.py
    python3 -B one_interior.py --replay
