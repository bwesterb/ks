# Fourteen interior rays give only five critical systems

**Theorem, computer-assisted.** Fix any orthogonal frame in real
dimension three. Call a ray interior if none of its three coordinates
vanishes. Every uncolourable system with at most fourteen interiors
contains, up to permuting and reflecting the axes, one of these five
ray-critical systems.

| System | Interiors in the specified frame | Rays | Bases |
|:---|---:|---:|---:|
| [Conway–Kochen](../../experiments/local-minimality/ck31.txt) | 12 | 31 | 17 |
| [Peres](../../experiments/local-minimality/peres33.txt) | 12 | 33 | 16 |
| [Integer 34](047c-thirteen-interiors.md) | 13 | 34 | 19 |
| Integer 33 below | 14 | 33 | 17 |
| Integer 35 below | 14 | 35 | 19 |

All pair and geometric basis constraints are used. We may impose
them if the original uncolourability used fewer constraints. The
axes themselves need not be present at the outset. The result is a
classification relative to the chosen planes. No claim is made to
priority for any example in the table.

In particular on **n ≤ 30 rays at least fifteen rays are interior
in every frame**. In the notation of
[047c](047c-thirteen-interiors.md) this gives

    d(x)+d(y)+d(z) ≤ n − 12     on each base,
    d(x)+d(y)+h    ≤ n − 15     on each extra perpendicular pair,
    Σₓ r(x) d(x)   ≤ (n − 12) T.

Here h counts other rays in the span of x,y, d counts perpendicular
neighbours and r counts occurrences in the T bases being summed.
The first bound is **17 at order 29 and 18 at order 30**. The union
of the three planes contains d(x)+d(y)+d(z)−3 rays at a base.
At an extra pair, take the common normal as the third axis. It is
absent, and the plane union contains d(x)+d(y)+h rays.

## 1. Coordinates

For both integer examples start with the three axes and all signed
coordinate permutations of (0,1,1) and (0,1,2), up to a global
sign. This gives 21 plane rays. For the 33 only, omit (1,2,0)
and (2,−1,0). Add these interiors, with ordinary integer entries.

    Integer 33
    (1,−2,−1) (1,−2,1) (1,−1,−2) (1,−1,−1) (1,−1,1) (1,−1,2) (1,1,−1)
    (1,1,1)   (1,1,2)  (1,2,−2)  (2,−2,−1) (2,1,−1)  (2,1,1)  (2,1,2)

    Integer 35
    (1,−2,−1) (1,−1,−2) (1,−1,−1) (1,−1,1) (1,−1,2) (1,1,−2) (1,1,−1)
    (1,1,1)   (1,2,1)   (1,4,−2)  (2,−1,−1) (2,−1,1) (2,1,1)  (2,1,3)

They have 78 and 81 perpendicular pairs respectively. The checker
verifies the counts, uncolourability and every single deletion.

## 2. Interior search

Pass to an inclusion-minimal uncolourable subset. At most thirteen
interiors are handled by 047c. In the case of fourteen, complete
them by all the plane normals, their mates and the axes. This
contains the critical subset. A non-axis plane ray with no interior
neighbour would have degree at most two, and each interior lies in
a base. The graph G of interior triples and **all** side edges in
the completion therefore has no isolated vertex. The completion
is uncolourable whether or not each interior is essential in it.


Use the search of [047](047-twelve-interior-rays.md) and 047c on
these G, with the three simultaneous orders of
[047d](047d-orders-of-signed-log-ratios.md) throughout. The search
starts from all graphs without four-cycles or isolated vertices on
fourteen vertices. The tests use octant assignments, then search
for relations that block each possible choice of interior ones
and axis. Unneeded perpendicularities and coincidences of plane
normals can be absent from the record.

Use the linear log tests of 047c §3 and the depth-one interval test
on the necessary plane graph in
[047b §2](047b-twelve-forces-conway-kochen-or-peres.md). Here are
the counts, including repetitions, separated by the number of edges
of G as supplied to the initial test.

| Edges | Graphs | Records | After logs | After intervals |
|---|---:|---:|---:|---:|
| ≤9 | 21 | 390 | 190 | 137 |
| 10–11 | 636 | 176 | 174 | 137 |
| 12–13 | 15,824 | 8,678 | 26 | 0 |
| 14–16 | 652,155 | 354,000 | 2,869 | 0 |
| ≥17 | 8,114,826 | 1,290,749 | 25,323 | 0 |
| Total | 8,783,462 | 1,653,993 | 28,582 | 274 |

## 3. What is forced in the 274 records

Use two log ratios for each interior, now in units of log(√2).
An edge gives two linear forms a,b satisfying

    (√2)^a + (√2)^b = 1.

Start with affine rows for the recorded projection equalities,
then use the following deductions.

* Equal forms have equal partners.
* When a = b both equal −2.
* If either is already −2 so is its partner.


Eliminate over the rationals. A ray whose two ratios reduce to
constant exponents is now fixed including signs by the octant.
The checker finds the following subsets of forced rays. More
rays than shown can be fixed.

| Records | Subset of interiors fixed, up to signed permutations |
|---:|:---|
| 180 | Twelve of Conway–Kochen |
| 72 | Twelve of Peres |
| 18 | Thirteen of integer 34 |
| 2 | Fourteen of integer 33 |
| 2 | Thirteen of integer 35, omitting (2,1,3) |

In the first two rows [047e](047e-two-more-interiors.md) forces
the full system of 31 or 33, respectively. Neither permits a
critical extension to fourteen interiors.

In either thirteen-ray row write C for those rays. A remaining
interior x must belong to a base. The other two rays of that base
are in the completion of C. Indeed two plane rays cannot complete
a basis with an interior. If one is a plane ray, it is the plane
normal of another interior in the base, hence present in the
completion. Therefore take the common normal of each perpendicular
pair in that completion and keep the new interiors. There are
21 possible x for integer 34 and 24 for the last row.

For each resulting set of fourteen, including the fully determined
integer 33 row, complete and delete subsets of plane rays. Stop
a branch at a colourable set because restriction preserves a
colouring. At every minimal uncolourable result of plane deletion,
also check each single interior deletion for criticality. All
colourings are decided by branching on an unmet basis, selecting
one of its available rays and forbidding all its neighbours.
The integer 34 row gives no critical set with fourteen interiors.
The other two rows give just the sets of §1.

## 4. Checking

After 047 through 047e, run here with a C++20 compiler supporting
128-bit integers and standard Python with assertions enabled.

    python3 -B verify14.py --jobs 3

Omit the jobs option for sequential execution. Allow several CPU
hours. The five edge ranges are disjoint. The code checks the input
counts, applies the same filters to every range and checks the
combined final identifications. It uses
[recover14.py](recover14.py) for §3. For just the final criticality
checks and the one-interior extensions run

    python3 -B recover14.py
