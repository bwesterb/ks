# Twelve interior rays force Conway–Kochen or Peres

**Theorem, computer-assisted.** Fix an arbitrary orthonormal frame
in real dimension three. Let X be an uncolourable set of rays with
exactly twelve rays off the union of the three coordinate planes.
Then X contains a copy of
[Conway–Kochen 31](../../experiments/local-minimality/ck31.txt)
or [Peres 33](../../experiments/local-minimality/peres33.txt).
The copy can be obtained from the indicated coordinates by a signed
permutation of the axes. All twelve interior rays belong to the copy.

In particular both examples are isolated at equality. They are the
only **ray-critical** possibilities there. Extra rays on the planes
are allowed in the theorem. Even the presence of the axes in X
is a conclusion. We impose all geometric pairs and triples. If a
smaller list already fails, the same conclusion about the underlying
rays holds.

**Consequence for 29 and 30.** Combining this classification with
[047](047-twelve-interior-rays.md), any uncolourable set with at
most 30 rays has **at least thirteen interior rays in every frame**.
There is no restriction on the number of bases or their overlaps.
For n ≤ 30 this gives

    deg(x) + deg(y) + deg(z) ≤ n − 10           for a base x,y,z,
    deg(x) + deg(y) + h      ≤ n − 13           for an extra pair x,y.

Here h counts rays in the span of x,y other than the two ends.
The second inequality requires that the common normal be absent.
The counting is exactly as in 047. In particular the sum of degrees
in each base is at most 19 on 29 rays, 20 on 30. Summing over any
T required bases with multiplicities r(x) gives

    Σₓ r(x) deg(x) ≤ (n−10) T.

## 1. Searching at equality

Use the completion of 047 §1 on the twelve interiors R. Add the
axes, all the perpendiculars hᵢ(x) in the three planes and their
mates. A colouring of this completion would extend over arbitrary
additional plane rays. The completion is therefore uncolourable,
and no proper subset of R has uncolourable completion by 047.

Build G on the interiors from the interior triples and the edges
of side bases. As in 047 it has no isolated vertices. Run §§2–4
of 047 without change to obtain the forced relations in a branch.
Each record has the octant of every interior, a list of known
perpendicularities and, for each plane, an equivalence relation
of equal signed log ratios vᵢ. The record need only contain enough
relations to block every colouring tried in 047. There may be
unrecorded equalities and perpendicularities.

One optional speedup in [relations.cpp](relations.cpp) uses
automorphisms of G. Permute the assigned octants by such an
automorphism, then rename the octants in order of first use. Drop
the original assignment if this gives a lexicographically smaller
word. We may do this since all permutations of the octants are
realised by signed permutations of the axes. Comparing with only
the first 4,096 automorphisms suffices for a safe reduction.
No equivalence test on final records is required.

## 2. A small graph for each record

The following construction uses only necessary incidences. Start
with the recorded perpendicularities on R. Adjoin three pairwise
perpendicular axes. In plane i take each recorded vᵢ class with
at least two elements.

* For each sign σᵢ occurring in that class add one vertex, the
  common plane normal hᵢ(x) for interiors x of that sign in the class.
  Join it to all those x and to axis i.
* If both signs occur join the two new vertices.

This follows from 047 §2. Distinct vertices of this new graph can
represent coincident rays. For instance two distinct classes might
merge later. No distinctness constraint is used in this step.

Let c(p,q) be the squared inner product between unit representatives.
Constrain each value to [0,1] and set it to zero on edges. For any
ray p the values against a perpendicular pair sum to at most one,
and against a perpendicular triple sum to one. For a path p,x,y,q
of three edges we also have

    c(p,q) = (1−c(p,y))(1−c(q,x)).

Indeed complete x,y by a third axis. Only the third coordinate
contributes to the dot product between p and q. This equality
persists if the ends coincide.

[planes.cpp](planes.cpp) runs the shared
[squared-cosine test](../squared_intervals.hpp) at depth one.
All interval endpoints are multiples of 2⁻²³ with outward rounding.
Only additions, subtractions, products and divisions with positive
denominators are needed. After an initial contraction, try the two
closed halves of each interval. If one fails, keep the other. If
both survive keep their coordinatewise hull. The process may stop
early. Only an empty interval or failure on both halves can exclude
a realization. This rules out all but two records.

## 3. Recovering the coordinates

For the two records the **linear equalities alone have rank 23
on 24 variables**. Use l₁,l₂ for each interior, substituting
l₃ = −l₁−l₂. The equations come from the vᵢ classes. In this
one-dimensional nullspace all exponent forms u,w from 047 (3)
are the very same nonzero linear form, across all perpendicular
pairs. Thus

    exp(u) + exp(w) = 1    forces    u = w = −log(2).

This fixes every log ratio. In units of log(2)/2 all the ratios
are integers. For a ray with first two values a,b the absolute
coordinates are proportional to

    (1, (√2)^(a+b), (√2)^b).

Supply the signs from its octant. Up to permutation of coordinates
and change of signs, the resulting magnitudes are as follows.

| G | Interior magnitudes | Completion |
|---|---|---|
| four paths of two edges | four of (1,1,1), eight of (2,1,1) | Conway–Kochen 31 |
| six independent edges | twelve of (√2,1,1) | Peres 33 |

[completion.py](completion.py) checks the rank and forms by rational
elimination. It constructs the actual plane rays and compares the
entire result with the two coordinate files, allowing a signed
permutation. It also checks uncolourability and colourability on
deleting **each single ray** by selecting one ray from a remaining
base and banning all its perpendicular neighbours. Dot products
are tested by separately summing their rational and √2 coefficients.

To finish, suppose some member of the resulting completion were
absent from X. The part of X in the completion would then be
colourable. Every plane ray outside the completion has no interior
neighbour, and its mate in that plane also lies outside. These rays
can be restored separately, taking both zero if the axis is selected
and choosing one from each pair otherwise. This also works for an
absent axis. We obtain a colouring of X, a contradiction.

## 4. Reproduction

In this directory run with standard Python 3 and a C++20 compiler
supporting 128-bit unsigned integers.

    python3 -B verify.py
    python3 -B verify12.py

The [second runner](verify12.py) uses the same graph generator and
branching code as 047 with `KS_INTERIORS=12`. It takes about two
minutes. Here are the counts, allowing repetition in the middle
columns as in 047.

| Graphs | After octants | After symmetry and orders | Start branching | Nodes | Final records | Survive intervals |
|---:|---:|---:|---:|---:|---:|---:|
| 126,864 | 10,973,667 | 2,955,009 | 331,523 | 3,132,681 | 72,911 | 2 |

The two records, in order, use graph6 strings `K???GOOGA?O?` and
`K?????BB@_W?`, with octants `000112323123` and `010213230213`.
A second run using graph6 inputs from nauty with a different
labelling and branching order gave 72,933 records and the same two
completions.
