# Twenty-six odd holes at eleven bases

Work with a finite family of distinct orthonormal bases of real rays
in dimension three. Use the rays covered by the bases. A colouring
selects exactly one ray per base and no perpendicular pair. The
family is **full** if every orthogonal triple of its rays is listed
as a base.

An **odd hole** is an induced odd cycle of length at least five in
the perpendicularity graph. For a threshold a call it **active**
in direction p if every vertex x satisfies |p·x| > a, and among
the bases containing its vertices at most one has just one ray
above threshold. All representatives and directions are unit.

**Theorem.** A full uncolourable family of **eleven bases covering
at least 29 rays** has at least **26 distinct odd holes**, each
active for some direction at a = 0.53. The directions may differ.

For comparison, [052c](../odd-holes/052c-basis-maximises-the-odd-cycle-mean.md)
gives sixteen odd holes for disjoint bases or eight at multiplicity
two, with no bound on the number of bases. Here a small number
of bases allows a stronger conclusion. For full uncolourable
families of **disjoint bases** we also get the following bounds
at a = 0.513.

| Bases | 12 | 13 | 14 | 15 | 16 |
|---:|---:|---:|---:|---:|---:|
| Odd holes active for some direction | 21 | 17 | 12 | 8 | 3 |

The main inequality below holds for arbitrary base lists.
It combines the direction test of
[045](../threshold/045-two-averages.md) with bipartite colouring.
The change is to **lower** the threshold below 1/√3. This reduces
the cost of singleton bases. All three rays in a base may now pass
the threshold, but this costs nothing when any one of the three
belongs only to that base.

## 1. A pointwise inequality

Fix p and call the rays above threshold candidates. Each base
has at least one candidate since a < 1/√3. A singleton base
has exactly one. A contact is a pair of disjoint listed bases
with a perpendicular pair across them. There is only one such
perpendicular pair for a given contact. Call the ray at the
opposite end a mark of the corresponding occurrence of a ray
in a base.

Let s count singleton bases where the sole candidate has a
candidate mark. Write r(x) for the number of listed bases through
x. For each triangle or odd hole C put

    c(C) = min(2, min_{x∈C} r(x) − 1_{C is a listed base}).

A listed triangle containing a private ray, meaning r(x) = 1,
has cost zero. A hole with a private ray costs one and a hole
entirely of shared rays costs two. For every p in an uncolourable
system we claim

    2 ≤ s + Σ_{active odd holes C} c(C)
          + Σ_{triangles C of candidates} c(C).                 (1)

First select the sole candidates x of the singleton bases B
not counted in s. Any candidate y perpendicular to such an x
must be private, with its one base containing x. Indeed any
base through y meets B by the mark condition. If it meets B at
a ray other than x then y is in B, by perpendicular completion,
contrary to x being the sole candidate. Thus every base through
y contains x, so there is just one. In particular these selected
x are independent. Delete all bases that they meet, discarding
the candidate neighbours of the selected rays. This discards no
candidate from a remaining base.

Suppose the right side of (1) is at most one. Among the remaining
bases at most one is a singleton. Every odd hole of the remaining
candidate graph is active, since its vertices occur only in
remaining bases. Remove a private candidate from each remaining
triangle of cost zero. Each such base retains two candidates and
other bases are unaffected. Vertex deletion cannot create a new
induced cycle.

There is now at most one triangle or odd hole left. If one remains,
s = 0 and its cost is one. Delete a vertex attaining the minimum
in its cost. At most one singleton results. Indeed each affected
base started with at least two candidates, and if the cycle itself
is a listed triangle that base retains two.

The remaining graph is bipartite, since a shortest odd cycle would
be induced. Choose a side containing the singleton candidate if
there is one. Every other base contains an edge, so is also hit.
Together with the initial choices this is a colouring, proving (1).

## 2. Expected singleton cost

Take p uniform on the sphere and q = π/2. For t = |p·x| ≥ a, the
candidates perpendicular to x form an arc of length

    ℓ(t) = 2 acos(a/√(1−t²))

on the projective circle of length π when t ≤ √(1−a²), and
otherwise none. The arc position is uniform. As in 045 §3 put

    h(d) = (1/π) ∫_a^{√(1−a²)} (ℓ(t)−d)₊ dt,
    J(d) = h(0)−h(d).

Then J is concave. For an occurrence (B,x) let m count its
contacts and v the number of distinct marks. In the circle place
the two mates of x in B and these v marks. With g running over
the successive gaps, the probability of contributing to s is

    Σ_g J(g) − 2J(q).

Indeed at fixed height the fraction of arc positions hitting
at least one placed point is Σ_g min(g,ℓ(t))/π. Subtract the
probability of hitting either mate. This also handles arcs longer
than q.

In either quarter of length q containing k marks, concavity gives
a contribution at most (k+1)J(q/(k+1))−J(q). This is concave
in k by the perspective of J. Write

    A = 2J(q/2)−J(q),           B = 3J(q/3)−2J(q/2).

The first mark per quarter costs at most A and subsequent marks
at most B. For our two thresholds A > 3B > 0. With T bases,
N contacts, D = Σ(m−v) and δ = Σ(2−v)₊ over all occurrences,
we obtain

    𝔼 s ≤ 6TA + (2N−D−6T)B − (A−B)δ.                           (2)

## 3. Probability of activating one odd hole

An upper bound θ on ℓ(a) will be slightly larger than q. For an
odd hole with all vertices candidates consider the dot products
between vertices two steps apart. Put b = −cos θ > 0.

If any such pair has absolute dot product at most b, its
projective separation d in the plane normal to the intervening
ray lies in [π−θ,q]. The probability of these three candidates
alone is h(d)+h(π−d). By convexity and symmetry this is at most

    H = h(π−θ),             since h(θ) = 0.

Otherwise orient all vertices toward p. Each pair two steps apart
has dot product greater than cos θ, since both lie in the open
arc in the intervening plane, represented on the side toward p.
Thus all these dot products are positive. As the step-two cycle
visits every vertex, the orientation is unique up to simultaneous
reversal.

For that orientation the successful directions have diameter at
most 2β with β = acos(a)−π/4, by
[045b §1](../threshold/045b-odd-cycles.md). Indeed project the
vertices onto the plane of two successful directions and normalize.
If the directions are at least 2β apart the projected vertices lie
in an open arc of length at most π/2. Their components normal to
the plane would have to alternate in sign.

By the spherical isoperimetric argument of
[052 §3](../odd-holes/052-odd-holes-after-every-plane-cut.md)
the region for one orientation has area at most that of a cap
of radius β. Its open (π/2−β)-neighbourhood and the corresponding
neighbourhood of its antipode are disjoint. A cap of the same
area therefore has (π/2−β)-neighbourhood of area at most a
hemisphere. Including both orientations gives probability at most

    L = 1−cos β = 1−(a+√(1−a²))/√2.

For our choices H < L. Finally three perpendicular rays are all
candidates with probability G = 2h(q).

Let O sum c(C) over odd holes active for at least one direction
and R sum c(C) over all triangles. Averaging (1) gives

    2 ≤ 6TA + (2N−D−6T)B − (A−B)δ + L O + G R.                 (3)

For a numerical check use [active.py](active.py). The constants
below are upper bounds in millionths.

| a | θ/π | A | B | L | H | G |
|---:|---:|---:|---:|---:|---:|---:|
| .530 | .571 | 19470 | 2630 | 25609 | 17346 | 10325 |
| .513 | .593 | 17893 | 2431 | 30282 | 29773 | 18620 |

For 0 ≤ d ≤ q, reversing the integration order gives
πJ′(d) = √(1−a²/cos²(d/2))−a. With u = √(1−a²),
integration or differentiation gives

    πJ(d) = 2 asin(sin(d/2)/u) − 2a asin(a tan(d/2)/u) − ad.

Count candidates and candidate pairs in an orthogonal triple.
The expected count of pairs is 3h(0), also equal to the expected
candidate count minus one plus G. Hence h(0) = 2−3a−2J(q).
This gives every constant using the directed intervals of
[enclosures.py](../enclosures.py).

## 4. Eleven bases

Assume fullness, T = 11 and n ≥ 29 covered rays. By
[027c](../zero-arcs/027c-nine-required.md) every ray occurs in at
most two bases. Join bases sharing a ray, giving a graph with
e = 33−n ≤ 4 edges. It is a forest by the incidence girth bound.
A triangle of bases would give a perpendicular triple of their
shared rays, identifying all three bases. A four-cycle is impossible
by uniqueness of the common normal. Thus every odd hole has a
private ray and O counts the holes in the theorem without weights.
R counts degree-three vertices of the forest, so is zero or one.

Call a shared ray x incident to a leaf if one of its two bases
is a leaf of the forest. Each such ray saves at least 2B in (3).
Indeed let C be its other base. At occurrence (C,x) its marks
are precisely its perpendicular neighbours outside the two
bases, since its mates in the leaf base are private. If there are
fewer than two marks, the δ term saves at least A−B > 2B.
Otherwise each mark y supplies a repeated mark x at an occurrence
of y, since its base is disjoint from both bases through x.
This saves at least 2B in the D term. These savings add for
different x because the repeated marks themselves are distinct.

Write N′ for N minus the number of such shared rays. We can
therefore use (3) with N′ in place of N and D = δ = 0.
On 7,8,9,10 disjoint bases with no transverse triple the missing
contact counts are at least 1,3,6,8 respectively by
[057e](../frame-cliques/057e-seven-dense-frames.md),
[057f](../frame-cliques/057f-almost-all-contacts.md) and
[057i](../frame-cliques/057i-nine-disjoint-bases.md). These
missing pairs are additional to the e sharing pairs.

**R = 0.** There is no transverse triple, since one would itself
be a base of three shared rays. For e ≤ 2 we have N ≤ 47, by
keeping at least ten disjoint bases if e ≤ 1 and nine otherwise.
For e = 3 or 4 and a matching, keep 11−e disjoint bases. Then
N ≤ 49 or 50 respectively and N′ ≤ 46. If the sharing edges
overlap, deleting a common endpoint first gives at least 12−e
disjoint bases. Hence N ≤ 46 or 48 respectively and N′ ≤ 47
since there is a leaf.

**R = 1.** Delete the degree-three base and one of its neighbours.
This breaks the only possible transverse triple even as a triple
of rays in the retained bases. Cover any remaining sharing edge
by one further deletion. This gives at least nine disjoint bases
for e = 3 or eight for e = 4, so N ≤ 46 or 48 respectively.
At least three sharing edges are incident to leaves, giving
N′ ≤ 45.

Use a = .530 in (3). For (N′,R) = (47,0) or (45,1) the lower
bounds on O exceed 25.044 and 25.052 respectively. This proves
the theorem.

For the other table use a = .513. By
[057r](../frame-cliques/057r-ten-disjoint-bases.md) twelve
disjoint bases without a transverse triple miss at least
fourteen contacts. Averaging over one-base deletions then gives
at least 17,20,24,28 missing contacts for 13,14,15,16 bases.
The table follows from (3) since D = R = 0 and O counts holes.

Run `python3 -B active.py` from this directory. The lower bounds
use directed intervals before rounding the displayed constants.
