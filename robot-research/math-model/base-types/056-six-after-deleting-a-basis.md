# Exactly six bases can remain after deleting a frame

**Theorem, computer-assisted.** In real dimension three prescribe
exactly one 1 in each of T distinct listed orthogonal triples, and
at most one 1 on every perpendicular pair. In an uncolourable
system, **at least six listed triples are disjoint from any
orthogonal frame**.

The frame can be absent, partly present or itself an unlisted
triple. The number of rays is unrestricted. In particular deleting
the three rays of a listed basis leaves at least six bases, even
if it shares rays with many other bases.

This is sharp. In [Peres 33](../../experiments/local-minimality/peres33.txt)
delete the coordinate axes. Exactly six of the sixteen bases remain.
The same example works with just thirteen required triples. The
[profile checker](profiles.py) verifies both statements by exact
enumeration. The six residual triples in this example each consist
of two interiors and a plane ray, in the terminology below.

## 1. Local and global tests

Write r(x) for the number of listed bases containing x, understood
as zero on missing axes. Let B = {a,b,c} be an orthogonal frame.
Two different orthogonal triples cannot have two rays in common.
Thus the theorem says

    r(a) + r(b) + r(c) ≤ T − 6 + 2 [B listed].                 (1)

This applies also to an extra perpendicular pair, by taking its
common normal as the third axis. Summing over listed bases gives

    Σₓ r(x)² ≤ T(T−4).

For instance at T = 12 no listed triple has multiplicities (3,3,3).
At T = 13 a ray in four listed bases cannot be perpendicular to
another such ray unless their triple is listed. These tests
complement the single-ray bound r(x) ≤ T−9 of
[027c](../zero-arcs/027c-nine-required.md).

For a listed frame, let t count the remaining bases and kᵢ count
the other listed bases through its ith axis. If t = 6 then

    kⱼ + kₖ ≥ 3   for every pair of indices,   Σ kᵢ ≥ 5.

Indeed T−r(i) = 6 + kⱼ + kₖ. Adding the ray bound of
[047c](../interior/047c-thirteen-interiors.md), for n ≤ 30 one
has 2 Σ kᵢ ≤ n−17 since the other mates are all distinct plane
rays. Thus at t = 6 through order 30 the only possibilities up to
permutations are

| T | kᵢ in increasing order | Minimum n |
|---:|:---|---:|
| 12 | 1,2,2 | 27 |
| 13 | 0,3,3 or 1,2,3 or 2,2,2 | 29 |

These are necessary profiles. Nothing here guarantees that any
is realizable through order 30. A further sign test in §3 below
requires at least three interior triples for every such profile.

## 2. Interior choices and the types of their demands

Fix the frame as the coordinate axes. Call a ray with all three
coordinates nonzero interior. Every remaining non-axis ray lies
in just one of the three coordinate planes Hᵢ. Rays on different
planes cannot be perpendicular, since their one overlapping
coordinate gives a nonzero product.

Every listed triple avoiding the axes is either an interior triple
or a **side base**, two interiors and a ray in Hᵢ. Indeed two
non-axis plane rays in a base would lie in the same plane, making
the third ray an axis. A side base gives a labelled edge xy of
interiors with label i.

We may add the axes and their triple and complete all plane
rays in perpendicular pairs, requiring a 1 in each triple formed
by such a pair with its axis. In each Hᵢ we also add the in-plane
normal hᵢ(x) of every interior x and its perpendicular mate. These
additional requirements only strengthen the system. Keep the
original list of triples avoiding the axes, including its side
bases. **Do not add further requirements on triples avoiding the
axes.** Interiors outside the retained triples can all be set to
zero. This is the modification of
[047 §1](../interior/047-twelve-interior-rays.md) needed here.

Choose axis a and some interiors S. Require that S hit all interior
triples and every side edge of label a, since that plane is zero.
In each plane i different from a there are two kinds of demands.

* Each selected x demands zero on hᵢ(x).
* Each side edge xy of label i missed by S demands one on its
  normal hᵢ(x) = hᵢ(y).

We can complete the choice exactly when S is independent, no two
demands in a plane for the same value specify perpendicular
normals, and no two opposite demands specify the same normal.
Indeed each perpendicular pair in such a plane needs exactly one
selection. These tests suffice separately on every pair. In a
side base already hit by S the selected interior has put zero
on its normal.

## 3. Five bases leave only three patterns of octants

Label the four projective octants 0,1,2,3 by the exceptional sign,
with 0 for equal signs. In cyclic coordinates i,j,k put
σᵢ(x) = sign(xⱼ xₖ). This is positive in octants 0 and i, and
negative in the other two. Call the two octants with a fixed σᵢ
one sign class for i. Perpendicular interiors have distinct
octants. In an interior triple exactly one octant is absent.
A side edge of label i uses the two octants of a sign class
for i. The two projections onto Hᵢ are parallel.

The following elementary test also applies with more than five
bases. Take one octant C **present in every interior triple**.
All interiors in C form an independent set S hitting those triples.
For any i the side edges it misses have the sign opposite to C
for i. Therefore the zero demands in Hᵢ have one sign at their
supplying interiors and the one demands have the opposite sign.
There can be no clash in §2. To prevent a colouring, for each
i there must be a side edge of label i missed by this C.

Let g be the number of interior triples among t residual bases.

* If g ≤ 1, there are at least three such octants C. For each
  label i there must be two side edges, one in each sign class.
  Thus t ≥ g+6.
* If g = 2, there are at least two such octants. Any two distinct
  octants agree in σᵢ at just one i. For the other two labels we
  need two side edges each and for that label at least one.
  Thus t ≥ 7.
* If g = 3, at least one such octant remains and each label needs
  a side edge. Thus t ≥ 6.

At t = 6, g = 0 would give at most twelve interiors in the retained
triples. Any other interior belongs to no listed base, so can be dropped
without restoring colourability. This is excluded through order 30
by 047c, applied before adding any axes or plane rays.

Suppose now t ≤ 5. We have g ≥ 4, with at most one side edge.
No octant can be present in every interior triple. Consequently
the octant words of the triples must include

    012,   013,   023,   123.

After renaming octants the only possibilities for the remainder
are nothing, the side edge 01, or the additional triple 012.
All permutations of the octants are realized by axis permutations
and sign changes.

## 4. Checking the three patterns

The [checker](six.py) uses the geometric relations of 047 and
the signed order propagation in [log_order.hpp](../interior/log_order.hpp).
Run in this directory with a C++20 compiler supporting __uint128_t.

    python3 -B six.py

**Initial graphs.** Partition the occurrences of each octant
arbitrarily to identify equal interior rays. Put edges on each
interior triple and the possible side edge. Reject two contexts
sharing two rays, a four-cycle, or an extra triangle at this
stage. Each initial edge already has its unique common normal
specified by its context. For a side edge this normal lies on
a plane, and for an interior triple it is the third interior.
Remove duplicates under octant permutations preserving the
context multiset and the associated context permutations. This
gives 10, 284 and 196 graphs respectively, 490 in total.

**Possible blocking relations.** Write

    lᵢ(x) = log |xⱼ/xₖ|,        vᵢ(x) = σᵢ(x) lᵢ(x).

The normals of x and y in Hᵢ belong to the same perpendicular
pair precisely when vᵢ(x) = vᵢ(y). Their σᵢ then determine
whether they coincide or are perpendicular. For every choice of
a and S in §2 meeting the required triples and side edges and
independent in the initial graph, make a row of all possible
blockers. A blocker is an additional perpendicularity between
two members of S or an equality of vᵢ values that would give one
of the clashes in §2. Some blocker must hold in each row.

[relations.cpp](../interior/relations.cpp) branches on the first
true blocker of an unhit row as in 047 §4. Equality classes merge
transitively. A four-cycle is impossible. Interiors projecting
onto the same line of Hᵢ cannot have a common interior neighbour,
and parallel projections in two planes determine the interior
ray. These rules and the following comparisons suffice as tests.
The checker only needs necessary conditions and may skip tests.

For perpendicular interiors x and y choose the representatives
so the signs differ at coordinate i only. This i is determined
by their octants. Put

    u = lⱼ(x) + lⱼ(y),            w = −lₖ(x) − lₖ(y).

Dividing the perpendicularity by |xᵢyᵢ| gives

    exp(u) + exp(w) = 1.                                       (2)

Thus u and w are strictly negative. These are strict comparisons
of vⱼ values and vₖ values since both σ signs change. Also keep
comparisons between signed log ratios ±lᵢ(x), closing them by
transitivity, negation and l₁+l₂+l₃ = 0. For two perpendicular
pairs with the same exceptional index i, their three sums of
signed log ratios, using signs + at i and − at j,k, compare in
the same direction. Indeed for p = exp(u) the three sums are

    log((1−p)/p),       −log p,        log(1−p),

all strictly decreasing. A known comparison of both summands
can therefore imply comparisons at the other coordinates.

**Changes from a geometric completion.** The checker generates
temporary copies of the sources. The octants are supplied directly
and up to fifteen interior rays are allowed. There are two important
relaxations in the geometric checks, since a geometric triple may
carry no positive requirement.

* Allow a new perpendicularity between x,y even when their in-plane
  normals coincide, and allow coincidence after perpendicularity.
  These two facts would create a geometric side base.
* Allow an additional triangle made entirely of new perpendicular
  pairs. A triangle using an initial edge is already accounted for
  by its unique third ray.

Thus no assumption that all geometric bases are listed is needed.

**Leaf check.** For every remaining record use the first linear
test of [logs13.cpp](../interior/logs13.cpp), increasing its variable
limit to thirty. Substitute the plane equalities into the linear
forms u,w from (2) by exact elimination, keeping one common positive
scale. If two forms coincide then their partners in (2) must coincide,
by injectivity of exp. Add that equality and repeat. A zero form
contradicts strict negativity. This last test excludes all records.
There is no floating point evaluation of a logarithm or exponential.

| Interiors | Initial graphs | Search starts | Nodes | Leaf records |
|---:|---:|---:|---:|---:|
| 9 | 11 | 0 | 0 | 0 |
| 10 | 143 | 4 | 12 | 0 |
| 11 | 198 | 88 | 300 | 0 |
| 12 | 104 | 104 | 3,505 | 0 |
| 13 | 28 | 28 | 7,603 | 0 |
| 14 | 5 | 5 | 313,160 | 0 |
| 15 | 1 | 1 | 10,994,933 | 63,011 |

The example in the introduction and the enumeration give equality for the
minimum remaining number of listed bases, over all orders.
