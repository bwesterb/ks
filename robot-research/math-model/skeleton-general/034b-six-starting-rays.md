# Six starting rays beyond any frame

**Theorem.** In a ray-critical real KS system on at most 30 rays,
choose any base B. At most **six further rays**, all with no zero
coordinate in B, generate every remaining ray by common perpendiculars.
This allows arbitrary multiplicities. Up to rotation it leaves at most
twelve real input parameters.

As in [034](034-seven-starting-rays.md) we may use the full graph of
orthogonal pairs. A search would still need the discrete instructions.
The [checker](check_six.py) needs no KS data, solver or external library.
It verifies small graph bounds and angular inequalities used below.

## Choosing the next ray

Use the closure in 034. Start with B. A vertex is on the boundary if
it is unknown with one known neighbour. Every other unknown vertex
has no known neighbour, since the current set is closed.

While there is a vertex of the second kind, **start with one of
that kind**. Each connected component of the unknown graph contains
a boundary vertex by connectivity. Hence some boundary vertex x is
adjacent to a vertex y with no known neighbour. Consider a base at x.

* If it contains a known vertex, start with y. This recovers x and
  the last member of the base.
* If all of it is unknown and a mate of x has no known neighbour,
  start with that mate. This recovers x and the other mate.
* If all three are boundary vertices, start with y. This recovers x
  and both mates, using their known neighbours.

Thus a step adds at least three vertices, counting the start.
Give priority to the following case, needed at the end of the proof.
If there is a wholly unknown base of three degree-three vertices
with one or two on the boundary, start with one of its members off
the boundary. The second case above applies.

Once every unknown vertex is on the boundary, each remaining
component takes just one start. In fact one vertex propagates
through the component since each new vertex already has a known
neighbour outside it. Each component has minimum internal degree at
least two, so this still adds at least three vertices. Call these
last components **terminal blocks**. For a terminal block choose an
interior start relative to B, which is possible by 034. All starts
before the terminal blocks are automatically interior. The first
block after B is always before the terminal blocks, since a non-axis
plane ray must have an interior neighbour by 033.

## Bounds per block

By 034 the procedure uses at most seven starts. Suppose it uses
exactly seven. Then n ≥ 24. Let d be the size of one of their seven
blocks. The sum of d−3 is n−24 ≤ 6, hence 3 ≤ d ≤ 9. Let e count
edges within the block and g count edges to the preceding closed set.
Write t for the number of bases completed in this block.

Use f(d) for the maximum number of edges on d vertices without a
4-cycle. These are the bounds we need.

| d | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| f(d) | 0 | 0 | 1 | 3 | 4 | 6 | 7 | 9 | 11 | 13 | 16 | 18 | 21 |

As in 034, t consists of the triangles in the block and a matching
of edges outside those triangles. Each matched pair has an earlier
common neighbour. For each graph on 3 through 9 vertices we check
the number of triangles plus the maximum size of such a matching.
It is **at most d−2**. In the case t = d−2 the check gives all of
the following.

1. d ≤ 6 and e ≤ d.
2. At d > 3 the minimum internal degree is at most one. Hence a
   terminal block with equality must have d = 3.
3. At d = 5 or 6 there is one triangle and a matching of size d−3.
   At d = 6 this puts every vertex on the boundary before the step,
   impossible for a block before the terminal phase. At d = 5 four
   vertices are on the boundary. This cannot be the first block,
   since two vertices of its triangle would then be non-axis plane
   rays, whose common perpendicular is an axis by 033.

Thus equality implies d ≤ 5, with d ≤ 4 in the first block.

For general d write δ = f(d)−d, except that we put δ = 0 whenever
t = d−2. We have e ≤ d+δ. Also g ≤ d, with g ≤ d−1 before the
terminal blocks by our choice of start. The first block satisfies
the stronger **e+g ≤ 2d−2+δ**. This follows at once if g ≤ d−2.
Otherwise all but one vertex in this block are non-axis plane rays.
Their edges form a matching of mates. The remaining vertex can touch
at most one member of each pair, since they already have a common
perpendicular. Hence e ≤ d−1.

Let p ≥ 1 count the blocks before the terminal blocks. Counting
all orthogonal pairs M and all bases T gives

    M = 3 + Σ(e+g) ≤ 2n−4−p + Σδ,
    T = 1 + Σt     ≤ n−16.

For n from 24 to 30 the largest possible sums of δ are bounded by
0, 0, 1, 1, 2, 3, 4 respectively, by partitioning n−24 into
increments d−3.

## Bounds from all directions

Keep the notation of 034. There are w = 3T−n ≤ 12 excess incidences,
s shared rays, W pairs of shared mates and E = M−3T extra pairs.
Write k for multiplicity, m for extra degree, z for the number of
shared mates of a shared ray (zero at a private ray), q = m+z.
The charge argument of 034 requires

    1 ≤ 2A(E + f(w)) + 2C(2w − f(w)),                  (1)
    A = 0.0155524,    C = 0.0039710.

Here are details allowing k > 2. At a private ray use mA. At a ray
in two bases use qA+(4−z)C from
[013](../flat/013-flat-pair-budget.md#winners). This bound is local
and permits mates of arbitrary multiplicity. For k ≥ 3 use the
circle bound F(k,q) in 034. Put H(u) = F(1,u), so F(k,q) = kH(q/k).
The tangent of concave H at 4/5 has slope below A and intercept
below 0.6A. Thus F(k,q) ≤ A(q+0.6k).

Let K be the sum of k over rays of multiplicity at least three.
It is at most 3(w−s) since k ≤ 3(k−2) there. Also
Σ(2k−z) over all shared rays is 2(s+w−W). Adding all local
bounds and allowing the nonnegative C term on the higher
multiplicities too gives the upper bound

    2A(E+W) + 1.8A(w−s) + 2C(s+w−W).                  (2)

This increases with W, which is at most f(s) by the absence of
4-cycles. When w > 0, s ≥ 1 and f(w)−f(s) ≥ w−s by the table.
Thus (2) is at most the right side of (1). When w = 0 the two
expressions agree.

The table gives the upper bound from the blocks, using p ≥ 1,
and the lower bounds from (1), starting at T = ceil(n/3) and
ending at T = n−16.

| n | M at most | First T | M at least for successive T |
|---:|---:|---:|---|
| 24 | 43 | 8 | 57 |
| 25 | 45 | 9 | 58 |
| 26 | 48 | 9 | 59, 58 |
| 27 | 50 | 9 | 60, 59, 57 |
| 28 | 53 | 10 | 61, 59, 56 |
| 29 | 56 | 10 | 62, 61, 58, 55 |
| 30 | 59 | 10 | 63, 62, 60, 57, 53 |

When T = n−16, every block has t = d−2. All δ vanish. The first
block can use at most one unit of the sum n−24 of d−3, each other
block before the terminal ones at most two and the terminal blocks
none. At n = 29 we get p ≥ 3 and M ≤ 51. At n = 30 we get p ≥ 4
and M ≤ 52. This excludes the last column entry in each of the
last two rows.

## The remaining case on 30 rays

Now T = 13 and 57 ≤ M ≤ 59. There is exactly one block with
t < d−2. Call it D. Only D can contribute to Σδ, with at most
four, attained only at d = 9.

Let r count terminal blocks with three vertices. Each is a triangle
because its internal minimum degree is two. All three vertices have
degree three in the entire graph, since each has one earlier neighbour
and no neighbour in another terminal block. In particular k = m = 1
at each of these vertices. We have

    M ≤ 56−p+4 ≤ 54+r.

Indeed p ≥ 6−r, with equality only if D is terminal and larger
than three. Hence r ≥ 3.

**Five or more such triangles.** Use mA = A at fifteen of their
vertices. For the other vertices Σk = 39−15 = 24 and
Σq = 2E+2W−15 ≤ 40+26−15 = 51. By concavity of H and its
monotonicity, the sum of their F(k,q) is at most 24H(51/24).
The tangent at 2 has slope below 0.31A and H(2) ≤ 2A. Thus the
whole charge is at most (15+48+3·0.31)A < 1.

**Four such triangles and M = 57.** Here E = 18. If any ray has
k > 2, we have s ≤ 8. In (2) take W = f(s) and then s = 8,
using the same monotonicity as for (1). This gives

    (36+22+1.8)A + 12C < 1.

So we need only k ≤ 2. In units of A, use these local charge bounds.

| Multiplicity | Bound in units of A |
|---:|---|
| 1 | 2 + 0.705(q−2) |
| 2 | 4 + 0.705(q−4) + 0.109(4−z) |

For the first line use the two slopes A and 0.002624 of
[011](../twelve-bases/011-bowtie-bound.md#selection-and-accounting).
For the second, q ≥ 4 follows from the tangent at 2. For q ≤ 4,
check the better of F(2,q) and zA+F(2,m), using for m = 1 the
sharper one-blocker estimate (3G(2/3)−2G(1))/2 of 013 in place
of F(2,1). If a mate beats a shared winner, the shared ray must
have won its other base. This event costs at most A per mate.

Use the exact allowance A for the twelve vertices of the four
terminal triangles. For the rest Σk = 27 and Σq = 24+2W.
The nine shared rays have Σ(4−z) = 36−2W. The sum in units of A
is therefore at most

    12+54 + 0.705(24+2W−54) + 0.109(36−2W)
      ≤ 66 − 4·0.705 + 10·0.109 = 64.27,

using W ≤ 13. Again 64.27A < 1.

## Why the priority rule matters

Only (r,M) = (3,57) or (4,58) could remain. Both attain the bound
54+r exactly. Thus D is terminal with d = 9. All other blocks have
d = 3, since D uses all six units of d−3. There are p = 3 or 2
blocks before the terminal ones. Call them D₁ through Dₚ.
Every Dᵢ with 2 ≤ i ≤ p must contribute five edges, hence is a
triangle with exactly two contacts to the preceding set. D₁
completes one base, so it contains at least one edge.

Each terminal triangle has three contacts to B and the Dᵢ taken
together. It can have at most one to any single triangle among them.
In fact different contacts must use different outside vertices
and two such outside vertices cannot be adjacent, by the absence
of a 4-cycle. It can have at most two contacts to D₁.

Right after D₁ every terminal triangle has at least one known
contact, since at most two more Dᵢ are available. Each also has
at most two. If none touched B this follows from the bound for D₁.
If one touched B, the priority rule made D₁ a triangle of degree-three
vertices, since it had just three places. B and D₁ then contribute
at most one contact each.

Consequently D₂ is given by the priority rule and is itself a
triangle of degree-three vertices. Two of its three outside contacts
go to earlier vertices, leaving at most one for the r terminal
triangles. At least r−1 of them still have only one or two known
contacts. If D₃ occurs it is subject to the same rule and can supply
at most one more contact. Since r ≥ 3, some terminal triangle still
lacks a contact when the terminal phase begins. This contradiction
proves the theorem.

## Reproducing the finite steps

Run `python3 -B check_six.py` in this directory. The angular
checks use [directed arithmetic](../enclosures.py). The graph check
uses only the relabelling routine in [flat-data](../flat-data/check.py).

Generate graphs by adding a vertex of minimum degree j. Its old
neighbours cannot have a common neighbour in pairs. A vertex of old
degree j−1 must be included among them, and no old degree can be
smaller. These conditions suffice to extend a square-free graph.
Deleting a vertex of minimum degree proves completeness, including
disconnected graphs. Equal stored adjacency tuples are always
relabellings of the same graph.

Up to nine vertices the checker keeps all graphs. At orders 10,
11 and 12 it keeps graphs with at least 15, 18 and 21 edges
respectively. The thresholds are sufficient because removing a
minimum-degree vertex from a graph of order d with e edges leaves
at least e−floor(2e/d) edges. The counts from orders 7 to 12 are
117, 351, 1,230, 36, 11, 3. I also obtained these counts with
nauty `geng -f` at the same thresholds.
