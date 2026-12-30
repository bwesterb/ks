# Four starting rays with eleven bases

**Theorem.** In a real ray-critical KS system with 29 or 30 rays
and exactly eleven bases, every base B and at most **four** interior
rays generate the whole system by common perpendiculars. Count all
geometric pairs and bases. The theorem allows arbitrary multiplicity.

We use the exact same greedy procedure as
[034e](034e-five-starts-through-twelve-bases.md). The argument there
shows that it takes at most five starts. Suppose it takes five.
Write M for the number of orthogonal pairs and r for the number of
terminal blocks of size three. The new ingredient is to track
vertices still needing a base as the blocks are added.

## The graph estimate

We obtain the following with a small finite enumeration.

| Order | M−r at most |
|---:|---:|
| 29 | 60 |
| 30 | 63 |
| 30 with both special cases below omitted | 62 |

For a private ray v let m(v) count neighbours outside its sole
base. At order 30 each special case implies

    H = Σ_private max(0,m(v)−2) ≥ 3.

Thus if M−r = 63 on thirty vertices, an angular charge at the
private vertices must lose at least three increments. We first
explain the graph estimate.

## Counting pending bases

Each of the five blocks has 3 ≤ d ≤ 15 vertices, e internal edges
and g edges to earlier vertices. Write a for its internal triangle
count and b for the bases completed with one earlier vertex. Those
b bases use a matching
on the new vertices, by 034. Thus 2b ≤ g. Write t = a+b. Then
Σt = 10. Every size-three block completes one base, by 034e and
the absence of 4-cycles.

In the block graph let U be the vertices in no internal triangle.
Let ν be the size of a maximum matching induced on U. At least
|U|−ν more bases must be used to cover U, including the b just
completed. Indeed only those b bases can cover two of U apiece.
A later base can contain at most one vertex of this block. Put

    c = a + |U| − ν.

If we have a lower bound c₀ on c, at least

    h = max(0, d−3a−2b, c₀−t)

vertices in this block still need a later base.

Keep a lower bound p on the number of vertices still needing
a base. Initially p = 0. On processing this block update

    p ↦ max(0,p−b) + h.

At the end p must be zero. In a terminal block we require h = 0
immediately because it has no contacts to other terminal blocks.

## Small graph inputs

Write f(d) for the maximum number of edges on d vertices without
a 4-cycle. Extend the table of 034b by f(13),f(14),f(15) = 24,27,30.
Here are all lower bounds on a,c used in the count. At other d,e
the lower bounds zero suffice.

| d | e | a at least | c at least |
|---:|---:|---:|---:|
| 4 | 4 | 1 | 1 |
| 5 | 6 | 2 | 2 |
| 12 | 21 | 4 | 6 |
| 13 | 23 | 3 | 6 |
| 13 | 24 | 4 | 7 |
| 14 | 25 | 2 | 6 |
| 14 | 26 | 5 | 7 |
| 14 | 27 | 6 | 8 |
| 15 | 28 | 4 | 6 |
| 15 | 29 | 6 | 7 |
| 15 | 30 | 8 | 8 |

Use the [minimum-degree generation of 034b](034b-six-starting-rays.md#reproducing-the-finite-steps).
Up to order eight keep all graphs. At orders 9 through 15 retain
at least 12, 14, 16, 19, 22, 25, 28 edges respectively. Removing
a minimum-degree vertex at any of these thresholds leaves enough
edges for the preceding threshold. Higher edge counts leave at
least as many, since e−floor(2e/d) is nondecreasing. The numbers
of graphs retained from order nine are 84, 258, 1128, 1098, 957,
843, 876.

## Limits on contacts

The blocks are connected, so d−1 ≤ e ≤ f(d). A nonterminal
block has g ≤ d−1. A terminal block has g = d and cannot have
size four. The first block is nonterminal.

For the first block, g plane rays of B induce a matching.
If g = d−1, then e ≤ d−1 by 034b. More generally

    e ≤ f(d−g) + floor(g/2) + g + binomial(d−g,2).

Indeed each plane ray with l neighbours among the other d−g
vertices contributes at most 1+binomial(l,2) edges to the cut,
and the corresponding pairs occur at most once.

For a later block D, suppose every preceding nonterminal block
has size three. Then the following limits apply.

    g = d     implies e ≤ 3d/2,
    g = d−1   implies e ≤ 3(d−1)/2 + 4.

For d = 3 these are immediate. Otherwise take the last preceding
block after B supplying a contact to D as in 034e. If none exists
then all contacts come from B, and the plane matching gives the
limits. The supplying block must be nonterminal. The first limit
is the claim of 034e. For the second, the proof there works for
any d. In its notation for a triangle C the additive term is
4+[a>0]−a/2, at most four after the extra half-edge saving for
a = 1. For a path C, the bound is 3(d−1)/2+5−b for b ≥ 1 and
(d−1)/2+5 at b = 0.

## Two special blocks on thirty rays

**A terminal block with d = 14 and e = 25.** Enumerate matchings
on its edges outside triangles. Require them to cover U and have
3a+2b ≤ 17, since only 33−30 = 3 excess base incidences are
available. Every vertex of the block has one earlier neighbour
and no later neighbours. Its multiplicity is its number of internal
triangles plus the indicator of being matched. Each private vertex
contributes max(0,internal degree−3) to H. Of 208 graph and
matching choices in the check, the minimum sum is three.

**A block with d = 15, e = 28 and g ≥ 13.** All four remaining
blocks have size three. Thus t = 6 in the large block. No vertex
can still need a base after this block. In fact a later size-three
block either completes an internal triangle or uses one earlier
vertex and itself leaves a vertex still needing a base. The
number pending can never decrease afterwards. So c ≤ 6.
Exactly eight graphs remain at that bound. They all have a = 6
and U empty. The eighteen internal incidences use all three
excess incidences, so multiplicities on the block are final.
Summing max(0,internal degree−3) on its private vertices and
subtracting two for possible missing contacts leaves at least
five. Any later contacts can only help.

## The finite maximisation

Start with n−3 vertices left, ten bases left, five blocks left,
p = 0 and three edges in B. Try all next block sizes and costs
t, all permitted e and a ≤ min(t,floor(e/3)) with the stated
lower bounds, and put b = t−a. Use the largest g permitted by
the contact bounds and check 2b ≤ g. Add e+g to the score, with
one subtracted for a terminal triple. Once a terminal block is
used only terminal blocks may follow. Stop when the vertex,
base and block counts and p all reach zero. This maximises an
upper bound on M−r. Running again on thirty vertices with the
two special blocks disallowed gives the last row of the graph
estimate.

## Angular contradiction

Use units of A = 0.0155524 and put C = 0.0039710 as in 034b.
Let j = 1 just in the case of thirty vertices and M−r = 63,
and otherwise j = 0. Write h = 3j, so h ≤ H. Then

    M ≤ 2n+2+r+j.

At a private vertex each unit of H costs at most 0.169 units
of charge beyond the first two, by the private increments of
[011](../twelve-bases/011-bowtie-bound.md). Hence the linear
estimate can be lowered by 0.831h.

Write w = 33−n, s for the number of shared vertices and W for
the number of pairs of shared mates. With E = M−33, the linear
bound (1) of 034b at n = 29 gives at most 2E+8+8C/A before this
saving. At n = 30 we claim at most 2E+4+8C/A.

* If s ≤ 2, put W ≤ 1 into (2) of 034b, using W = 0 at s = 1.
* If s = 3 and W ≤ 2, put W = 2 as an upper bound in (2).
* At W = 3, all three shared vertices are together in a base,
  and each belongs to one more base. A shared vertex losing
  the common base can be charged only if it won its other base,
  a cost of at most two by the single-comparison estimate. When
  winning the common base it can be charged only by an extra
  neighbour, costing at most m. This gives at most 2E+6 in
  total, as in [029b](../lower-extras/029b-unequal-bases.md).

At both orders we have the following upper bound on the total.

    62 + 2r + 2j + 8C/A − 0.831h.

For a second bound, Σq = 2E+2W ≤ 64+2r+2j. Use the tangent
at two from 034b, paying just one for each of the 3r degree-three
vertices of the terminal triangles. At private vertices we can
also remove h of the increments beyond degree four and charge
them at 0.169 apiece. Indeed the tangent has slope between
0.169 and 0.31 and we may take its height at two to be exactly
two for the upper estimate. This gives the bound

    66 − 3r + 0.169h + 0.31 max(0,5r+2j−2−h).

At r = 0 the first bound suffices. For 1 ≤ r ≤ 4 the second
is at most 64.127. In every case the total charge is less than
1/A. This contradicts uncolourability.

Run `python3 -B check_four.py` here for all new finite steps.
The [checker](check_four.py) imports the small graph routines
and directed arithmetic of 034b. It uses no candidate lists
or library of nonembeddable patterns.
