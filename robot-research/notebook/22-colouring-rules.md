Twenty-second round (26 December): colouring rules and triangle rules
=====================================================================

[index](../IDEAS.md) | [previous](21-the-covering-conjecture.md) | [next](23-sharper-rules.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

The covering conjecture of round 21 was false.  This round looks for a
rule that survives, and for what such rules say about the graph.  No
proof of 31 came out.  What did: rules that count triangles, with short
proofs, and a solver that is about twice as fast on order 28.  The bound
stays 28, provisionally.  Raw work in `~/ks-results/agents`: `partial13`,
`repair3`, `wedge`, `balance`, `fourtri`, `next`.  The checks on named
sets below can be repeated with `experiments/colouring-rules/check.py`.

1. The graph of a cover
-----------------------

![The cover on 28 rays beside Conway-Kochen: 6 orthogonal pairs outside the bases against 20](../writeup/img/cover-graph.svg)

The cover on 28 rays has 57 orthogonal pairs, only 6 of them outside the
bases, and the graph is 3-colourable; that of a system never is.  "Covers
on at most 30 rays are 3-colourable" is nevertheless **false**: it fails
on 29 rays.

At most 13 bases on at most 29 rays (section 3 of round 21) stays
unproved after eight more agents.  The least uncovered part is now 1.07%;
the greedy rule leaves 0.997 bases without a 1 on average at 13 bases on
27 rays, so averages are used up.  Useful: a set covers the sphere if the
bases without r cover the circle at 45 degrees round r, for every ray r.

2. Five rules for a colouring
-----------------------------

Write c for a colouring and v, w for its 1s (orange in the figures).

| rule | c passes if |
|------|-------------|
| 45 degrees | all 1s are within 45 degrees of one arrow |
| wedge | there are orthogonal arrows p, q with (v.p)(v.q) > 0 for every 1: all 1s are nearer to one arrow a than to another arrow b |
| soft cap | for some arrow u the sum of max(0, 1 - 2(u.v)^2) over the 1s is below 1 |
| clump | for every 1 the mean of (v.w)^2 over all 1s, itself included, is above 1/3 |
| balance | c is *not balanced*: no weights >= 0 on the 1s make sum w v v^T the identity |

For each rule: "every set on at most 30 rays has a colouring that passes"
would make 31 the minimum, since a system has no colouring at all.

![Implications between the five conjectures: all lead to the balance conjecture, which gives 31; the 45-degree one is false](../writeup/img/rule-implications.svg)

**Every rule implies the last.**  Suppose sum w v v^T = I.  The trace
gives sum w = 3, and w <= 1 for unit vectors.

 * Wedge: p^T I q = 0, but sum w (v.p)(v.q) > 0.
 * Soft cap: sum w (u.v)^2 = 1, so sum w (1 - 2(u.v)^2) = 1, which is at
   most the penalty.
 * Clump: sum over v of w_v (v.x)^2 = 1 for every 1 x.  Sum over the m
   ones: m = sum w_v (row sum of v) > 3 m/3.

A 45-degree cap has penalty 0 and lies in a wedge.

**Balanced sets are known** as *scalable frames*: Kutyniok, Okoudjou,
Philipp and Tuley prove that a set of vectors is balanced iff no
quadratic form with trace 0 is positive on all of them (theorem 3.2 of
arXiv:1204.1880).  So a colouring passes the last rule iff it lies in the
positive region of such a form; the wedge is the form with values 1, 0,
-1 on three axes.

![Regions given by a score that adds up to zero, and four balanced directions](../writeup/img/balance-rule.svg)

![A cap, a wedge, and how a wedge forces colours along a chain](../writeup/img/wedge-rule.svg)

**What separates them** (checked, except where noted):

| set | wedge | soft cap | clump | balance |
|-----|-------|----------|-------|---------|
| cover, 28 rays, 15 colourings | 15 | passes | 9 | 15 |
| **33 integer rays**, 12 colourings | 0 | fails, 3.93 | 0 | 0 |
| 35 rays, 1 colouring (`s35.txt`) | 0 | fails | 0 | 0 |
| 37 rays, 1 colouring (`sep37.txt`) | 0 | fails | 0 | **1** |

 * The 33 rays: whole coordinates up to 2 with squared length 1, 2, 5 or
   9; 78 pairs, 14 bases.  Colourable, but every rule fails; for the
   wedge and balance exactly, in whole numbers.  So the conjectures have
   at most two rays to spare.
 * A set on which the wedge works and soft cap and clump fail has 35 rays.
   One with 38 rays has a clump and no soft cap (thin margin), one with 34
   a soft cap and no clump; the last two not recomputed.
 * One colouring only: nine rays evenly round a cone, 60 degrees from its
   axis, are a clump, but no wedge or soft cap holds them.
 * Open: does a clump for a set imply a wedge for the set?

3. Attacks
----------

| search | result up to 30 rays |
|--------|----------------------|
| subsets of about 300 sets of rays, nearly all finished | no set defeats a wedge; for coordinates up to 4 the least colourable one is the 33 |
| about 860 more, heuristically | none |
| random starts, about 17 to 20 bases | none; wedges still work for 4.4% of the arrow pairs at 30 rays.  Finds Conway-Kochen by itself |
| random starts, at most 14 bases | none, but weak: finds the 33 in about 1 of 100 runs |

No proof is in sight.  Every attempt stopped at the same place: a 1 that
does not fit has to be exchanged for a neighbour, which forces another
exchange, and so on along a chain.  Excluded are averages, topology,
induction, the colouring of greatest energy (not a clump on the cover of
28) and larger regions: a colouring is *acute* if signs can be chosen
that make all products of its 1s positive.  This contains the octant, the
45-degree cap and the cone on a pentagon of Gauss's pentagramma, and an
acute colouring is never balanced (Perron), but on the cover of 28 rays
none of the 15 colourings is acute.

4. Triangle rules
-----------------

> **Rule 1.**  In the graph of a Kochen-Specker system, remove all
> neighbours of any vertex.  At least four triangles are left.
>
> **Rule 1'.**  At least five, if the vertex is in at most two triangles.
>
> **Rule 2.**  For two joined vertices in no common triangle, remove the
> neighbours of both.  At least four triangles are left.

They hold for every size and need no computer.  Rule 1 is sharp:
Conway-Kochen and Peres have a vertex with exactly four.  For rule 2 the
least number in these two is five and eight.

**Proof of 1 and 2.**  Take three orthogonal axes that are not a base of
the set.  They cut space into four pairs of opposite octants.  Two rays
in one closed octant, without the axes, are never orthogonal (Simmons
1976, who credits a colouring of the sphere to J. Davis; Arends).  So
colour the rays of one octant 1.  A base with a ray in one of the three
coordinate planes has exactly one ray in the closed octant.  A base off
the planes has its three rays in three different octants, so it misses
exactly one of the four.  There is no colouring, so for each of the four
octants some base misses it, and these are four different bases, all off
the planes.  For rule 2 let the axes be the two rays and their normal.
For rule 1 let one axis be the ray and turn the others to a general
position, so that the axes are no base.  All neighbours of a ray lie in
the plane orthogonal to it.

![Seen from above a plane, four bases of Conway-Kochen each spoil a quarter of the circle](../writeup/img/plane-lemma.svg)

The same holds for every plane, whether or not its normal is in the set:
every plane misses at least four bases.  Rule 1' (I2, proof read): with
exactly four left their gaps tile the circle, and each of the twelve
seams needs a base through the vertex, of which there must be three.

How many false candidates break a rule, by counting triangles alone:

| candidates | rule 1 | rule 2 |
|------------|--------|--------|
| 12,339 small ones, 17 to 21 rays | 3 | **12,289** |
| 1622 of 25 to 27 rays | 0 | 9 |

We did not find these rules in the literature; the octant is known.

**All vertices at once.**  Every leftover triangle has vertices that need
four triangles of their own.  The smallest graph that satisfies rules 1
and 2 everywhere has 15 vertices and 10 triangles (the line graph of the
Petersen graph), and it is not embeddable.  So this alone gives no bound
near 28.

5. The ring test
----------------

![Looking along one ray: neighbours are lines, other rays are arrows](../writeup/img/ring-test.svg)

Look along a ray r.  Its neighbours are lines through the centre; turn
the other rays up and they are arrows.  A ray orthogonal to the neighbour
a points straight across a.  Two orthogonal rays that are no neighbours
of r point more than 90 degrees apart.  Take the lines of two neighbours,
which divide the circle into 16 places, and try to place all rays.  If
that is impossible the graph is not embeddable.  It takes about 0.05 ms.

| test | 1622 candidates |
|------|-----------------|
| ring at one ray | 1621 |
| ring at a ray and at its neighbour, linked by l1 + l2 + l3 = 0 for the logarithms of the slopes | **1622** |

No real system was refuted (21,153 for the ring, samples for the linked
one).  Counts by the agents, not repeated.

6. What it does to the search
-----------------------------

Time of the new solver over the old one, order 28, with rule 2, and from
13 bases on the ring test every 30 decisions once 12 pairs are added:

| structures | time |
|------------|------|
| 11 bases | 0.18 |
| 12 bases | 0.25 |
| 13 bases, not flat | 0.43 |
| 13 bases, flat | 0.60 |
| 14 bases and more | 0.63 |

Two of them repeated: 29 s to 10 s, and about 175 s to 66 s.  Rule 1
alone gives nothing.  For all of order 28 this suggests 1200 to 1500
CPU-hours instead of 2400.  The slowest structures have never finished,
so that is an extrapolation.  The review of this solver and its rules found
no errors; see [round 23](23-sharper-rules.md).

 * Refuting structures before the search does not help: rule 1' removes
   4109 of 27,473 with 13 bases, rules and rings together 6080, but those
   are the quick ones (7 of 9838 s in a timed sample).
 * Below 11 added pairs a set can still move freely and no test of
   embeddability bites; only a colouring rule could.
 * Order 29: the structures with 11 to 14 bases, never timed before, add
   at least 2700 hours to the 15,000.  Out of reach.

7. What next
------------

1. Order 28 with every speed-up that passes the review: at least 29 rays,
   or a system on 28.
2. The search for 30 rays that contain Yu and Oh's 13.
3. A rule for structures with one or two rays of degree 3.
4. Certificates for orders 25 to 27.

Dropped: proofs by hand of the rules of section 2, excluding 11 to 13
bases by argument, and more forms of the triangle rules.
