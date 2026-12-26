Twenty-first round (26 December): the covering conjecture, and why it is false
===============================================================================

[index](../IDEAS.md) | [previous](20-checked-searches.md) | [next](22-colouring-rules.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Ten agents looked for something small that would give the bound 30, two
worked on types, and twenty on the one idea that four of the ten had
found independently.  That idea is false.  Raw work in
`~/ks-results/agents/ideas3`, `round21` and `cover31`.  The bound stays
28, provisionally.

1. The conjecture
-----------------

Point an arrow u and give a ray colour 1 if it is within 45 degrees of u.
Two orthogonal rays are never both 1 (for almost every u).  A base
*fails* at u if none of its rays is within 45 degrees; that is so for
12.13% of the arrows.  A **cover** is a set of bases of which at every u
at least one fails.  Every Kochen-Specker system is a cover; a cover need
not be a system, since other colourings may exist.

> Conjecture (O14, F11, F15, O11): every cover has at least 31 rays.

It would have given the bound 31.  The evidence: none of 21,153 real
systems contains a cover on fewer than 31 rays; in sets of rays with
simple coordinates 31 is the exact minimum; the optimised patterns on 28
to 30 rays left at least 2.8% of the sphere.

2. It is false: 17 bases on 28 rays
-----------------------------------

![Sixteen bases on 25 rays leave three holes; one more base fails on triangles that contain all three](../writeup/img/three-holes.svg)

**Certified** (A3, `experiments/covering/cert.py`; the argument read and
the program run by the main session, and the cover confirmed by separate
code):

 * 16 bases use 25 rays with coordinates in Z[a], a^3 + a^2 = 1,
   a = 0.75488; 1/a is the plastic number.  By a count of parameters this
   core should not exist; one of its conditions follows from the others.
 * The 17th base shares no ray with them.  It is fixed in the certificate
   by three orthogonal pairs, but it has room: small turns still cover.
 * 57 orthogonal pairs, 15 colourings.  So it is no system.

The search began at random arrangements and merged rays.  It first had to
reach the numbers of Peres (13 bases, 33 rays) and Conway-Kochen (17, 31)
from random starts.  A second search with other code (A1) found covers
with 17 bases on 28 rays as well.

More covers that are no systems, each checked with separate code:

| rays | bases | what |
|------|-------|------|
| 29 | 19 | all coordinates in Z[a] (A2) |
| 31 | 17 | Conway-Kochen with one base turned by -0.39 to +0.17 degrees; 67 of the 71 pairs are left (P3) |
| 31 | 18 | whole coordinates up to 5, 68 pairs (A7) |

Why everybody missed it.  The sets with simple coordinates do not contain
the plastic number; nobody had tried 17 bases on 28 to 30 rays; the
optimisers stopped too early.  **A pattern that holds for our real systems
is weak evidence**, because nearly all of them are relatives of the cube.
The same warning goes for the rule of 23.

![Table of rays against bases with the distance from covering; covers exist from 17 bases on 28 rays, and from 13 bases on 33 rays](../writeup/img/cover-frontier.svg)

3. What is left: few bases
--------------------------

> Partial statement: at most 13 bases on at most 29 rays are no cover.

For systems it would remove at least 63% of the time of order 28, and of
order 29 only the sparse part.  It is probably true.  The least uncovered
part found is 1.2% for 13 bases on 29 rays (A1; recomputed), with 0.74
degrees to spare; in every finite set that was finished, covers with at
most 14 bases have at least 33 rays.  Proved is little: a cover needs at
least 9 bases, and hence 15 rays.

Routes to a proof that are closed:

| route | why it fails | by |
|-------|--------------|----|
| adding up areas | reaches 9 or 10 bases | P9, P1 |
| hinged trees of bases | a shared ray costs only 2% of the sphere; the areas add up to 1.04 or more | P1 |
| averages over chosen arrows | near-covers leave one small hole, in no fixed kind of place | P5 |
| counting round one ray | bounds the bases through a ray, not the number of rays | P2 |
| Euler's formula | the counts belong to the circles, not to the bases | P3 |
| comparing two bases at a time | **impossible**: explicit chances for 11 bases on 28 rays agree with real ones on every pair, and yet one base always fails (sums recomputed) | P7 |
| three at a time, counts only | the bound is 0 at 13 and 14 bases; open at 12 | P7 |
| choosing a ray from every base | exact test, but the space of 14 angles comes back | P4 |
| local optimality | sharp local optima are everywhere | P10 |
| all patterns by computer | about 9,400 patterns on exactly 29 points, 4 to 20 core-years each before certification | P6, P8 |

Useful by-products: pulling a shared ray apart keeps a cover, so only
patterns on exactly 29 points matter (P8); two orthogonal rays with a
base through each always cover a disc round their midpoint (P5); one
pattern of 10 bases on 21 rays is certified not to cover (P6).

Sets other than a cap do not help.  A quadratic form that is never
positive on two orthogonal rays lies inside a cap (P11, P12), and on the
28-ray cover no cone with all inner products positive meets every base.

4. The greedy rule survives, just
---------------------------------

Go through the rays from near to far and give 1 unless an orthogonal ray
has it.  This uses all pairs.  Share of arrows for which it works, for
the worst sets found (recomputed):

| rays | 28 | 29 | 30 | Conway-Kochen, Peres |
|------|----|----|----|----|
| greedy works | 3.2% | 1.7% | 1.0% | 0 |

"Greedy works for some arrow on at most 30 rays" would give 31.  It is
not broken, but the search that says so does not find Conway-Kochen from
random starts.  On one of the worst sets a random order does as well as
the order by distance, and on average more than one base fails, so an
argument by averages is excluded.

A search that lowers this share (P12) did find Conway-Kochen without
being given coordinates, in one of nine runs.  Before it is used below 31
rays it has to find Peres.

5. Types
--------

 * **A ray that can never be 1 needs only 20 rays** (T2): 38 pairs, 11
   bases, coordinates in the field of sqrt(sqrt 2 - 1);
   `experiments/minimal/check20.py`, checked with separate code.  That 19
   are not enough, and that the set is unique, rests partly on numerics.
 * A part of a system may be replaced by one with the same or a smaller
   type if it exists with the free rays in the *same position*, not just
   with the same graph (T1).  A search that knows no angles cannot use it.
 * None of 1,818 stored candidates has a cut of three rays that types
   forbid; in half-filled structures such cuts hardly occur.
 * Stopping when some ray can no longer be 1 saves 10 to 20%, and the
   list for it would cost 25 to 40 CPU-hours.  Not done.

6. Other proposals of the ten
-----------------------------

 * **Kempe chains (F13, proof checked).**  The rays have a proper
   4-colouring by octants, for every rotation.  A colouring follows
   unless one chain in two of the colours joins two bases of the wrong
   kind.  A third rule beside greedy and matching; not pursued.
 * **Greedy on a circle (O15, proof checked).**  For every ray r of a
   system greedy fails at one base or more, on average over the arrows
   orthogonal to r.  Better than the sphere: 0.80 against 1.04 on the
   worst flat set.
 * **Every ray at least four partners, or a ray with three (O15).**  The
   first case made 13 sparse structures 9 times faster.  Not tested for
   errors.
 * **A solver that counts**, for sparse structures (three agents): not
   tried.
 * **Signs and sines in one calculus (F14).**  In a plane the angles add
   up; once the signs are known this gives linear conditions beside the
   products.  Refutes 962 of 1038 library graphs, products alone 845.

7. Rays two apart
-----------------

A question that came up: what is the graph in which two rays are joined if they
are two apart?  They are exactly if the ray orthogonal to both is in the
set, so its edges fall into planes, one for each ray.  It is where the
products of sines live: cos^2(p,t) = sin^2(p,r) sin^2(q,t) takes two
edges of it and gives a pair at distance three.  In Conway-Kochen 15% of
the pairs are orthogonal, 49% two apart, 35% three apart.

 * The share does not separate: false graphs on 31 rays have 42 to 50%.
 * It is no easier to search: 226 edges against 71, and as many cases.
 * Angles that add up in the planes together with products between them
   are the calculus of section 6.  It does not refute the four candidates
   of order 26 that products leave.

8. A system with the plastic number
-----------------------------------

The rays with entries up to a^4 contain a system of 42 rays, 96 pairs and
26 bases, and none smaller (A2; `experiments/covering/ks42_plastic.txt`;
uncolourable and every ray needed, checked with separate code).  It does
not contain the 13 rays of Yu and Oh, and pairs - bases - rays is 28.  An
earlier agent had met a system of 42 rays in this field.
