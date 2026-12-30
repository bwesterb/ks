Thirty-eighth round (30 December): all angles at once
=====================================================

[index](../IDEAS.md) | [previous](37-squeezing.md) | [next](39-rings-of-five.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

We looked for a statement that is true for every graph with few bases, and that would exclude 29 or 30 rays.  Quick searches for counterexamples ended several candidates.
One test, with intervals for all angles, excluded everything we had.  Graphs made against it do pass (section 1).  Nothing here is a proof for all graphs, and the bound stays 29.
(Added later the same day: section 3, one case distinction; a correction on graphs that break our older rules; a second program for the angles.  And: graphs with 17 and 18 bases that pass the interval test.)
Raw work: `~/ks-results/agents/{cap2,ten,waste,short}`.

| question | answer |
|----------|--------|
| does one ray against one base always give a contradiction? | **no**: a graph with 11 bases on 29 rays, and easier ones with 12 and 13 bases or 30 rays |
| do the linear equations for all squared cosines? | **no**: exact solution for a graph with 11 bases on 27 rays |
| do all equations, with an interval for every angle? | **no**: it excludes 494 graphs and none of 50 real systems, but 49 graphs with 17 and 18 bases on 29 and 30 rays pass; with 11 to 16 bases none is known |
| can we do without bounds from colourings? | nearly: with **one case distinction** all 251 graphs of two collections, 217 of 243 others, no real system |
| is there a reason without numbers? | often: "three halves"; it fails for some graphs with 10 and 11 bases |
| can few bases force a 0 on few rays? | ten bases do it on 25 rays (exact); fewer than ten not found |
| does the cap rule exclude all graphs with 12 or 13 bases? | **no** for 13; for 12 the known exceptions break an older rule, so that is open |

1. An exact equation for four in a row
--------------------------------------

Write c(v,w) for the squared cosine of the angle between two rays.  For a ray and a base the three values add up to 1.  For two orthogonal rays they add up to at most 1.
For four rays in a row, each orthogonal to the next, more is true:

![Four directions p, a, b, q in a row: the angle between p and q follows from the angles p, b and a, q](../writeup/img/row-of-four.svg)

*Proof.*  Take a and b as the first two axes.  Then p = (0, p₂, p₃) and q = (q₁, 0, q₃), so c(p,q) = p₃² q₃², while p₃² = 1 - c(p,b) and q₃² = 1 - c(a,q).

[Round 27](27-loose-bases-and-angles.md) had this equation, and used it to bound angles: if v = w = 1 is refuted in two forced moves, then c(v,w) ≤ 1/9, an angle of at least 70.5 degrees.
With three moves it is 1/5; for four and five moves the angles are at least 56.0 and 49.4 degrees.  A second program, with its own list of the 30 and 235 cases, confirms both (by an agent).

> **Interval test.**  Give every c(v,w) an interval, at first from 0 to 1.  Shrink the intervals with the three equations and the bounds for pairs that are refuted in at most five moves.  If one becomes empty, the graph is not embeddable.

![The interval test with five moves excludes all graphs in four collections and no real system; the other tests let some through](../writeup/img/which-test.svg)

The second collection was made to survive other tests: the cap rule, or one ray against one base.

**Graphs made against the interval test** (added later the same day).  An agent built graphs step by step so that no interval becomes empty.  With 17 and 18 bases on 29 and 30 rays it found 49.  We checked them with our own programs:

| check | graphs |
|---|---|
| no colouring, no ring of four, rules 1 and 2 of [round 22](22-colouring-rules.md) hold | 49 of 49 |
| excluded by the interval test with five moves | **0** |
| excluded by three halves | 23 |
| excluded by one split (section 3) | 39 |
| excluded by [rings of five](39-rings-of-five.md) | **49**, with certificates in whole numbers |

So none is embeddable, but the interval test does not see it.  Without a bound from colourings its equations can never empty an interval, and these graphs have few pairs with such a bound.
With 11 to 16 bases about a million graphs were tried and none passed; for 11 and 12 bases the bound 1/5 decides (by the agent).

As a test in the search it comes too late: round 27 found that angles say little before a graph is nearly complete.  Its use would be in a proof.

*A rounding error that mattered.*  We had written 70.53 degrees for 70.5288.  Conway-Kochen has exactly this angle, and the rounded value excluded it.

2. Three halves
---------------

Call two rays near if their angle is at most 45 degrees, so c ≥ 1/2.

![Three circles of 45 degrees round the directions of a base only touch](../writeup/img/three-halves.svg)

Near and far follow from each other.  If a and b are orthogonal, c(v,a) ≤ 1 - c(v,b).  If v is orthogonal to x in a base x, y, z, then c(v,y) = 1 - c(v,z).
A chain of such steps from 1 - c(v,x) to c(v,x) says c(v,x) ≥ 1/2.  Two ends are contradictions:

 * **three halves**: v is near all three rays of a base; the sum would be 3/2;
 * **a forced right angle**: two of the three already add up to 1, so the third is 0.  Add that right angle.  If it closes a ring of four, the graph is not embeddable.

![Twelve steps, alternately far and near, that end in: ray 0 is near ray 5](../writeup/img/near-far.svg)

This uses whole numbers only, and a list of steps is easy to check: Lean proves that a correct list excludes the graph (`lean-structure/Interval/`).  It excludes all 232 graphs with 11 bases on 29 rays, and only 60 of 200 with 16 to 18 bases.  Three graphs with 10 and 11 bases survive it and need the bound 1/9.

3. One case distinction
-----------------------

The bounds 1/9 to 49.4 degrees come from colourings.  They can be replaced by one question about one pair.

> **One split.**  Choose rays u and y.  Either c(u,y) ≥ 1/2, so they are at most 45 degrees apart, or c(u,y) ≤ 1/2.  Shrink the intervals in both cases, with only the base sums, the right angles and four in a row.  If both end in an empty interval, the graph is not embeddable.

![Near or far: two cases, each ends in an empty interval](../writeup/img/one-split.svg)

| graphs | excluded with one split |
|---|---|
| 11 bases on 29 rays | **232 of 232** |
| made to survive another test | **19 of 19** |
| 16 to 18 bases, 26 and 27 rays | 189 of 200 |
| order 28, satisfy the linear equations | 28 of 43 |
| real systems (40 pairs each) | 0 of 50 |

Without the split none of these graphs falls.  In the graph where no ray and base give a contradiction, the pair 4, 2 does it.
The idea was in [round 27](27-loose-bases-and-angles.md) as "a refutation with one case distinction", and was not tried then.
A split is a pair and two long calculations, not a short chain, so it is not yet a reason one can read.  Program: `one-split.py`, floating point.

4. What turned out false
------------------------

**A warning first.**  The solvers that made these graphs did not know our older rules.  Rule 2 of [round 22](22-colouring-rules.md) says that an extra right angle leaves at least four bases untouched.
Ten of the 19 made graphs break it, among them all four with 12 bases, and 157 of the 232 with 11 bases.  Such a graph shows that a test alone is not enough, but not that the test together with the rules is not enough.

**One ray, one base.**  If the three bounds for a ray against a base add up to less than 1, the graph is not embeddable.  This excluded all known graphs with 11 bases, and we tried to prove that it always works.
A solver found a graph with three loose bases, four bow-ties and 31 extra right angles where the least sum is **1.049**.  Four programs agree.  It obeys rule 2.  On 30 rays, or with 12 and 13 bases, such graphs are easy to find.
Three halves and the interval test both exclude this one.

**The linear equations alone.**  Without the equation for four in a row, but with the bound 1/9, there is a graph with 11 bases on 27 rays with an exact solution (`linear-solution.json`).
It gives cosine 0 to 74 pairs that are not joined in the graph.  43 of the candidates of order 28 have a solution too.

**The cap rule for 13 bases.**  There are graphs with 12, 13 and 16 bases that the [cap rule](36-the-cap-rule.md) does not exclude; their cheapest inequality needs 29.9% where 29.3% is the limit.
But those with 12 bases break rule 2.  Whether the cap rule and rule 2 together exclude 12 bases is open.

**Regions where one base fails.**  In [round 33](33-the-pattern-rule.md) more than 33.5% of double failures was needed for 11 bases and 8% was proved.  With lower bounds on angles that becomes 13 to 26%, for 12 bases 8 to 25% of
45.6% (by an agent, numerical).  Two circles that touch leave a strip as thin as you like, so this route is closed.

5. Which bases does a direction leave untouched?
------------------------------------------------

Call a base untouched by v if it contains neither v nor a neighbour of v.

> **Lemma.**  In a system a ray in at most two bases leaves at least **five** bases untouched.

This is rule 1' of [round 22](22-colouring-rules.md), already in Lean (`lean-rules/Bridge/`); we proved it again before we noticed.  A second, shorter proof is in Lean now too.

The new proof refines the frame lemma: colour by quarters round v, for an angle that no other ray of a base with v has, and count which bases can fail.  Conway-Kochen has a ray with 8, the least in Peres is 10.
So with 11 bases a ray in one base has at most five extra right angles, a ray in two bases at most four.

6. Ten bases that force a 0
---------------------------

If v lies in few bases, the others must force v to 0 ([round 32](32-forcing-a-zero.md)).  How many does that take?  At least seven (by hand and in Lean).  The least we know is ten:

| set | rays without v | |
|---|---|---|
| A | 28 | part of Peres |
| B | 28 | part of a family with two parameters |
| C | 30 | ten loose bases, symmetric under turns of 30 degrees round v |
| D | **25** | from B, by moving it until three pairs of rays coincide |

![The set D seen along v: six bases have a direction at a right angle to v, four do not](../writeup/img/ten-on-25.svg)

All four are checked exactly.  No set of nine was found; in 23 sets of up to 397 rays the search was complete.  Whether A to D are known in the literature we did not find in two short searches.

**What it gives for 12 bases.**  In all four sets v touches six bases and leaves four untouched.  By the lemma at least five are needed.  So none of them can be the ten bases that miss a ray of a system with 12 bases.

> If fewer than ten bases never force a 0, and ten bases with five untouched ones never do, then a system with 12 bases has 36 rays.  So 29 or 30 rays need at least 13 bases.

Both conditions are open.  The evidence for the second is four examples.

7. Smaller results
------------------

 * **Bases through one ray fail together.**  Let w be orthogonal to x, not in the bases.  Then one, two or three bases through x fail for at most 5.07%, 8.30% and 10.52% of all directions within 45 degrees of w.
   The value for two is reached in Conway-Kochen.  This excludes 41 of the 200 graphs that pass the cap rule.
 * **A ray with three right angles.**  With 11, 12, 13 bases at most 4, 6, 8 bases contain such a ray.  No use beyond the formula of round 37.
 * **Why some graphs are easy.**  Loose bases or many extra right angles do not cause it by themselves; few bases do.
 * **The cap rule in the search** saves nothing: the solver takes 7% longer with 12 and 13 bases.

8. Next
-------

 0. (Later the same day) A much simpler test excludes the same graphs: [round 39](39-rings-of-five.md).
 1. Graphs that pass the interval test: found, with 17 and 18 bases (section 1).  Open for 11 to 16 bases.
 2. A proof for 11 bases with three halves and four in a row.
 3. Why does one split suffice, and for which pair?  An adversary that obeys our older rules.  (The equation of section 1, the bounds 1/9 and 1/5 and the soundness of three halves are now in Lean, with certificates for 217 of the 232 graphs with 11 bases.)
 4. Ten bases with five untouched ones: find one, or prove there is none.

Programs: [`experiments/interval-test/`](../experiments/interval-test/README.md) (sections 1 to 4), Lean: `Interval/` in [`lean-structure/`](../lean-structure/README.md), [`experiments/forcing-a-zero/`](../experiments/forcing-a-zero/README.md) (`check-ten.py` for the set D).
