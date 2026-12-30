Thirty-ninth round (30 December): rings of five
===============================================

[index](../IDEAS.md) | [previous](38-all-angles-at-once.md) | [next](40-one-group.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Round 38 ended with a test that excludes every graph we tried, but needs angle bounds from colourings, products and floating point.  Here is one that needs none of these: linear equations and whole numbers.
It is not a proof for all graphs, and the bound stays 29.  Raw work: `~/ks-results/agents/{interval/FIELDS,ring5}`.

| question | answer |
|----------|--------|
| is there a simpler test than the intervals? | **yes**: base sums, right angles, and one linear rule for every ring of five |
| what does it exclude? | all 494 graphs of round 38, 49 more that pass the interval test, and all 155,613 candidates on 25 to 28 rays, each with a certificate in whole numbers; none of 50 real systems |
| is it proved? | the rule and the checker in Lean, with all 494 graphs of round 38 |
| what does it see? | not colourings with 0 and 1, but colourings with **three colours** |
| does it exclude every graph with few bases? | **no**: a graph with 11 bases on 29 rays passes ([section 4](#4-a-graph-that-passes-and-the-repair)); two small additions exclude it |

1. One rule for a ring of five
------------------------------

Write c(v,w) for the squared cosine of the angle between two rays.  Two linear rules are old: with a base the three values of a ray add up to 1, with a right angle the two values add up to at most 1.
The third is about five rays, each at a right angle to the next, the last to the first.

![A ring of five right angles; the five other pairs have squared cosines that add up to at most 2](../writeup/img/ring-sum.svg)

> **Rings of five.**  In a ring of five right angles the squared cosines of the five other pairs add up to at most 2.

*Proof.*  Number the ring 0 to 4 and write c02 for the value of rays 0 and 2, and so on.  Use the equation for four in a row ([round 38](38-all-angles-at-once.md), section 1) twice:

 * rays 2, 3, 4, 0 give c02 = (1 − c24)(1 − c30);
 * rays 3, 4, 0, 1 give c13 = (1 − c30)(1 − c41).

So c02 + c13 = (1 − c30)(2 − c24 − c41), and the sum of all five is 2 − c30 (1 − c24 − c41).  Rays 1 and 2 are at a right angle, so c24 + c41 ≤ 1.  ∎

It is also at least (15 − 5√5)/2 = 1.9098, with equality for the regular ring.  We first wrote that this adds nothing to the test; that was wrong, see section 4.
The idea came from Gauss's star with five right angles, the *pentagramma mirificum*.  We did not find this sum in the literature we opened.

2. The test
-----------

A graph is excluded if no numbers c between 0 and 1 satisfy the three rules.  Then some whole-number multiples of the rules add up to a contradiction: that is the certificate.

![Bars: how many graphs the two older rules exclude, and that all are excluded with rings of five](../writeup/img/five-ring-test.svg)

| candidates on | graphs | excluded | certificate without a ring |
|---|---|---|---|
| 25 rays | 31 | **31** | 12 |
| 26 rays | 1067 | **1067** | 351 |
| 27 rays | 524 | **524** | 111 |
| 28 rays | 153,991 | **153,991** | 66,939 |

The ring does only the last part of the work.  The two older rules alone exclude about 99 of every 100 candidates (3796 of 3850 tried on 28 rays).  Several older additions to them also excluded everything tried on 25 to 28 rays: the bound 1/9, or
[three squares round a base](28-three-forced-ones.md).  What is new is that all graphs of round 38 fall as well, without any bound from colourings.

All 155,613 certificates were checked with a second program.  For 25 to 27 rays they are in `experiments/ring-of-five/`; those for 28 take 71 MB and can be made again.
So the candidates of order 28 are now excluded in two ways: by signs and sines, and by adding squared cosines.

**In Lean** (`Linear/` in `lean-structure/`): the rule, the checker, and a theorem for each of the 494 graphs, and that no certificate at all excludes Conway-Kochen.

3. It sees three colours
------------------------

Give every ray one of three colours, different at right angles, and let c = 1 for equal colours and 0 for others.

 * A base has all three colours, so one of its rays has the colour of v: the sum is 1.
 * Two rays at a right angle do not both have the colour of v: at most 1.
 * A ring of five uses its colours two, two and one times: exactly two equal pairs.

In fact such a colouring is a placement in space where rays of one colour coincide ([round 40](40-one-group.md)).

> **A graph with a colouring in three colours satisfies all three rules**, and also every other rule of round 38.  So none of these tests can exclude it.

Each colour alone is then a colouring with one 1 per base, so uncolourable graphs have no three-colouring.  But the converse fails, and there the test still works.

![A graph with 12 rays and 6 bases](../writeup/img/twelve-rays.svg)

This is the smallest graph the test excludes, among graphs without a ring of four; it is the only one with 12 rays (by an agent, exhaustive search).  It has a colouring with 0 and 1 but none with three colours.

Measured by an agent:

 * In 735 graphs made from an uncolourable one with 11 bases by taking away one right angle, all have a colouring with 0 and 1, and all are still excluded.
 * Taking away right angles one by one, the test first passes exactly when a three-colouring appears in 13 of 16 runs.
 * "Real implies three colours" is false: there are real sets with 11 bases on 23 rays that have no three-colouring.  All 20 known real sets with 11 bases on 29 rays have one.

So we first asked for a proof: why does a graph with 11 bases and no *three-colouring* break one of the three linear rules?

**That is not true, also not on 29 rays.**  A solver found a graph with 29 rays, three loose bases and four bow-ties, no ring of four and no three-colouring, that satisfies the three rules
(`experiments/ring-of-five/no-three-colours.g6`; checked with a second program, the rules in floating point).  It does have a colouring with 0 and 1.  So a proof must use that there is no colouring with **0 and 1**.

It also explains why the test is weak on small pieces.  Most graphs in our library of small unembeddable graphs have a three-colouring: of 7177 only 81 are excluded, and of the 933 minimal ones none.

4. A graph that passes, and the repair
--------------------------------------

An agent looked for a graph that breaks the test.  Random search found none and suggested that there is none.  Then it asked a solver directly for a graph *with a solution* in the values 0, ½ and 1, and had one after 86 seconds:

 * 29 rays, three loose bases and four bow-ties, 30 extra right angles, no ring of four, no colouring, and by the agent's check all older rules obeyed;
 * the three rules hold exactly.

It is `counterexample.g6` in [`experiments/ring-of-five/`](../experiments/ring-of-five/README.md), with the solution; graph and solution were checked with a second program.  It is not a Kochen-Specker system, because either of these additions excludes it:

| addition | why it holds in space |
|---|---|
| a ring of five adds up to at least 1.9098 | above; in the counterexample some ring has only 1 |
| four in a row p, a, b, q: c(p,q) + c(p,b) + c(a,q) ≥ 1 | c(p,q) = (1 − c(p,b))(1 − c(a,q)) is at least 1 − c(p,b) − c(a,q) |

The solution folds the graph: many different rays get c = 1, as if they were the same.  The folded picture has rings of four, which the three rules do not see; the second addition does.

What was excluded stays excluded: the certificates and the Lean proofs above are not touched.  But "no graph we know passes" was weak evidence, until somebody searched for a solution instead of for a graph.
The repaired test has not been broken, after a short attack only.

5. Next
-------

 1. A graph that passes the repaired test, or a proof for 11 bases.  If all c(v,·) for one ray v are 0 or 1, they are a colouring.  When can a solution be rounded to that?
 2. Three loose bases and four bow-ties: one question for a solver.  *Tried by an agent, not decided.*  In three runs of about 20 minutes every graph the solver proposed was excluded, but the end did not come nearer; its guess is one to hundreds of CPU days.
    For two loose bases and four bow-ties (10 bases, 26 rays) it did end: every graph without a colouring and without a ring of four is excluded by the three rules alone.  That raises no bound, as at least 11 bases are needed anyway.  Its proof files were not checked by us.
 3. In the search?  Round 2 tried the two older rules there and found no early gain.  *Tried by an agent: no gain* ([cost.md](../writeup/cost.md)).

Programs: [`experiments/ring-of-five/`](../experiments/ring-of-five/README.md); Lean: `Linear/` in [`lean-structure/`](../lean-structure/README.md).
