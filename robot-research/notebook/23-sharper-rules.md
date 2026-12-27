Twenty-third round (26 December, evening): sharper rules, a faster solver
=========================================================================

[index](../IDEAS.md) | [previous](22-colouring-rules.md) | [next](24-the-run-of-order-28.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

The aim was order 28: find what makes the solver slow, and prove every
rule it uses.  The rules are now proved in Lean, and on slow structures
the solver is several times faster than that of round 22.  Order 28
itself has **not** been run; the bound stays 28, provisionally.  Raw work
in `~/ks-results/agents`: `theory`, `speed`, `five`, `wave`, `wave2`.
Times are CPU times on one busy machine, mostly single runs.

1. The frame lemma
------------------

A *frame* is three orthogonal planes through the origin.  The three axes
need not be rays of the system.

> **Frame lemma.**  In a Kochen-Specker system, if the axes of a frame
> are not a base, at least four bases have no ray in any of the three
> planes.

![Three orthogonal planes, four pairs of opposite octants, and for each pair the base that misses it](../writeup/img/frame-lemma.svg)

The proof is that of the triangle rules in
[round 22](22-colouring-rules.md): colour one pair of opposite octants; a
base off the planes misses exactly one of the four pairs, and every pair
must be missed by some base.  What is new to us is the freedom to choose
the frame.

**Rule V** takes the frame of two rays v and w that are not orthogonal:
v, the normal of v and w, and the third axis.  All neighbours of v lie in
one plane and w in another.

> **Rule V.**  Let v and w be two vertices that are not joined.  Remove
> v, w and all neighbours *of v*.  At least four triangles are left, or w
> is joined to a vertex that is in a triangle with v.

The exception is the case where the frame is a base.  The neighbours of w
stay; removing them too would exclude Conway-Kochen.

![Rule V on a real system: exactly four bases are left](../writeup/img/rule-v.svg)

**Rule B** takes a base p, q, r as the frame.  Then the axes themselves
need a colour, which gives twelve colourings (an octant and an axis)
instead of four.  Call a triangle *untouched* if it contains none of p,
q, r and none of their neighbours.  A *side ray* at p is a neighbour of p
in a triangle that avoids p, q, r and the neighbours of q and r.

> **Rule B.**  If p has no side ray, at least four triangles are
> untouched.  If p has at most one, at least two; if p and q have at most
> one each, at least three.

![Rule B in Peres's system: no side rays at p and q, four untouched bases](../writeup/img/rule-b.svg)

Rules V and B hold for the graph with *all* orthogonal pairs.  Rule W is
the form of V that also holds when pairs are missing.  A search may use
the stronger form: from a smallest system one may assume that all its
orthogonal pairs are present.

We did not find the frame lemma or the rules in the literature.  The
colouring behind rule B is a class of Holmsen and Lee.

2. What is proved in Lean
-------------------------

Read and rebuilt from clean copies; only the three standard axioms.

| statement | |
|-----------|---|
| frame lemma, rules 1, 1', 2, V, W, B | proved |
| ring test, at a ray and at two linked rays | proved |
| ring test with requirements (section 4) | proved |
| a smallest system: all pairs present, every ray needed, in a base, of degree at least 3, no square | proved |
| Theorem M: a ray in several bases, with at most one base partner that is in several bases as well, has a neighbour outside its bases | proved, also for sets of rays |
| the sign test, with a checker | proved |

Not in Lean: that the program does what these statements say.
The Lean files are in [`../lean-rules/`](../lean-rules/README.md) and the
new solver in [`../experiments/order28-run/`](../experiments/order28-run/README.md);
the sign test in Lean follows when its certificates are complete.

**The old last step said less than it seemed.**  `SearchComplete` in
`lean-unembeddable/` ("every system on at most 27 rays contains a
candidate") is equivalent to the bound 28 itself, so
`bound_of_searchComplete` hides what is assumed.  The assumptions, one by
one: at least 25 rays (Li and Ganesh); for 25, 26 and 27 rays, every
smallest system contains a candidate or a forbidden graph; no forbidden
graph is embeddable.

![What the bound 28 rests on: Lean, other programs, arguments by hand, and trust](../writeup/img/bound-28-rests-on.svg)

The list of forbidden graphs has 7257 lines, 7178 of them different.  For
1812 the sign test was the only check besides the program that found
them; 1280 of those now have a proof in Lean by a certificate for the
sign test.  With the 845 by products of sines that makes 2125.

3. Rules that turned out false or stuck
---------------------------------------

| conjecture | outcome |
|------------|---------|
| Rule of five: at an added pair, if one ray has degree 3 and the other is in at most three bases, at least five triangles are left | **false**: systems on 34, 39 and 44 rays with exactly four (checked exactly) |
| the same, with at most two bases, or with all pairs present | not broken, not proved in eight attempts |
| a ray in one base leaves at least eight triangles, in two bases six | false on 50 rays if pairs may be missing, open otherwise.  Arguments with frames seem to end at five |
| two disjoint added pairs leave at least seven triangles | false on 41 rays if pairs may be missing, open otherwise |
| every set on at most 30 rays has a clump | not broken there, but false on 32 rays |

The first would have saved much time at 11 and 12 bases.  All checks on
known systems had passed; it fell when orthogonal pairs were left out,
which is what the solver sees.  So rules for the solver are now tested on
systems *with pairs removed*.

**Four dimensions.**  There the minimum is known, 18 rays.  The balance
conjecture was not contradicted below 18, but the searches were small.

**Turning pieces.**  4500 walks from known systems on 33 to 60 rays, each
step turning a small part until rays coincide, reached Conway-Kochen 86
times and nothing below 31.  All starts come from the same regular
collections.

4. The solver
-------------

| change | effect |
|--------|--------|
| faster code, same search path | about 2x |
| decide first the clauses with at most three pairs open | 1.7x on slow structures, 1.3x on the rest |
| rules V and B | 3x on six structures with 12 or 13 bases, none at 14 |
| 60 more library graphs, tuned | 15 to 20% on slow structures |
| **ring test with requirements** | a third less time at 14 bases, half the conflicts |

The *requirements*: when the rays are placed round one ray, each quarter
of the circle must be missed by a base, since otherwise that quarter
gives a colouring.  So the ring test now sees the colouring as well.

The gains overlap.  Together, against the solver with faster code and
the new choice of pairs:

| structures | before | now |
|------------|--------|-----|
| ten slow ones | 11.7 s | 6.3 s |
| 40 with 14 bases | 21.7 s | 14.2 s (without V and B) |

One structure with 13 bases went from 10.3 s with the solver of round 22
to 1.7 s.

**Where it is stuck** (15 structures with 14 bases): in 80% of the
conflicts the graph is already refuted by a ring test.  The dead ends
come from embeddability, not from colouring; rules V and B cause about
1%.  Still, a ring test that costs nothing and is asked everywhere would
give at most a factor two.  A GPU or more memory does not help: on slow
structures none of the learnt clauses can be used for another structure.

5. Trust in the program
-----------------------

 * **Review.**  Six readers of the code found no false exclusion.  They
   did find silent failures: a full disk, a damaged input file or an
   empty library ended with success.  These now stop the program.  A gate
   of 150 checks (70 s) catches all 30 planted errors that change what
   the program does.
 * **Reruns.**  Orders 25 and 26 were run in full with the solver of
   round 22, without errors: 0.5 and 5.1 CPU-hours.  At order 27 only the
   216 structures of the known candidates were run; every candidate that
   no longer appears there was traced to a rule or to the ring test.
   Three structures with 11 bases hit the limit of 30 minutes.
 * **Duplicates.**  The lists of candidates contain some graphs twice:
   1067 at order 26 are 1039 different graphs, 524 at order 27 are 514.
 * **Certificates.**  The solver can write a proof that a separate
   program checks.  The second reader broke that checker: it accepted an
   empty proof.  Repaired, but certificates are worth little until the
   whole chain is certified, so order 28 is to be run without them.
 * **Ten bases.**  The plan for order 28 had left out the three
   structures with ten bases.  Two are done, without candidates.

6. Cost of order 28
-------------------

Measured with the final solver on 240 random parts out of 125,616, all
finished, no candidate (`../experiments/order28-run/sample.txt`):

| | CPU-hours |
|---|---|
| estimate from the sample | 390 |
| what we count on | 350 to 600 |

The spread comes from a few slow parts: 27 of the 240 took three quarters
of the time.  Structures with few bases are slow and rare, so a sample
like this easily misses them; hence the higher upper end.  Before this
round the estimate was 2400 hours.  On this machine (12 cores, 24
threads) it comes to one to one and a half days.

The full run was started on 26 December 2026, without certificates.  Its
result will be as provisional as the bound of 28.  The first trial parts
gave 16 candidates, all with 18 bases; the sign test refutes all of them.

Three more attempts to speed up the ring test failed: asking it at other
moments, reusing the previous answer (at best 2%, within the noise), and
letting it look one right angle ahead (27% fewer conflicts, 70% more
time).

7. What next
------------

1. Order 28 with the reviewed final program.
2. The list of forbidden graphs in Lean, the largest gap in what the
   bound 28 rests on.
3. Order 29, if the cost of 28 confirms the estimate.

Dropped: the rule of five, counting rules beyond five, certificates.
