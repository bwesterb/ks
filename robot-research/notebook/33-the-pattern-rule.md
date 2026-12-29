Thirty-third round (29 December): one mistake, islands, and the pattern rule
============================================================================

[index](../IDEAS.md) | [previous](32-forcing-a-zero.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Every ray of a system is forced to 0 by the bases that miss it
([round 32](32-forcing-a-zero.md)).  Can that be used at all rays at once?  And a
smallest system has colourings with a single mistake: what do they give?  The bound
stays 29, but there is a new rule that excludes graphs with 11 bases which passed
all earlier ones.  Main claims were checked with separate code where stated.

![Values of the pattern rule: eight graphs with 11 bases lie below 1, two real systems at 1 or above](../writeup/img/pattern-values.svg)

| question | answer |
|----------|--------|
| is "every ray is forced to 0" the same as having no colouring? | yes; the three rays of one base are enough |
| does playing at all rays at once exclude 11 bases? | not by the graph alone |
| does a loose base help to keep its neighbours at 0? | yes, nearly always |
| can the single mistake be moved? | yes, to any base where it can be the only one |
| do the islands of one mistake exclude 11 bases? | no |
| does it help to look at *which* neighbours lie in the circle? | **yes**: eight graphs excluded with certificates; no theorem for all graphs yet |

1. Three sets that force a 0
----------------------------

> **Theorem.**  Let {a, b, c} be a base of a set of rays.  The set has no colouring exactly
> when a, b and c are each forced to 0 by the bases that do not contain them.

*Proof.*  Without a colouring this is the theorem of round 32.  Conversely a colouring
gives 1 to one of the three, and it is also a colouring of the bases that miss that ray.

![Three overlapping sets round a base, each forcing one of its rays to 0](../writeup/img/three-forced-zeros.svg)

A forced 0 takes at least 20 rays and seven bases.  How much three such sets for
perpendicular rays can share is open.

*All rays at once.*  If the bases that miss v outnumber the price of a forced 0 by d, at
most d of them can be dropped **together**.  That does not bound the number of bases
that can be dropped one at a time; 17 of 7,455 rays in known systems have more.
All 15 graphs with 11 bases on 29 rays that we had contain a ray forced by five or six
bases, so they are no systems.  But that is a property of those graphs.  For each of the 17
structures of 11 bases that are still open, a solver finds graphs without a colouring in
which every ray needs at least seven bases, for 15 of them eight and for seven of them
nine (83 graphs, all checked with a second program).  None is embeddable.  So the
table of round 32 is all that a price for a forced 0 gives: eight bases would exclude the two
structures with a ray in four bases, nine those with a ray in three, and seven structures
would be left.

2. What a loose base does for its neighbours
--------------------------------------------

Let v be a neighbour, outside the base, of the ray a of a loose base {a, b, c}.  If v is 1,
a is out, and b or c must be 1.

> **Lemma.**  If a loose base is needed, each of its rays has a neighbour outside the base that
> is not forced to 0 without that base.  If every right angle is needed, this holds
> for all neighbours outside the base.

*Proof.*  Leave out the base; there is a colouring.  If no neighbour of a were 1, a could get the 1
and the base would be repaired.  So some neighbour v of a is 1, and it is not forced to 0
by the rest.  If the right angle between a and v is needed, there is a colouring that
fails only there, with a = v = 1.  Set a to 0: only the loose base fails, and v is 1.

| base needed to keep v at 0 | v is a neighbour | v is another ray |
|---|---:|---:|
| known systems, 33 to 46 rays | 72% | 55% |
| candidates for order 28 | 96% | 60% |
| 15 graphs with 11 bases on 29 rays | 100% | 82% |

Known systems contain right angles that are not needed, hence the lower number.  The
candidates satisfy the lemma too: it is a building block, no exclusion.

3. One mistake
--------------

Take two choices of 1s that fail at one base each, I at A and J at B, A and B different.  Among the
rays where they differ, chains of right angles alternate between 1s of I and of J.

> **Lemma.**  A chain leads from A to B.  Swapping I along it repairs A and breaks only B.

*Proof.*  Swap all rays joined to the 1 of J in A.  Any base other than A and B has one 1 in I and one
in J, the same ray or two joined rays, so it stays good.  If the swap did not reach B,
nothing would fail and the set would have a colouring.

Tested on 48,000 random pairs in 16 graphs without a failure.  The chain itself is in
[round 29](29-chains-and-switches.md).  There are few such choices: 66 in
Conway-Kochen, 40 to 200 in systems of 33 rays, 478 to 1,274 in four graphs
with 11 bases.

*Islands.*  For a direction p give 1 to the rays within 45 degrees of p.  In a system at least one
base fails for every p.  An *island* is a region where exactly one does.

![The islands of Conway-Kochen on the sphere, convex and touching in points at most](../writeup/img/islands.svg)

> **Lemma.**  Just outside the circle of a ray v, at least one base more fails than there are bases
> through v.  So islands are convex, and two islands never share a stretch of coast.

*Proof.*  Crossing the circle changes only the bases through v: inside they are
good, outside they fail.  Inside at least one other base fails.  So an island can only be left
through circles of rays that are 1 on it: it is an intersection of caps.

An island is at most 2.2% of the sphere (computer-assisted), and with 11 bases islands fill at
least two thirds.  So 11 bases would need at least 31 islands; Conway-Kochen has 52 with 17.
That looks crowded and is not: 11 bases placed freely, without right angles
between them, have 66.6% island and leave 4% uncovered (numerical).  Without that
hole the claim is the covering question again.  Two bases with a common ray overlap in
at least 2.0% of the sphere; four bow-ties give 8% where 33.5% is needed.

4. The pattern rule
-------------------

The earlier rules ask *whether* a base fails.  This one also asks *which of its neighbours lie in
the circle*.

![Three cases of a base that goes wrong: all rays blocked, one free, none blocked](../writeup/img/pattern-rule.svg)

For a base t let N(t) be the rays outside t at a right angle to a ray of t.  Give t a weight
φ(t, Y) ≥ 0 for every subset Y of N(t), such that

> (∗) for every set D of rays without a right angle, the weights φ(t, D ∩ N(t)) of the bases
> that miss D add up to at least 1.

There is no average in (∗): it is a condition on the graph alone, for every D.

Now fix the rays in space and let p be a direction.  Write Y(t, p) for the rays of N(t) within 45
degrees of p, and let A(t) be the average of φ(t, Y(t, p)) over p, uniform on the whole
sphere, where a p at which t does not fail counts as 0.

> **Theorem.**  In a system, the sum of A(t) over all bases t is at least 1.

*Proof.*  Let D be the rays within 45 degrees of p.  It has no right angle, and the bases that miss it
are those that fail.  By (∗) the weights add up to at least 1 at every p.  Average.

The graph decides which weights are allowed; space decides how large A(t) can be.  For each base t
separately, take the largest value of A(t) over all positions of its neighbours relative to t.  If these
largest values add up to less than 1, the graph is no system.  The best weights are a linear programme.  The rule of
[round 29](29-chains-and-switches.md) is the special case of weights 0 and 1 from one
colouring with one mistake.

| graph with 11 bases | best earlier rule | pattern rule, certified |
|---|---:|---:|
| 26 rays, no. 1 | 1.046 | **0.732** |
| 27 rays, nos. 8 to 12 | 1.040 | **0.816** |
| 27 rays, no. 16 | 1.051 | **0.862** |
| 29 rays, three loose bases | | **0.690** |

With the true coordinates Conway-Kochen gives 1.002 and Peres 1.054, so neither is excluded,
and for Conway-Kochen the rule is almost exact.

*What was checked.*  The certificates use weights that look at pairs of neighbours, so every
average depends on two angles.  The checker shares no code with the generator; it tests (∗)
for every set exactly and the areas in floating point, rounded to the safe side.  It was read
and run again, and 1.7 million random positions stay below the bounds.  None of these graphs
was open: all were known not to be embeddable, by exact methods.  What is new to us is an argument that does
not solve for positions.

*What is missing.*  The weights belong to one graph.  To exclude 11 bases one needs weights, or a recipe for
them, for every graph.

5. For all graphs
-----------------

Extra right angles never undo an exclusion: they leave fewer sets D and fewer positions.  So
only graphs in which every right angle is needed matter.

One way to read (∗): φ is the chance that a base is still wrong after a local repair with coin
tosses.  If the chances add up to less than 1, some repair works.  A recipe that
does not depend on the graph would be a proof for all graphs.  With 11 bases the
chance has to stay below 1/11 = 9.09% on average.  For a base with two neighbours per ray, at the
worst position (numerical, by an agent):

| recipe | chance of failure |
|--------|---:|
| give a free ray the 1, toss a coin | 10.2% |
| in a fixed order, the greedy rule | 9.3%; best possible with one step |
| two swaps in a row, in a model without rings and bow-ties | 7.4%; 9.7% with three neighbours per ray |

The obstacle to single steps is one position: every neighbour halfway between two rays of the base, and
the bases of the neighbours placed as in Peres's system.  All three rays are then blocked for
8.2% of the directions (checked separately), and no neighbour can give up its 1.
Two swaps in a row resolve it in the model.

Another is to list graphs with a solver and exclude them one by one.  A first estimate by an agent says that
is hopeless as such: four bow-ties and three loose bases alone allow at least 180,000 graphs in
which every right angle is needed, and probably over a hundred million.

6. Next
-------

 1. A recipe of two swaps with a bound for a base together with the bases of its neighbours.
 2. The graph with 11 bases that comes closest to 1.
 3. How many rays three sets that force perpendicular 0s must have together.

Programs and certificates: [`experiments/pattern-rule/`](../experiments/pattern-rule/README.md).
One search found no earlier use of such weights.  Related bounds for the sphere, by harmonic
analysis instead of patterns: Bachoc, Nebe, de Oliveira Filho and Vallentin,
[arXiv:0801.1059](https://arxiv.org/abs/0801.1059).
