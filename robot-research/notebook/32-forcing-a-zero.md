Thirty-second round (29 December): cutting at a ray, and ideas from other fields
================================================================================

[index](../IDEAS.md) | [previous](31-hand-proofs-in-lean.md) | [next](33-the-pattern-rule.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Can a smallest system be cut into two parts, each with a property of its own?
And do critical graphs, local averages, discharging or the theory of stresses
help?  About ten agents; main claims were checked with separate code where
stated.  The bound stays 29.

![A system with three bases through v; without those bases v is always 0](../writeup/img/cut-at-a-ray.svg)

| question | answer |
|----------|--------|
| can a system be cut into two parts with a property each? | better: one part is enough, and in it a ray is always 0 |
| how many rays does it take to force a 0? | **20**, exactly (computer, with certificates for most graphs) |
| how many bases? | at least 7, at least 9 if eight bases cannot cover a cap; 10 is the least found |
| can 11 bases with three loose ones be excluded? | not yet; between 27 and 43 extra right angles are left |
| do tables of larger neighbourhoods help? | no, proved |

1. Cutting at a ray
-------------------

> **Theorem.**  Let v be a ray of a system.  In the set of v and all bases that do
> not contain v, the ray v is always 0.

*Proof.*  Suppose that set has a colouring with v = 1.  Keep it, and give 0 to every
other ray.  A base through v has exactly one 1, namely v.  A right angle with two 1s
would lie inside the set, or contain a ray that got 0.  So the whole system would
have a colouring.

So if a forced 0 takes k bases that miss v, every ray of a system with T bases lies
in at most T - k of them.

| k | 11 bases | 12 bases |
|---:|---|---|
| 7 | no ray in five | no ray in six |
| 8 | none in four | none in five |
| 9 | none in three | none in four |
| 10 | no system below 33 rays | none in three |

In the last row every ray would lie in one base only, and 11 bases then have 33
rays.  Among the 21,153 known systems no ray was found with fewer than 10 bases;
ten occur, in Peres's system for one.  The search removes bases at random, so
these are upper bounds.  Candidates of orders 27 and 28, which are not embeddable, go down to
5 or 6.  "Always at least 10" is a guess, and the known systems are related.

2. A forced 0 is a covering
---------------------------

Say a base *takes care* of a direction u if none of its rays is within 45 degrees of
u (this is the gap of [round 25](25-minimality-and-the-sphere.md)).

> **Theorem.**  If v is always 0, the bases that do not contain v take care of every
> direction within 45 degrees of v.

*Proof.*  Give 1 to the rays within 45 degrees of u.  If u is less than 45 degrees from
v, then v is 1, and no two of these rays are at a right angle.  If every base
without v had a 1, this would be a colouring with v = 1: a base through v has its 1
in v.  The edge of the cap follows by taking limits.

![Left: the cap round v and the part that one base takes care of.  Right: the part of the cap left open by 7, 8, 9 and 10 bases](../writeup/img/cap-cover.svg)

By hand this gives at least four bases.  Section 3 gives seven: six bases and v have
at most 19 rays.  Numerically seven leave at least 7.1% of the
cap open and eight at least 2.1%.  An agent has a certificate, in padded floating point,
that six cannot do it, which gives k = 7 again without any search.

**Nine bases cover the cap** (certificate of the agent; 10 million random points
checked separately, none open).  They force nothing: v can still be 1.  So a
covering proves k = 9 at best, and only if eight bases cannot do it.  The
row k = 10 needs the colourings themselves.  A loose base makes three such demands, one per ray;
together its three caps are all that the base does not take care of itself.

3. The price of a forced 0 is 20 rays
-------------------------------------

[Round 21](21-the-covering-conjecture.md) has 20 rays that force a 0, and a search below
that was partly numerical.  Now:

 * *Every graph up to 19 rays* was listed again by an agent, with three-squares
   certificates for 3,436 of them (all checked) and exact tests for the rest.
   The list itself was not repeated by a second program.
 * *Four graphs* resisted, on 16 to 18 rays.  Random starts nearly always ended in an exact
   solution in which rays coincide.  That is the reason they were hard: only
   "all rays are different" excludes them.  Put one ray at the pole and
   write the others as formulas; the last right angle is then a polynomial in three or
   four parameters that is never 0.  The proof is by hand up to the
   formulas and exact after that.  The formulas were read again, and in 1.4 million
   random positions, computed separately, the last angle never closed.  The proof is now in
   Lean ([round 34](34-more-proofs-in-lean.md)).

So the case "one block and 12 to 15 further rays" of
[round 30](30-rigidity-and-loose-bases.md) has lost its condition.  A ray that is
always 1 needs at least 20 rays by the same argument; the 23 of the search does not follow.

4. Four bow-ties and three loose bases
--------------------------------------

This is the only structure of 11 bases on 29 rays with exactly three loose ones.
Its *extra* right angles are those in no base.

![A line from 0 to 45 extra right angles: too few below 27, impossible above 43](../writeup/img/extra-pairs.svg)

| step | at least | from |
|------|---:|------|
| rays with three right angles never close a ring, except inside a base | 14 | critical graphs without a ring of four, by hand |
| the greedy inequality of [round 6](06-number-of-bases.md) for this structure | 25 | its table, computer-assisted |
| the shared ray of a bow-tie has a neighbour outside the bow-tie | 27 | minimality, by hand |

At most 43 fit in space (by hand).  A real set with this many bases and rays and 31
extra right angles exists, but it has a colouring.  A graph with 26 and without a
colouring exists too, so 27 is a statement about space.

*From three loose bases to one.*  In every loose base take a ray g without a right
angle to another loose base.

![The score of a loose base: 0 if g can be 1, a quarter if only g is blocked, a half if one more ray is, 1 if all are](../writeup/img/score-of-a-loose-base.svg)

> **Lemma.**  If three loose bases block a colouring of the rest, their scores add up to
> at least 1.

So in a system, for any way of averaging over colourings, one loose base scores at least a
third.  In 104 tries on cores with whole coordinates the best base scores 0.25 to 0.29.
For the 33 rays that three loose bases do block it scores 0.35, as it must.  By
hand, bases with at most three right angles to the core are done if the
core has a balanced colouring; bases with more are open.

5. What does not work
---------------------

 * **Larger neighbourhoods.**  The greedy table looks at a base and its neighbours.  Looking
   further changes nothing as long as no ring closes: if both neighbours of every ray lie halfway
   between the two other rays of its base, the largest failure is the same at every
   depth (by hand; 9.23% at depths 1, 2 and 3 in a simulation).  Rings of five would have to be used.
 * **Local averages** as in the theory of local statistics: across one right angle
   space puts no condition on what the two sides look like (by hand).
 * **Stresses.**  Conway-Kochen has exactly one position (exact certificate), and each of its 71
   right angles follows from the other 70 (numerical).  No bound follows.  A loose base with one neighbour
   per ray fits in two ways, so "rigid" and "one position" differ.

 * **The part that only a loose base takes care of** ([round 25](25-minimality-and-the-sphere.md)).
   With one neighbour outside the base per ray it is at most 2.05% of the sphere, with two 8.2%, with three
   9.2% (numerical, two programs).  Ten other bases leave at least 8.0% open in all
   tries, so with 11 bases a loose base would need two neighbours for every ray and
   more.  But the 8.0% is not proved, and a proof of such numbers would probably
   exclude 11 bases at once.  So this is no way round the covering question.

6. Next
-------

 1. Prove that seven, then eight bases do not cover a cap.  A division into cells is
    out of reach for eight.
 2. Loose bases with four or more right angles to the core.
 3. Try to break the guess of ten bases with sets unlike the known ones.

Programs: [`experiments/forcing-a-zero/`](../experiments/forcing-a-zero/README.md).
Literature: critical graphs and DP-colouring, Bernshteyn, Kostochka and Pron,
[arXiv:1609.00763](https://arxiv.org/abs/1609.00763); squares of two-term expressions, Dressler, Iliman
and de Wolff, [arXiv:1607.06010](https://arxiv.org/abs/1607.06010).
