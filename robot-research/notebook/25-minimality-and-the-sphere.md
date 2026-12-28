Twenty-fifth round (28 December): minimality and embeddability together
========================================================================

[index](../IDEAS.md) | [previous](24-the-run-of-order-28.md) | [next](26-what-a-base-does.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

While order 28 was finishing: what follows if a system is smallest **and**
lies in space?  Seven agents worked on it.  One rule makes the slowest
structures about eight times faster, but it is not proved; a weaker one is,
and doubles the speed.  Both are for 11 bases only.  Nothing here changes a
bound, and nothing is used in the run of order 28.  Raw work:
`~/ks-results/agents/{three,moving,minrules,sections,altitude,delta10,pentrule}`;
systems, solver changes and a check in `experiments/few-bases/`.

| question | answer |
|----------|--------|
| must a small system have a ray in three bases? | open; without one, 66 rays are now enough (was 72; 55 since [round 26](26-what-a-base-does.md)) |
| a ray in one base: how many neighbours outside it? | with 11 bases two, if ten bases and half a gap cannot cover the sphere |
| can a system that moves be moved until two rays coincide? | no |
| must every system contain a theorem of geometry, such as the altitudes? | no; up to 38 rays every known one has the altitudes |
| do several divisions of the sphere say more than one? | not by themselves; they gave the pentagon colourings |

1. Two neighbours outside the base
----------------------------------

Colour 1 all rays within 45 degrees of a direction u.  No two of them are
orthogonal, so in a Kochen-Specker system some base has no ray there: u
lies in the *gap* of that base.

**Lemma H** (by hand).  If u lies in the gap of B only, every ray of B has
a neighbour within 45 degrees of u.  Otherwise that ray could get the 1 as
well, and the colouring would be good.

Let a, b, c be the rays of B, and w a neighbour of a outside B.  Then w lies
in the plane of b and c, and it can be within 45 degrees of u only if u is
on the same side: the sign of <u,b><u,c> is that of <w,b><w,c>.  So one
neighbour takes care of one half of the gap at most.

![The gap of a base in two halves: one neighbour of a leaves a half open](../writeup/img/leaf-rule.svg)

**Consequence** (by hand).  If all neighbours of a outside B are on one
side, the other bases together with one half of the gap of B cover the
sphere.

With 11 bases that would take ten bases and half a gap.  The best
arrangement found leaves **5.7%** of the sphere uncovered (numerical;
recomputed with separate code).  So presumably:

> With 11 bases, a ray in only one base has at least two neighbours outside
> it, one on each side.

This is **not proved**.  The first form of the argument needed that ten
bases leave more than 6.07%; the best arrangement leaves 8.0%, found again
three times from random starts.  What was tried for a proof: overlaps of
two bases (a linear program gives a bound that still depends on the threefold
overlaps), overlaps of three (would have to be within 4% of the truth),
and division into boxes (at least 10^55 of them).

It excludes 15 of the 20 known candidates with 11 bases.  It must fail for
many bases, and does: used for 17 bases it loses Conway-Kochen.

With 12 bases the same argument (11 bases and a quarter of a gap; 3.0%
left, one run) would allow at most one such ray per base.

2. The proved relative
----------------------

[Round 6](06-number-of-bases.md) has the greedy inequality: the sum over
the bases of G(d1, d2, d3) is at least 1, where d_i is the number of
neighbours of the i-th ray outside the base, with certified upper bounds for
G.  It was used only as a bound on the total number of pairs, and saved
nothing.

Base by base it says more, because G is halved when some d_i is 1.  On 28
rays with 11 bases, a base with such a ray costs seven to eight further
pairs.  In a half-finished graph one takes for d_i the largest number still
possible.  It excludes 13 of the 20 candidates.  The certification is by
hand and in padded floating point; [round 26](26-what-a-base-does.md) has a
second check.

3. What they gain
-----------------

![Gain on slow structures: 7.9 times and 2.2 times at 11 bases, none at 12](../writeup/img/few-bases-rules.svg)

Cases that the run had solved, drawn in proportion to their time.

| rule | bases | cases | time |
|------|-------|-------|------|
| two neighbours outside the base | 11 | 40, up to half an hour each | 13% of what it was; worst case 57% |
| greedy table, base by base | 11 | 16 short ones | 45%; dead ends 48% |
| both | 11 | 24, cut off at 60 s | as the first alone |
| one such ray per base at most | 12 | 16 short ones | no gain |
| greedy table, base by base | 12 | 20, of which 17 cut off | no gain |

Conway-Kochen is still found with either rule.  Structures with 11 bases
take about a third of the time of order 28, so the first rule would save
a bit under 30%.  From 12 bases on, two thirds of the time, nothing was
found.

4. What minimality gives by itself
----------------------------------

Suppose no ray and no orthogonal pair can be left out.  By hand, and checked
by program on the known candidates and two real systems where possible:

 * for each pair u, v outside the bases there is an assignment whose only
   fault is u = v = 1; for each base with a ray in no other base, one whose
   only fault is that this base has no 1;
 * the number of conditions exceeds the number of rays (Tarsi's lemma), which
   bounds the number of pairs from below, but far too weakly;
 * for every independent set S some base meets the neighbours of S, but not S.

The triangle rules already use what follows from "v = 1 does not work", so
they do not get stronger.

**Moving.**  If a movable system could always be moved until two rays
coincide, a smallest one would be rigid.  It cannot: `moving36` of
[round 17](17-motions-and-left-field.md) needs all its 36 rays and 79 pairs,
moves in one small loop, and no two rays come closer than about 9 degrees
(numerical).

5. Every ray in at most two bases
---------------------------------

[Round 15](15-flat-systems.md) had 72 rays as the smallest such system.
Now there are two smaller ones: **66 rays, 27 bases, 171 pairs** and 67 rays,
26 bases, 166 pairs.  Neither can be coloured, and leaving out any ray makes
it colourable; the coordinates are numerical.  That is still far from 30.
[Round 26](26-what-a-base-does.md) has one with 55 rays, and exact
coordinates.

6. Turning the frame
--------------------

Three planes at right angles divide the rays into four classes without an
orthogonal pair (Simmons 1976, who credits J. Davis; Godsil and Zaks).  So
every embeddable graph has a colouring with four colours for every position
of the frame.  How do these colourings change when the frame moves?

![Conway-Kochen from above, with the four colours, and the 17 bases in four boxes](../writeup/img/turning.svg)

 * One ray changes colour at a time, always to a colour that no neighbour
   has.
 * In a quarter turn about an axis every ray changes exactly once, to the
   next colour in a cycle, and every base misses each colour for exactly a
   quarter of the turn.
 * The 24 rotations of a cube permute the four colours in all 24 ways.  So
   **an embeddable graph has a four-colouring that can be changed into all
   its 24 renamed versions, one ray at a time**.  This is a condition on the
   graph alone.
 * Every base misses one colour; put it in the box of that colour.  In a
   system no box is ever empty.

As a test this is weak: none of the 39 candidates with at most 15 bases fails
the condition for a quarter turn, and the boxes cannot exclude what is known
to be uncolourable.  Open: with few bases, can one always move the frame so
that a box becomes empty?

7. Pentagons
------------

Take five rays in a ring, each orthogonal to the next and no other pair
orthogonal.  With suitable signs they span a five-sided cone that is its own
dual, so apart from the corners it holds **no orthogonal pair** (by
hand).  The rays in it can get colour 1; with the choices at the corners that
makes 11 colourings per ring.  In a system each must miss a base.

![The section spanned by a ring of five rays](../writeup/img/pentagon-cone.svg)

Checked on all 352 rings of the two systems of section 5.  On systems with
one ray left out these colourings see far more than the octants of the
bases: 28 of 67 cases against 3 for the 67 rays.

In the search it gives nothing.  Of 7,844 half-finished graphs that the
ring test lets through, one ring at a time refutes none.  All rings at once,
with the signs of all rays, see more (6 to 18% of a sample of 496), but take
about a second per graph, some 10,000 times too long.

8. The altitudes
----------------

The altitudes of a spherical triangle meet: ten rays and 15 pairs, of
which one follows from the other 14 (the Petersen graph).  None of the
candidates of orders 25 to 27 contains it, nor any of the 153,977 of order 28
so far, while all 1,239 known real systems up to 38 rays do.  If every system
had to, all candidates would fall at once.

It is **not required**: a system on 39 rays with whole coordinates of at
most 4 (95 pairs, 21 bases, checked exactly) has no altitudes.  And a chain of
the gadgets of Kochen and Specker, merged down to 104 rays and 200 pairs,
has no pair that follows from the others (numerical).  Up to 38 rays the
known systems are closely related: 1,221 of the 1,239 contain the 13 rays of
Yu and Oh.

9. What to follow up
--------------------

 1. Prove that ten bases and half a gap do not cover the sphere.
 2. A second check of the certified table of section 2; then it can be
    used at order 29.  (Done in [round 26](26-what-a-base-does.md).)
 3. An idea for 12 to 14 bases.  That is where most of the time goes.
