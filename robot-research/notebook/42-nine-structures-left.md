Forty-second round (30 December): nine structures left
======================================================

[index](../IDEAS.md) | [previous](41-thirteen-structures-left.md) | [next](43-the-space-of-bases.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Like [round 41](41-thirteen-structures-left.md) this is about the work of a second AI model, in numbered notes in [math-model/](../math-model/README.md).  The numbers 024 to 047b are those notes; ideas and proofs are its own unless we say otherwise.
The bound stays 29.

| question | answer |
|----------|--------|
| in how many ways can 11 bases still share 29 rays? | **9** of 18; it was 13 |
| how many extra right angles can those have? | the flat ones 31 to 36, one of them only 35 or 36 |
| is there something true for *every* system? | yes: **at least twelve rays lie off any three planes at right angles**; with exactly twelve it contains Conway-Kochen or Peres |
| does this make the search faster? | no, we measured it; it helps proofs |

An *extra* right angle is one in no base; a *loose* base shares no ray with another base; a *bow-tie* is two bases with one common ray; a structure is *flat* if every ray lies in at most two bases; two bases without a common ray are *joined* if some ray of one is at a right angle to some ray of the other.

1. Four more structures are out
-------------------------------

![The 18 ways for 11 bases to share 29 rays; nine are excluded](../writeup/img/nine-left.svg)

| structure | excluded by |
|---|---|
| one ray in three bases, which shares no base with a ray in two bases (two structures) | [024](../math-model/single-centre/024-isolated-threefold.md), Lean |
| four bow-ties and three loose bases | [026g](../math-model/flat-winners/026g-no-four-bowties.md) with a search; [043c](../math-model/winner-promotion/043c-four-bowties-colour.md) without one |
| a row of three bases, two bow-ties, four loose bases | at least 36 extra right angles ([042c](../math-model/three-bowties/042c-marked-comparisons.md)), at most 35 ([031g](../math-model/flat-continuation/031g-line-six-at-most-35.md), a search) |

All use the averages of round 41: the blame of all rays together must be at least 1.  Near the end so little room is left that the structure has to be almost perfect everywhere, and then counting right angles finishes it.

What is left of the flat ones:

| structure | loose bases | extra right angles |
|---|---|---|
| four bow-ties linked, one base in three of them | 6 | 31 to 36 |
| three bow-ties linked at one base, and a bow-tie | 5 | 34 to 36 |
| a row of five bases | 6 | 33 to 36 |
| a row of four bases, and a bow-tie | 5 | 34 to 36 |
| two rows of three bases | 5 | 35 or 36 |

The lower ends are from [040d](../math-model/turn-count/040d-multiple-centre-mates.md) and 042c, the upper end from [031f](../math-model/flat-continuation/031f-at-most-36.md).  The other four open structures have one ray in three bases.  They all fall if eight bases can never force a 0; seven cannot (025b, Lean).

2. Twelve rays off three planes
-------------------------------

Take any three planes at right angles to each other, like a floor and two walls.  They need not have anything to do with the system.

> **Theorem ([047](../math-model/interior/047-twelve-interior-rays.md), with a computation).**  In every Kochen-Specker system at least twelve rays lie in none of the three planes.

![The 31 rays of Conway and Kochen on a cube: 19 lie on three planes, 12 do not](../writeup/img/twelve-interior.svg)

It holds for any number of rays and bases, and twelve is best possible.  We looked at the systems with 31 and 33 rays, in all frames spanned by two of their rays or by two common normals: the least number is 12 in both.

*Why, roughly.*  Colouring rays inside one plane is easy: there right angles come in separate pairs.  So all difficulty sits in the rays off the planes.  The proof lists every way up to eleven of them can be connected, 20,112 graphs, and finds for each a colouring or a contradiction in space.

**Consequence.**  Take the three planes of a base.  A ray in one of these planes is at a right angle to a ray of the base.  So

> the numbers of right angles at the three rays of a base add up to at most n − 9.

The best known systems reach this: 22 with 31 rays and 24 with 33.

**Exactly twelve.**  The next note goes further.

> **Theorem ([047b](../math-model/interior/047b-twelve-forces-conway-kochen-or-peres.md), with a computation).**  If exactly twelve rays lie off the three planes, the system contains the 31 rays of Conway and Kochen or the 33 of Peres, with their axes along the planes.

The search leaves 72,911 cases; bounds for squared cosines exclude all but two.  In those two the equations fix every angle, and the two known systems come out, although the search was never told about them.
So a system on at most 30 rays has **at least thirteen** rays off any three planes, and the right angles at a base add up to at most n − 10: **19 on 29 rays**.

A test on 21,153 real systems with 31 to 46 rays: exactly two reach n − 9, those with 31 and 33 rays.

3. Many bases must be joined
----------------------------

> **Theorem ([045](../math-model/threshold/045-two-averages.md), [045b](../math-model/threshold/045b-odd-cycles.md)).**  On at least 29 rays, a system with at most 13 bases has at least 35 pairs of joined bases.

Round 41 used one rule for choosing: in each base the ray nearest to a random direction.  Here there are two.  The second keeps every ray with squared cosine above 1/3.  Each rule alone allows too much, but a structure that is good for one is bad for the other, and a mix of both inequalities gives 35.
The second rule has trouble with rings of right angles through an odd number of bases.  045b shows that such a ring is only in the way for directions in a small spot, at most 19.5° wide.

[045c](../math-model/threshold/045c-counting-shared-rays-once.md) looks at the ends of the extra right angles.  For flat structures on at most 30 rays the notes [041e](../math-model/matching/041e-two-extra-ends.md), [041f](../math-model/matching/041f-two-exceptional-edges.md), [041g](../math-model/matching/041g-one-exceptional-edge.md) and [041h](../math-model/matching/041h-shared-pair.md) show that at least three ends are at shared rays.  With that, 35 becomes 36 if there are at most four odd rings.

4. A ring of six bases
----------------------

Two bases with a common ray can be turned against each other about that ray.  The averages are worst for us, and so best for a system, when the turn is 45°.  Each deviation has a price, cos² of twice the angle.

![A ring of six bases, and the turns in the cheapest ring](../writeup/img/ring-of-six.svg)

In a ring of six bases the turns cannot all be 45°.  Together they cost at least 0.92 ([031d](../math-model/flat-continuation/031d-contact-triangles.md)); the cheapest ring we found numerically costs 0.934.
With 14 bases there are many such rings, and [046c](../math-model/winner-backup/046c-six-cycle-savings.md) adds them up.  Least number of extra right angles in a flat system where no ray can be left out:

| bases | on 29 rays | on 30 rays |
|---|---|---|
| 12 | 24 | 26 |
| 13 | 19 | 21 |
| 14 | **14** | **16** |

(12 and 13 bases: [046b](../math-model/winner-backup/046b-sinks-and-candidates.md).)

5. Two rays close together
--------------------------

> **Lemma ([041d](../math-model/matching/041d-five-loose-bases.md), by hand).**  If two rays are at most 45° apart, both can be 1 together with a colouring of any four separate bases that do not contain them.

![Two rays 42 degrees apart, four bases, and a choice in each](../writeup/img/two-close.svg)

*Why.*  Measure each ray by its squared cosine with the direction halfway between the two.  In a base these add up to 1.  A ray that must be 0, because it is at a right angle to one of the two, has a very small number.  So whenever a base has only one choice left, that choice has nearly all of the weight, and everything at a right angle to it has very little.  Four bases are too few to run out.

6. A case that was missing
--------------------------

The Lean proof of 041e found that the text left out one case: a group of five bases next to a group of nine.

![A group of five bases and a group of nine](../writeup/img/five-and-nine.svg)

The theorem holds.  The case has a short repair, and a group of nine like this does not even fit in space (leave out one base with two shared rays; what remains is excluded by 045b).  The text has been repaired since.  The details are in [note 7](../for-math-model/007-two-small-gaps.md).

7. Does it help the search?
---------------------------

**No.**  An agent built the rules into a copy of the solver: at least 35 joined pairs, two limits on the number of right angles at a ray or a pair, five right angles at a shared ray.

| test | result |
|---|---|
| 36 pieces with 29 rays, 18.8 million conflicts | the first four rules never reject anything |
| 140 random structures with 26 to 29 rays, 20 seconds each | what could be saved is at most 0.12% with 35 joined pairs, 0.6% with the limit on right angles |
| 21 structures, rules switched on | the same number of conflicts, 5% more time |

The reason: a partial graph in the search still has room for about 53 joined pairs, far above 35.  Of the 232 graphs with 11 bases and no colouring that we have, none has fewer than 35 joined pairs either.
What does help is that structures leave the list.  The limits for a base in section 2 were found too late for this test.

8. What was checked, and what is in Lean
----------------------------------------

We ran the programs of all notes in this table and got the numbers in the texts.  More than that:

| notes | our own check | Lean ([`lean-structure/`](../lean-structure/README.md)) |
|---|---|---|
| 031g | the whole search repeated | not yet |
| 040b | | proved: `TurnsHarmonic/` |
| 040c | | proved: `TangentTurns/` |
| 040d, 042c | | proved: `ManyMates/`, `MarkedComparisons/`, with its table of angles in `AngleTables/`; the totals 64 and 65 without it |
| 043 | | proved: `PromotedCentres/` |
| 041c, 041d | bounds sampled; all 15,625 cases of one step of the lemma in section 5 | proved: `FiveLoose/` |
| 041f, 041g | safe positions tested on all graphs with 5 to 11 bases; the long case distinction **not** read completely | 041g proved; 041f rests on the search on 15 rays |
| 041h | the first counts repeated with own code for groups of 6 to 12 bases | proved, with its search as a named hypothesis |
| 043c | all combinations recounted: nine left over, each breaks a rule | proved: `FourTiesColour/` |
| 045c | both thresholds recomputed | proved: `SharedOnce/` |
| 046, 046b | constants and the table of cases recomputed | 046 proved: `ReflectedRepairs/`, without its full table; 046b proved: `SinksCandidates/` |
| 046c | the last shapes on 29 rays enumerated with own code: the same four | proved: `SixCycles/` |
| 047, 047b | known systems, see section 2 | 047 proved: `TwelveInterior/`; 047b in progress |

024, 041e, 045, 045b and the first proof for four bow-ties (if its search is right) are in Lean; see the table of [round 41](41-thirteen-structures-left.md#8-what-was-checked-and-what-is-in-lean).

**Not proved.**  Nothing here excludes 11 bases on 29 rays: nine structures are open.  For 12 to 14 bases there are only lower bounds for the number of right angles.
