Seventeenth round (25 December): motions, and ten left-field agents
===================================================================

[index](../IDEAS.md) | [previous](16-minimal-systems.md) | [next](18-proposals.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Section 1 continues [round 16](16-minimal-systems.md).  After that ten
agents, five Fable and five Opus, each looked for ideas from another
field, with at most half an hour of computing.  Raw work in
`~/ks-results/agents/minimal2` and `~/ks-results/agents/leftfield`.
"Checked" means recomputed in the main session with separate code.
Nothing here changes the bound of 28, and no agent found a system below
31 rays.

1. Does every motion end in a coincidence?
------------------------------------------

If a system can move with all its pairs kept, and two rays then coincide,
there is a smaller system.  Is that always the end of a motion?  **No.**

 * After dropping the pairs that are not needed, 92 of 92 one-parameter
   motions run around a closed loop without a coincidence (numerical;
   they close to within 0.001).  The smallest has 36 rays and 79 pairs
   (`experiments/minimal/moving36.txt`).  Checked: it is uncolourable and
   no ray can be left out (`check36.py`).
 * With *all* pairs kept, none of 21,153 real critical sets with at most
   46 rays moves; two are flexible only to first order.  This is weaker
   than it looks: the sets were cut from very regular ones.
 * What remains true: take a smallest system that has the most pairs
   among the smallest ones.  A motion of it never has a coincidence and
   never gains a pair.

**Such a motion can only rock.**  Follow unit vectors along it.  The inner
product of two rays that are not orthogonal never becomes 0, so it keeps
its sign.  Hence no ray turns all the way around another: if x, y, z is a
base that stays fixed, a ray turning about x would at some moment be
orthogonal to y.  And if the motion closes up, the unit vectors return
with the same signs: two that return with different signs would have
changed the sign of their product, and the pairs that are not orthogonal
connect all rays.  (Proof by an agent, checked.)  Whether such a motion
exists is open; 820 linkages attached to Conway-Kochen all ended in a
coincidence, and 601 closed loops all gained a pair.

Stopping at new pairs too gives a better search for small systems
(`walk.py`): 368 reductions in 14 CPU-minutes, twice down to 31 rays and
71 pairs, never below.

2. The rule of 23
-----------------

For a set of rays count: orthogonal pairs - bases - rays.

![Pairs minus bases minus rays against the number of rays: all real critical sets are at 23 or above, all candidates at 22 or below](../writeup/img/rule23.svg)

**Conjecture.**  For every Kochen-Specker system in R^3 this is at
least 23.

 * It is 23 for Conway-Kochen, Peres and Schütte alike.  All 21,153 real
   critical sets have at least 23, and so do 16,800 runs that searched
   for a lower value in four regular sets.
 * Candidates: at most 12, 19, 20 and 22 for orders 25, 26, 27 and 28.
   Order 28 is an early sample of 159 (checked).  The full run of order 28,
   with more tests during the search, left 153,991 candidates with at most 18
   ([round 29](29-chains-and-switches.md)).
 * Adding the third ray of a pair changes nothing.  For a complete system
   the rule reads **2 bases - rays >= 23**.  The complete systems printed
   by Pavičić and Megill satisfy it, except one that they could not
   realise, with 15; it has no real realisation, see
   [literature](../writeup/literature.md#where-the-literature-and-our-notes-disagree).
 * Large systems from other sources are far above it: 87 and 124 for the
   two flat ones of [round 15](15-flat-systems.md), 293 for the one in
   section 4 (checked).
 * As Euler characteristic: fill in every base as a triangle; the rule
   says that the complex has characteristic at most -23.
 * No idea for a proof.  It is false for graphs alone: uncolourable
   squarefree graphs on 17 rays have 7.  If true it would refute every
   candidate so far, but not raise the bound, and asking for many further
   pairs did not speed up the slow structures of order 28.

3. The thirteen rays of Yu and Oh
---------------------------------

These are the axes, the face diagonals and the space diagonals of the
cube.  Their graph determines them (proved by Yu and Oh).  Cabello
already conjectured that a simplest system contains them
([literature](../writeup/literature.md#number-of-bases)); the table is
evidence for that.

| sets | contain the 13 |
|------|----------------|
| real critical sets with at most 35 rays, Conway-Kochen and Peres included | 60 of 60 |
| real critical sets with 36 rays | 119 of 120 |
| candidates of orders 25 to 28 | 0 of 1781 |

Checked (`experiments/minimal/contains13.py`).  So a search for at most 30
rays may start with 13 rays in fixed positions.  It would find a smaller
system or show that none contains these 13; it cannot raise the bound,
since a system need not contain them.  The published search of this kind,
by Li, Bright, Trandafir, Cabello and Ganesh, fixes 25 rays, and
Conway-Kochen does not contain all of those.  A program is being built.

4. Smaller results
------------------

 * **Q(sqrt 2).**  Must a system over this field contain a ray whose norm
   is a square?  No: 231 rays, 630 pairs, 106 bases, uncolourable, and no
   norm is a square even in the 2-adic completion
   (`experiments/minimal/sqrt2-no-square-norm.json`, checked).
 * **Folding.**  Identify two rays that are not orthogonal and close up;
   the quotient is again uncolourable.  Conway-Kochen has no squarefree
   quotient, Peres 12, all on 31 rays and none embeddable (numerical).
   650 real sets have 740 quotients; two embed, on 35 and 37 rays.  514
   quotients of candidates: none embeds, which is a small test of the
   bound.  Dropping unneeded pairs first would give many more.
 * **Forcing.**  If two rays with colour 1 force a third to be 1, that ray
   is at most as far from each as they are from each other.  This is why
   45 degree caps never conflict (checked).
 * **Bases as equations.**  If every base is needed, the equations "sum of
   the base = 1" are independent, so there are at most n bases (checked;
   too weak to use).
 * **Flat sets.**  With at least 11 bases, the most further pairs found on
   28, 29 and 30 rays are 25, 30 and 31, where the matching rule of round
   15 needs 33.  Numerical, small integer coordinates only.

5. What did not work
--------------------

 * Theorems on lines in the real plane (Melchior, Shnurnikov; the family
   of Sylvester and Gallai): 0 of 1622 candidates refuted.
 * Another way to compute order 28: real systems split along few rays,
   most candidates do not, and gluing halves costs as much.
 * Counting pentagons separates candidates up to order 27 but not those
   of order 28.  No bound on the number of pairs beyond squarefreeness.
 * Signs in finite fields: asking that "positive" quantities are squares
   removes all small uncolourable sets for ten primes, but gives no bound.
 * A generator without a fixed number field drifts to the coordinates of
   Conway-Kochen by itself, but found neither that system nor Peres, so
   its silence on 28 to 30 rays means nothing.
