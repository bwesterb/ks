Twentieth round (25 and 26 December): checked searches and a proof in Lean
==========================================================================

[index](../IDEAS.md) | [previous](19-ten-ideas-worked-out.md) | [next](21-the-covering-conjecture.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Eight agents (F1 to F3 Fable, O1 to O5 Opus) went on with the results of
[round 19](19-ten-ideas-worked-out.md).  Raw work in
`~/ks-results/agents/round20`.  The bound stays 28, provisionally.

1. The last step of the search, in Lean
---------------------------------------

**None of the 1622 candidates of orders 25, 26 and 27 is embeddable**, as
a theorem in Lean 4 (O2): 1618 by products of sines, the other four by
adding squared cosines over bases.  It is in
[lean-unembeddable](../lean-unembeddable/README.md).  Every check is done by the kernel; no
`native_decide`, no extra axioms.  Checked: the statement read, everything
built again in a separate copy, and the graphs in Lean compared with our
list by separate code.

What it does not say: that the search missed no graph.  In Lean this is
an explicit assumption, and with the theorem it is equivalent to the
bound 28.

2. Every "no" of the solver checked
-----------------------------------

O4 found no real error in the fast solver.  Three planted errors that
round 19 had missed led to a better test: the solver writes down why each
structure has no solution, and a separate program without shared code
checks every step.

 * Order 28 with the 13 rays: 60 random parts of 4000, 3.6 million
   structures, all accepted.
 * It costs about twice the CPU time.
 * Checked: with two planted errors, with one that crashes and with the
   solver killed halfway no part is accepted.
 * It does not see structures that are never generated.

**Order 29 with the 13 rays, every step checked: no system.**  20,000
parts, 564,239,825 structures, seven hours with 9 parts at a time; no
part was refused by the checker.

 * One graph was left:
   ```
   \{dAH?`AgYAWDGO??AG?B??OO@G?`??P??GD???S??Qa?_A@??_??O@c??GW?CS???cCC
   ```
   29 rays, 64 pairs, 12 bases.  It is not embeddable: refuted by the
   sign test and by a product of sines, whose certificate was multiplied
   out by separate code.
 * It has q = 23.  So the rule of 23 holds for a false graph too, and from
   29 rays on it no longer separates our candidates from real systems.
   It is also the first candidate that contains the 13 rays.
 * The search uses our library of unembeddable graphs.  Without it, 46 of
   48 sample parts finished within 24 seconds and left 18,652 graphs.  The
   sign test, which does not use the library, refutes all of them.

3. Beyond the 13 rays
---------------------

![Which searches from a fixed seed are done, by number of rays, and what the others would cost](../writeup/img/seed-searches.svg)

O1 made the program work for any seed, also with coordinates in number
fields.  All 25 seeds on 15 and 16 rays are done up to 24 rays: nothing.
If the 13, the 15 and the 24 were all excluded, every 16 rays of a
smaller system would be 3-colourable.  That is not a bound: seeds of 17
rays and more remain.

F1 asked whether a system on at most 30 rays can be turned into one that
contains the 13.  Rotating, reflecting, dropping pairs and identifying
rays are one operation: a map that keeps enough pairs orthogonal.  A real
critical set of 36 rays without the 13 has no other image under it (partly
numerical), and in more than 160,000 steps the 13 never came or went.  So
this route does not lead to the 13.  Not tried: replacing a part by one of
the same type, as in the paper.

4. Why 23?
----------

F2 found no proof, but a hint where one must come from.  In the graphs we
have, the sign test alone lets graphs through from q = 13 on, products of
sines alone from q = 10 on, and no uncolourable graph with q <= 22 passes
both.  Over C there are products of sines but no signs, and there the rule
fails.  Guess: the rule follows from the two together.

5. Flat systems
---------------

F3 looked for flat sets that are bad for the hybrid rule of G3 (matching
first, then greedy).  The worst has 0.67 failures on average at 30 rays,
below the 1 that a proof needs.  The search was much shorter than planned,
so this is weak evidence.  What is missing for a proof is the same as in
[round 15](15-flat-systems.md): a bound on the number of pairs outside the
bases, or on how many of them can have bad angles at once.

6. Complex rays
---------------

O3: our search for order 27 could be done over C, for "at least 28"
there, at 350 to 800 CPU-hours.  The sign test and the inequality on
bases use real numbers and drop out; of the 7178 library graphs 5277 have
an exact proof over C, and 94 have a complex realisation (numerical).
Nine bases that share no ray take a third to a half of the time; an
argument against them would have to come first.  Orders up to 26 would
rest on the archive of ZchengH20.

7. Literature
-------------

O5: products of sines are in the archive of ZchengH20; for five rays in a
ring in Wu ([2611.24604](https://arxiv.org/abs/2611.24604)).  No earlier
source found for the rule of 23 or for a list of seeds beyond the 13.  By
a known criterion 136 of the other 152 seeds rule out a colouring in every
quantum state, as Yu and Oh's 13 do (floating point; not checked).
