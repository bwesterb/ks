Ninth round (22 December): neighbourhood of the known systems, gadgets
======================================================================

[index](../IDEAS.md) | [previous](08-tolerance.md) | [next](10-near-misses.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Two agents, both finished; not reviewed.

![A ray orthogonal to two old rays is their cross product; a wild ray is orthogonal to at most one](../writeup/img/wild-rays.svg)

 * Local minimality (agent swap, ~/ks-results/agents/swap, NOTES.txt;
   sources in `experiments/local-minimality/`).  C = Conway-Kochen 31,
   U = C with all cross products of two of its rays (147 rays).  A ray
   outside U is *wild*: it is orthogonal to at most one ray of C.  SAT
   over the choice of rays, geometry of the wild rays learned lazily or
   enumerated exactly up to signature.
     - Any number of new rays: a system with at most 30 rays has at
       least 4 wild rays (W = 0, 1, 2, 3 all refuted).
     - A system with at most 30 rays has at least 7 rays outside C, so
       it shares at most 23 with any rotated copy: removing k <= 7 rays
       of C cannot be repaired with k - 1 new ones.  (Copy means the
       coordinates, not a different embedding of a part of the graph.)
     - C is the only system with at most 31 rays inside U.
     - Peres 33 (U has 217 rays): a system with at most 32 rays has at
       least 4 wild rays and at least 6 new ones.  Six new rays with
       exactly 5 wild is the one case missing for 7 (`q13.sh`).
     - Validation: Conway-Kochen is found again after deleting 2, 3,
       4, 5 and 8 of its rays, also when some of them are wild for the
       rest.  The completeness of the lists of wild groups is a hand
       argument, unchecked; no SAT proofs.
   This is about all rotations of C at once: a system may be placed in
   any way relative to C.  It says nothing about systems far from C.
 * The 8-vertex 01-gadget as a case split (agent unavoid,
   ~/ks-results/agents/unavoid, NOTES.txt).  No speed-up; dropped.
     - The gadget (two non-adjacent vertices that cannot both be 1) is in
       every completion of the search at orders 17 to 22 (computed) and
       in all but 7 of about 1,600 candidates: missing in 0 of 31, 4 of
       1073, 2 of 506 at orders 25, 26, 27, and in one non-embeddable
       graph of order 23.  With one gadget on 11 vertices added it is
       unavoidable up to order 23, and one of the two occurs in every
       candidate.  Only "some gadget" is forced in general (short hand
       proof, unchecked).
     - Minimal gadgets up to 11 vertices: one on 8, none on 9 and 10, two
       on 11 without the first.
     - CPU, plain against split: 4.5 against 15 to 20 s; 119 against
       over 152 s; 143 against over 222 s (the last two stopped
       unfinished).  Loaded machine, single runs; the slowest structures
       were not tried.  The case without the gadget takes 4 to 7% of the
       plain time, but nearly all completions contain the gadget, so the
       other case is as hard as before.

![The gadget on 8 rays and the two on 11 rays, with the two rays that cannot both be 1](../writeup/img/small-gadgets.svg)

*Added 25 December:* "some gadget is forced" is theorem 1 of
Ramanathan and others (arXiv:1807.00113).  That 8 rays is the least is in
Arends (2009) and in arXiv:1805.00796.  The two gadgets on 11 rays were
not found ([literature](../writeup/literature.md#gadgets)).
