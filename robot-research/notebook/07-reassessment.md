Seventh round (21 December): reassessment
=========================================

[index](../IDEAS.md) | [previous](06-number-of-bases.md) | [next](08-tolerance.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

**Changed since:**

 * The new solver was reviewed afterwards ([round 11](11-solver-review.md)).
 * The rerun of order 25 finished without a candidate.

 * Forbidden local configurations (agent reducible, NOTES.txt in
   ~/ks-results/agents/reducible).  Lemma: if a triangle {v,a,b} of a
   vertex-minimal system has two vertices v, a of degree 3 with outside
   neighbours w, y, then without v and a every colouring has w = y = 1,
   b = 0.  Two non-adjacent vertices of fixed colour 1 need at least 25
   vertices (path 7), so no triangle has two vertices of degree 3 when
   n <= 26 (hand proof, plus the uncertified searches of path 7).  As
   clauses: removes 5 to 20% of the models at orders 21 to 27, no change
   in CPU (0.92 to 1.05).  Violated by 13 of 31, 251 of 1067 and 226 of
   497 candidates of orders 25, 26, 27.  Not true in general: a 34-ray
   integer system has such a triangle.  For n = 27 to 30 it needs the
   forced-colour search at orders 25 to 28 (estimated 40 to 300,000
   CPU-hours).  Other small configurations tested all have realisations
   with at most 33 rays: nothing further to exclude cheaply.

![A base with two rays v and a of degree 3: without them their outside neighbours must both have colour 1](../writeup/img/degree-three.svg)

 * Correction: the "precheck" counter of ks.cpp counts structures in which
   some colouring cannot be blocked by any allowed edge, not structures
   killed by the library (that is "libdead").

 * Fresh look at everything (agent fresh, ~/ks-results/agents/fresh,
   NOTES.txt).  No idea that changes the growth.  Found:
     - Numbering rays in many bases first (the order of symsparse) also
       helps the dense bulk: 645 s -> 555 s on 9 random order-27 parts
       (0.94 to 1.43x per part), 1.9x on one other part, 2.1x on 8 sparse
       structures, 2.7x there with cubes.  Same 2,495 classes at order
       21.  Not yet combined with the sign patterns of signsearch.
     - A 25-ray integer set (54 edges, 14 bases) with one ray of fixed
       colour 1, verified exactly; so that minimum is 23, 24 or 25.
     - Splitting off a base that shares no ray: fails as a lemma (the
       gadget exists with about 21 rays, heuristic) and as a search.
     - Theorems minus one edge: Petersen in none of 1,610 candidates, the
       two 14-vertex ones in 141.  Untested as a pruning rule.
     - Five sparse graphs (18 rays, 30 edges; 19 rays) pass library and
       sign test but do not embed numerically; undecided by z3, Singular.
     - Literature (web pages, not full papers): arXiv:2610.27523 claims
       the double-cap conjecture (density 1 - 1/sqrt 2), which would
       prove optimality of the round cap; arXiv:2604.19947: the smallest
       KS set containing the 25-ray completion of Yu-Oh has 33 rays.

 * Soundness audit (agent audit, ~/ks-results/agents/audit, NOTES.txt):
   no bug that wrongly excludes a case at orders 25 and 26.  Library: no
   graph of the 7,257 lies in any of 23 large embeddable sets; 5,912 are
   refuted by two independent sign tests, the other 1,345 by Singular
   and/or z3 (one line rests on z3 plus an earlier Singular run).
   ks.cpp read line by line; Conway-Kochen 31 is found through -f with
   the full library; complete solution sets agree with a geng-based
   generator at orders 10 to 15 (357 comparisons); own stage 2 agrees on
   about 2,600 structures of orders 25 to 27.  Independent enumerator
   confirms 9,897,405 and 61,790,826 structures.  The order-27 graph
   that passes the sign test has no embedding even over C (two Singular
   encodings).  Remarks: part.sh does not test hard=0 (it was 0
   everywhere); the abandoned order-26 part printed 10 candidates, not 6
   (1,075 in total, all refuted); 7,178 distinct library graphs.
   ksr -D (every pendant ray has two outside neighbours) is not implied
   by minimality; for ten disjoint bases it follows from the certified
   greedy constants (9 x 0.100304 + 0.060676 < 1).
   Still trusted: nauty, CaDiCaL, no SAT proofs.  Order-25 stage 2 not
   rerun by the audit; full rerun started (~/ks-results/order25/rerun).

 * Dense bulk (agent bulk, ~/ks-results/agents/bulk, NOTES.txt; program
   kbH.cpp, mini.h, trie.h).  Stage 2 is 5.2, 7.6, 5.5, 6.2x faster at
   orders 24 to 27 on random parts (4.0, 5.7, 3.8, 5.1x with the
   generator); growth about 16x per order against 18x, within sampling
   error.  A small dedicated CDCL solver (4-cycles and triangles on
   bitmasks, bit-sliced colouring clauses, a library hit is a conflict),
   20 library patterns matched on partial assignments (5 hardly help, 90
   cost too much), the same patterns pruning the generator, lex-leader by
   degree.  Old program: 82% of the time at order 27 is in SAT calls after
   the first; T = 14 to 16 take 84% of it.  Only 1.7x on a slow sparse
   structure.  Validated: model counts without library at orders 19 to
   22, complete orders 22 and 23, a few parts of 26 and 27 (one part
   lists 185 candidates against 145: all 145 are among them, the rest are
   supergraphs, the full count is 185 with both).  Not reviewed.
   Order 28: 850 +- 190 CPU-hours for the bulk, sparse tail unknown,
   perhaps 1,100 more (14 of 15 sampled parts of 60,000 finished).

*Added 25 December:* both papers were read in part since:
[literature](../writeup/literature.md#sets-without-orthogonal-pairs).  The second
starts from the 25 rays generated by the 13 of Yu and Oh, so it does not
cover Conway-Kochen, which has the 13 but not the 25.
