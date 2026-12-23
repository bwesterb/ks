Orders 25, 26 and 27
====================

[write-up](README.md) | [results](../README.md) | [index of ideas](../IDEAS.md)

**A Kochen-Specker system has at least 28 rays** (provisional: computer-
assisted and uncertified; no SAT proofs were logged).  The published
bound is 25.  Program and method: [../search/](../search/README.md).

| order | structures | candidates | embeddable | status |
|-------|-----------|------------|------------|--------|
| up to 24 | counts equal those of Li and Ganesh for 17 to 24 | 0 | | reproduces the bound 25 |
| 25 | 9,897,405 | 37 (31 up to isomorphism) | 0 | complete |
| 26 | 61,790,826 | 1067 | 0 | complete; 19 structures use the inequality of [bases.md](bases.md), proved in Lean |
| 27 | 425,593,323 | 524 | 0 | complete; no independent count; two structures by the new solver only |

Order 25
--------

No Kochen-Specker system with 25 rays, so at least 26.
Each candidate is refuted three ways: z3, an exact linear certificate,
and the sign test (see [embeddability.md](embeddability.md)).

Order 26
--------

No Kochen-Specker system with 26 rays, so at least 27.  The order was run
in 4800 parts.  4799 finished: 61,788,202 structures, 1065 candidates.  The
last part also holds all structures with fewer than 12 bases and did not
finish in 20 hours, so it was redone in pieces:

| bases | structures | candidates | how |
|-------|-----------|------------|-----|
| 12 or more, the part's own share | 2264 | 0 | plain rerun |
| 11 | 341 | 2 | plain rerun, one process per structure, about 3 hours on 8 cores |
| 10 | 18 | 0 | with E' + S2 >= 39 from [bases.md](bases.md) as a constraint; without the library there are 67 completions, all unembeddable by z3 |
| 9 | 1 | | impossible by [bases.md](bases.md) |

The pieces add up to the 61,790,826 structures counted independently.
The 1065 candidates are refuted by z3 or Singular, by an exact linear
certificate and by the sign test (see [embeddability.md](embeddability.md)); the two with 11
bases by z3 and by the sign test.  The unfinished part printed 10
candidates before it was abandoned; all 10 are refuted by two
implementations of the sign test, the first 6 also by z3.

The 19 structures with 9 and 10 bases rest on [bases.md](bases.md).  The two
facts used (at least 10 bases; E' + S2 >= 39 for exactly 10 bases) are
proved in Lean in `../lean-ten-bases/`.  What is not checked there is
that the search program encodes that constraint correctly; this was
tested against unconstrained runs at orders 21 to 23.

Order 27
--------

No Kochen-Specker system with 27 rays, so at least 28.  Of
24,000 parts 23,998 finished, with 506 candidates.  The other two, 0 and
840, hit the limit of 4 hours; their 21,476 structures were solved one by
one and gave 18 more candidates.  Of the 524 candidates
(`../data/order27/`) the sign test refutes 523; the other one passes it
and is refuted by z3 and by Singular (no embedding even over C).

Different from orders 25 and 26:

 * The number of structures was not confirmed by an independent count.
 * Two structures, 0.18580 and 0.18582 (part.index), are settled by the
   new solver (`../experiments/bulk-solver/`) only; the program used for
   all others was still running on them when this was written.  Three
   structures were finished by both programs, with the same outcome.
 * Most candidates have a single exact refutation.
 * Structures with 10 to 17 bases carry the constraint from the
   inequality of [bases.md](bases.md), proved in Lean.

Audit of the search program
---------------------------

A separate agent looked for a bug that wrongly excludes a
case at orders 25 and 26 and found none.  It checked the library against
23 large embeddable sets (no graph of the library occurs in them),
refuted 5912 of its graphs with two implementations of the sign test and
the other 1345 by Singular or z3, compared complete solution sets with a
separate generator at orders 10 to 15, and confirmed the two structure
counts with its own enumerator (`../experiments/audit/`).  A rerun of
order 25 with the larger library of order 27 found no candidate; each of
the 31 graphs of the first run contains a graph of that library.

Review of the new solver
------------------------

The two structures of order 27 settled by the new solver alone, and any
run of order 28, rest on `../experiments/bulk-solver/`.  A second agent
looked for a bug in it that loses solutions and found none: order 24
agrees with the old program part by part, about 746,000 models agree with
CaDiCaL when the library is small or absent, 327 known candidate classes
of order 27 were found again, and seven planted bugs were caught
([notebook, round 11](../notebook/11-solver-review.md)).
