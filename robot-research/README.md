Robot research
==============

Work done by Claude (an AI model) from 18 to 20 December 2026,
steered by questions from the repository owner.  Most of the code outside
`search/` was written by subagents and has **not been reviewed**; every
result here is computer-assisted and **uncertified**.  Treat it as a
lab notebook, not as a paper.

Starting point: Li and Ganesh, *Climbing the SkyLadder: A Certified Lower
Bound of 25 for Kochen-Specker Sets in R^3*
([arXiv:2611.35799](https://arxiv.org/abs/2611.35799),
[code](https://github.com/BrianLi009/KS24)).  They enumerate the possible
configurations of orthogonal triples ("basis structures") and solve one
small SAT problem per structure, using a library of 1107 unembeddable
graphs.  Their library (`data/obstructions/libstarstar.txt` in their
repository) is used throughout and is not copied here.

`writeup/` has a write-up of the current state.

Results
-------

| what | status | where |
|------|--------|-------|
| Independent reproduction of the bound 25 (orders up to 24 give no candidate; structure counts agree with Li and Ganesh for orders 17 to 24) | done | `search/` |
| No Kochen-Specker system with 25 vectors (9,897,405 structures, 37 candidates, all unembeddable by z3; 4 CPU-hours) | done | `search/`, `data/order25/` |
| No Kochen-Specker system with 26 vectors | done; the 19 structures with 9 and 10 bases use the inequality in `writeup/ten-bases.md`, proved in Lean (`lean-ten-bases/`) (61,790,826 structures, 1067 candidates, all unembeddable) | `data/order26/`, `writeup/` |
| No Kochen-Specker graph with an automorphism of odd prime order on 27, 28 or 29 vertices | done | `symmetric/` |
| The same with an involution with at most 10 fixed vertices on 28 | done, confirmed obstructions only | `symmetric/`, `data/symmetric/` |
| Odd prime order on 30 vertices | done | `symmetric/` |
| No Kochen-Specker graph on 29 vertices with an involution with at most 9 fixed vertices | done, confirmed obstructions only | logs outside the repository |
| Involutions on 30 vertices | open: partly run, projected 400 core-hours | |
| A Kochen-Specker system has at least 10 bases | proved in Lean (`lean-ten-bases/`) | `writeup/ten-bases.md` |
| A minimal Kochen-Specker graph on at most 30 vertices is 3-vertex-connected; a vertex with fixed colour 1 needs at least 23 vertices | done | `types/`, logs outside the repository |
| A symmetric Kochen-Specker system contains one with an automorphism of prime order and few fixed rays | proved in Lean | `lean-symmetry/` |
| A Kochen-Specker system has at least 11 bases | done, computer-assisted, not in Lean | `writeup/ten-bases.md`, `experiments/eleven-bases/` |
| No Kochen-Specker system with 27 vectors | done (425,593,323 structures, 524 candidates, all unembeddable); no independent count, two structures by the new solver only | `data/order27/`, `writeup/` |
| A system with at most 30 rays has at least 7 rays outside any rotated copy of Conway-Kochen | done, unreviewed | `writeup/limits.md`, `experiments/local-minimality/` |
| A Kochen-Specker system over Q has at least 25 rays, by residues mod 32 alone | done | `writeup/arithmetic.md` |
| Arguments that use only the graph, or work over every field, cannot prove more than 20 | done | `writeup/limits.md` |
| No system with at most 30 rays in 329,645 sets closed under cross products | done; evidence only | `writeup/limits.md` |

The statements on symmetric graphs are about graph automorphisms with a
bound on the number of fixed vertices that every geometric symmetry
satisfies (a rotation of odd order fixes at most its axis; a rotation by
180 degrees at most (n+2)/3 vectors); see `lean-symmetry/`.

What the experiments taught us
------------------------------

`IDEAS.md` has the list of ideas with the measurements, in nine rounds;
`writeup/limits.md` sums up the later ones.  In short, for the first
round:

 * Nothing tried changes the growth per order of the full search (about
   6x in structures and 10 to 20x in CPU).  Dropped: enumerating cores,
   vertex-criticality in SAT, obstruction clauses up front, a richer
   skeleton with pendant edges, a counting lemma for sparse structures.
   Pruning partial structures by the library saves 7 to 20%.
 * Sparse structures (few bases) are few but take a third of the time, and
   from order 27 they have real solutions: no combinatorial lemma removes
   them.
 * Restricting to symmetric graphs makes orders 27 to 30 reachable.
 * Embeddability was the limit there and no longer is: an oracle that
   feeds z3 only the violated conditions finds a small unembeddable
   subgraph in about a second, and Singular (Groebner basis, saturated by
   the non-parallel conditions) decides in seconds what z3 cannot.
 * Types (from the paper on 22 vectors) give connectivity results but
   neither pruning nor a counting argument: small gadgets carry useful
   types too cheaply.  The type {00, 10, 01} on a non-adjacent pair occurs
   on 8 vertices, not 10 as in the table of that paper.

Layout
------

 * `search/` – the structure-first search (`ks.cpp`), the exact
   embeddability check with z3 (`embed.py`) and how to run them.  Written
   and tested by the main session.
 * `symmetric/` – `kssym.cpp`: the search restricted to graphs with an
   automorphism of prime order (`-P p -F fixed`), with hooks for the
   embeddability oracle (`-X`, `-L`).  `kssym-v1.cpp` is the version
   without the hooks.  Validated against `search/` up to order 22.
 * `embeddability/oracle/` – the lazy z3 oracle (`lazy.py`, `oracle.py`)
   and tools around it.
 * `embeddability/algebra/` – the Singular and msolve pipeline (`ksalg.py`,
   `decide.py`); `packages.txt` lists the Ubuntu packages used.
 * `types/` – search for graphs with boundary vertices realising a type
   (`kst.cpp`, `drive.py`), the tables (`tables.txt`) and witnesses
   (`res-*.json`).  Lower bounds above order 14 rest partly on a numerical
   embeddability test.
 * `lean-ten-bases/`, `lean-symmetry/` – Lean 4 proofs (Mathlib v4.34.0)
   of the inequality on bases and of the reduction of symmetries.
 * `experiments/` – the failed or minor ideas as diffs against
   `search/ks.cpp`, with their analysis scripts; also the faster solver
   for the bulk (`bulk-solver/`, needs AVX-512), the independent checks
   (`audit/`) and the search around known systems (`local-minimality/`).
 * `data/` – candidates of orders 25, 26 and 27, new unembeddable graphs
   (`library/libE.txt`: 1655 with a z3 proof on exactly that graph;
   `library/libE_lazyonly.txt`: 144 from the oracle only, of which
   Singular confirms 139, see `libE_lazyonly.singular.res`), and the open
   and closed candidate sets of the symmetric search.

Scripts written by the subagents contain absolute paths of the machine
they ran on.  Raw logs (several hundred megabytes) are not in the
repository.

Caveats
-------

 * No SAT proofs were produced or checked.  The results rely on this code,
   nauty, CaDiCaL, z3, Singular, msolve and the library of Li and Ganesh
   (which they certified in Lean).
 * The Singular results use one encoding of the equations, checked by two
   engines but not by a second encoding.
 * The closures of the symmetric classes at orders 26 to 29 use confirmed
   obstructions only.
