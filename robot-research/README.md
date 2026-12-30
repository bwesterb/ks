Robot research
==============

Work done by Claude (an AI model) since 18 December 2026, steered by
questions from the repository owner.  The question: how many rays does a
Kochen-Specker system in R^3 need?  The smallest known has 31 (Conway and
Kochen).  The best lower bound with checked certificates is 28 (Kirchweger,
Peitl and Szeider, 27 December 2026); others had 25, 26 and 27 before us.
See [what is already published](writeup/literature.md).

**Current result: at least 29** (provisional).  Everything here is
computer-assisted and **uncertified** unless a Lean proof is named, and
most of the code outside `search/` was written by subagents and is not
reviewed.  Treat it as a lab notebook, not as a paper.

![Bounds over the years: the smallest known system went from 33 to 31 rays, the lower bound from 18 to 28, and provisionally to 29](writeup/img/history.svg)

Where to start
--------------

 * [writeup/](writeup/README.md): what we have, by subject.
 * [writeup/literature.md](writeup/literature.md): what others have
   published, and which of our results were known.
 * [IDEAS.md](IDEAS.md): every idea tried, its outcome, and what is open.
 * [notebook/](IDEAS.md#the-notebook): the notes behind both, by date.
 * [search/](search/README.md): the search program and how to run it.

Results
-------

Status: *Lean* = proved in Lean; *computed* = exhaustive computation,
uncertified; *evidence* = not exhaustive.

| what | status | details | code and data |
|------|--------|---------|---------------|
| **Lower bound** | | | |
| Orders up to 24 give no candidate; structure counts agree with Li and Ganesh for 17 to 24 | computed | [search](search/README.md) | `search/` |
| No system with 25 rays (9,897,405 structures, 37 candidates) | computed | [lower-bound](writeup/lower-bound.md) | `data/order25/` |
| No system with 26 rays (61,790,826 structures, 1067 candidates) | computed; uses the Lean bound on bases | [lower-bound](writeup/lower-bound.md) | `data/order26/` |
| No system with 27 rays (425,593,323 structures, 524 candidates) | computed; no independent count | [lower-bound](writeup/lower-bound.md) | `data/order27/`, `experiments/bulk-solver/` |
| No system with 28 rays (654,621,513 structures, 153,991 candidates) | computed; no independent count; uses rules proved in Lean | [round 24](notebook/24-the-run-of-order-28.md) | `data/order28/`, `experiments/order28-run/` |
| **Number of bases** (orthogonal triples) | | | |
| At least 10 | Lean | [bases](writeup/bases.md) | `lean-ten-bases/` |
| At least 11 | computed, with hand proofs | [bases](writeup/bases.md) | `experiments/eleven-bases/` |
| With 11 bases on 29 rays no ray lies in five of them, and at least three bases are loose | Lean | [round 31](notebook/31-hand-proofs-in-lean.md) | `lean-structure/` |
| With 11 bases on 29 rays at most one ray lies in three of them, and none in more | hand proofs | [round 41](notebook/41-thirteen-structures-left.md) | `math-model/` |
| In every system at least twelve rays lie off any three planes at right angles; with exactly twelve it contains Conway-Kochen or Peres | computed, with hand proofs | [round 42](notebook/42-nine-structures-left.md) | `math-model/` |
| **Special systems** | | | |
| A symmetric system contains one with a symmetry of prime order and few fixed rays | Lean | [symmetric](writeup/symmetric.md) | `lean-symmetry/` |
| None of the 1622 graphs left over at 25 to 27 rays is embeddable | Lean | [embeddability](writeup/embeddability.md) | `lean-unembeddable/` |
| The same 1622 graphs, a second way: angles forced by the colouring | hand proofs and exact certificates | [embeddability](writeup/embeddability.md) | `experiments/angle-rule/` |
| The same 1622 graphs, a third way: three squared cosines round a base | Lean | [embeddability](writeup/embeddability.md) | `experiments/three-squares/`, `lean-structure/` |
| No symmetric system with at most 29 rays; on 30 only half-turns are open | computed | [symmetric](writeup/symmetric.md) | `symmetric/`, `data/symmetric/` |
| A system over Q has at least 25 rays, by residues mod 32 alone | computed | [arithmetic](writeup/arithmetic.md) | |
| **Structure** | | | |
| A minimal system with at most 30 rays has a 3-connected graph; a ray of forced colour 1 needs at least 23 rays | computed | [write-up](writeup/README.md#smaller-results) | `types/` |
| A ray that is 0 in every colouring needs exactly 20 rays | computed, exact certificates; the four hardest graphs in Lean | [round 32](notebook/32-forcing-a-zero.md) | `types/`, `experiments/forcing-a-zero/` |
| The pattern rule: a graph is no system if weighted failures of its bases average below 1; three numbers from space exclude 39 graphs with 11 bases | rule and 37 of the graphs in Lean, 2 by certificate | [round 33](notebook/33-the-pattern-rule.md) | `experiments/pattern-rule/`, `lean-structure/` |
| A proof that a system has no colouring needs at least six cases; Conway-Kochen has six | hand proof | [round 27](notebook/27-loose-bases-and-angles.md) | `experiments/loose-bases/` |
| Arguments that use only the graph, or work over every field, cannot prove more than 20 | computed | [limits](writeup/limits.md) | |
| **Looking for fewer than 31** | | | |
| At most 30 rays: at least 7 lie outside any rotated copy of Conway-Kochen | computed | [constructive](writeup/constructive.md) | `experiments/local-minimality/` |
| Nothing up to 30 rays in 329,645 sets closed under cross products | evidence | [constructive](writeup/constructive.md) | |

What we learned
---------------

 * Nothing tried changes the growth of the search: about 16 times more
   CPU per ray.  The best gain is a factor of about 5
   ([cost.md](writeup/cost.md)).
 * Structures with few bases are few, but they decide when an order
   finishes, and no lemma removes them.
 * Embeddability is no longer the obstacle: the exact tests together
   decide every candidate of the searches
   ([embeddability.md](writeup/embeddability.md)).
 * A proof without enumeration has to use the ordering of the reals
   ([limits.md](writeup/limits.md)).

Layout
------

| directory | contents |
|-----------|----------|
| [writeup/](writeup/README.md) | results by subject |
| `writeup/figures/`, `writeup/img/` | the programs that draw the figures, and the figures |
| `notebook/` | dated notes, indexed in [IDEAS.md](IDEAS.md#the-notebook) |
| [search/](search/README.md) | the search (`ks.cpp`) and the exact embeddability check with z3 (`embed.py`) |
| `symmetric/` | `kssym.cpp`: the search restricted to graphs with an automorphism of prime order (`-P p -F fixed`), with hooks for the embeddability oracle (`-X`, `-L`); `kssym-v1.cpp` is the version without them |
| `embeddability/oracle/` | the lazy z3 oracle (`lazy.py`, `oracle.py`) and tools around it |
| `embeddability/algebra/` | the Singular and msolve pipeline (`ksalg.py`, `decide.py`); `packages.txt` lists the Ubuntu packages used |
| `types/` | search for graphs with boundary vertices realising a type (`kst.cpp`, `drive.py`), tables (`tables.txt`) and witnesses (`res-*.json`); lower bounds above order 14 in the tables rest partly on a numerical test |
| [lean-ten-bases/](lean-ten-bases/README.md), [lean-symmetry/](lean-symmetry/README.md), [lean-unembeddable/](lean-unembeddable/README.md), [lean-rules/](lean-rules/README.md), [lean-structure/](lean-structure/README.md) | Lean 4 proofs (Mathlib v4.34.0) |
| [experiments/](experiments/README.md) | the new solver, the audit, and smaller experiments |
| [data/](data/README.md) | candidates and unembeddable graphs |

Caveats
-------

 * No SAT proofs were produced or checked.  The results rely on this code,
   nauty, CaDiCaL, z3, Singular, msolve and the library of 1107
   unembeddable graphs of Li and Ganesh, which they certified in Lean
   (`data/obstructions/libstarstar.txt` in
   [their repository](https://github.com/BrianLi009/KS24), not copied here).
 * The Singular results use one encoding of the equations, checked by two
   engines; only some were repeated with a second encoding.
 * Scripts written by subagents contain absolute paths of the machine they
   ran on, and raw logs (several hundred megabytes, `~/ks-results/` in the
   notes) are not in the repository.

Starting point: Li and Ganesh, *Climbing the SkyLadder: A Certified Lower
Bound of 25 for Kochen-Specker Sets in R^3*
([arXiv:2611.35799](https://arxiv.org/abs/2611.35799)).
