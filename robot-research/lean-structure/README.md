Lean proofs about the structure of a system
===========================================

Lean 4 / Mathlib proofs, written by an AI model, of theorems that were first
proved by hand in [rounds 20 to 30](../IDEAS.md#the-notebook).  What was learned:
[round 31](../notebook/31-hand-proofs-in-lean.md).

![Six drawings, one for each folder](../writeup/img/six-theorems.svg)

| folder | what is proved |
|--------|----------------|
| `ThreeSquares/` | three squared cosines round a base add up to at most 1; when a base fits on three rays; the path rule; from certificates: the 1622 candidates of orders 25 to 27 and 15 graphs with 11 bases are not embeddable, not even with complex rays |
| `Exchange/` | the number of loose bases; exchanging parts of two colourings; linked gaps |
| `BowTies/` | right angles between bases and bow-ties; when loose bases can stop the rest; rays that are always 0 or 1 |
| `Balance/` | a base that stops a balanced colouring; the system that results; how many right angles rigidity needs |
| `StarBases/` | bases through one ray need at least seven others; no ray in five of 11 bases on 29 rays |
| `Fields/` | odd primes give colourings; the second position; rational systems; the parity theorem; the system on 36 rays moves |

Read the `Statement.lean` files for the definitions and `Structure.lean` for a list
of main theorems with the axioms they use; the `Examples.lean` files have controls.

**What it does not prove.**

 * That the lists of candidates are complete, so no bound on the number of rays.
 * Hilbert reciprocity.  `parity`, `twin_or_dyadic` and `system_twin_or_dyadic` in
   `Fields/` have it as a hypothesis, `HilbertReciprocity F`; over Q it is not needed.

No `sorry`, no added axiom, no `native_decide`.

Build: Lean `v4.34.0`, Mathlib `v4.34.0`; `lake exe cache get && lake build`.
It uses [../lean-rules](../lean-rules/README.md) and
[../lean-ten-bases](../lean-ten-bases/README.md).
