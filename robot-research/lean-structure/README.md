Lean proofs about the structure of a system
===========================================

Lean 4 / Mathlib proofs, written by an AI model, of theorems that were first
proved by hand in [rounds 20 to 38](../IDEAS.md#the-notebook).  What was learned:
[round 31](../notebook/31-hand-proofs-in-lean.md),
[round 34](../notebook/34-more-proofs-in-lean.md),
[round 35](../notebook/35-taking-over.md),
[round 36](../notebook/36-the-cap-rule.md), [round 37](../notebook/37-squeezing.md) and
[round 38](../notebook/38-all-angles-at-once.md).

![Six drawings, one for each of the first six folders](../writeup/img/six-theorems.svg)

![Five drawings, one for each of the next five folders](../writeup/img/five-theorems.svg)

![`TakeOver/`: a ray takes over the 1 from a ray of its own base](../writeup/img/take-over.svg)

![`Polygon/`: three polygons round the rays of a base leave little room for a failure](../writeup/img/blame-polygons.svg)

![`CapRule/`: the circle of a ray must be covered by the regions where a base fails](../writeup/img/cap-rule.svg)

![`Mates/`: the polygon of a ray is larger if two neighbours are at a right angle](../writeup/img/two-mates.svg)

![`Interval/`: twelve steps show that ray 0 is near ray 5](../writeup/img/near-far.svg)

| folder | what is proved |
|--------|----------------|
| `ThreeSquares/` | three squared cosines round a base add up to at most 1; when a base fits on three rays; the path rule; from certificates: the 1622 candidates of orders 25 to 27 and 15 graphs with 11 bases are not embeddable, not even with complex rays |
| `Exchange/` | the number of loose bases; exchanging parts of two colourings; linked gaps |
| `BowTies/` | right angles between bases and bow-ties; when loose bases can stop the rest; rays that are always 0 or 1 |
| `Balance/` | a base that stops a balanced colouring; the system that results; how many right angles rigidity needs |
| `StarBases/` | bases through one ray need at least seven others; no ray in five of 11 bases on 29 rays |
| `Fields/` | odd primes give colourings; the second position; rational systems; the parity theorem; the system on 36 rays moves |
| `Cutting/` | without its own bases a ray is always 0; no colouring exactly if the three rays of a base are forced to 0; what a needed loose base does for its neighbours |
| `PatternRule/` | the pattern rule; three areas on the sphere; 55 graphs that have no rays in space, not even with coinciding rays |
| `OneMistake/` | colourings with one mistake and how it moves; islands; repair recipes as weights |
| `ThreeLoose/` | the score lemma; 14 to 43 extra right angles for 11 bases on 29 rays with exactly three loose ones |
| `FourGraphs/` | four graphs on 16 to 18 rays that are not embeddable |
| `TakeOver/` | the take-over theorem for any graph and any order, its shares on the sphere, also for groups of bases; the bound from colourings with one mistake |
| `Polygon/` | the largest share of directions at which a base fails, by the numbers of its neighbours; exact for two at every ray |
| `CapRule/` | the cap rule: one inequality for every ray; two exact numbers; the 31 candidates on 25 rays have no rays in space |
| `Mates/` | two neighbours at a right angle make the polygon larger; 3T + E ≥ n + 33, so at least 29 extra right angles for three loose bases and four bow-ties |
| `Interval/` | squared cosines: the sum over a base, four in a row, at most 1/9 and 1/5 after two and three forced moves; a checker for three halves, and with it 217 graphs with 11 bases on 29 rays that are not embeddable; a second proof of rule 1' (five untouched bases) |
| `Linear/` | rings of five: a linear rule for squared cosines, a checker for sums of linear rules, and with it all 494 graphs of round 38 are not embeddable |
| `SharedWinner/` | at least 32 extra right angles for 11 bases in bow-ties and loose bases; for any number of bases, 1 ≤ 0.0132312 E + 0.05362104 T with E extra right angles and T bases ([math-model 011](../math-model/twelve-bases/011-bowtie-bound.md)) |

Read the `Statement.lean` files for the definitions and `Structure.lean` for a list
of main theorems with the axioms they use; the `Examples.lean` files have controls.

**What it does not prove.**

 * That the lists of candidates are complete, so no bound on the number of rays.
 * The computed table with the largest share per base.  `Mates/` proves one as good if every ray has at least two neighbours that count, weaker for one.
 * The certified computation of 31 extra right angles ([`../experiments/bow-ties/`](../experiments/bow-ties/README.md)); `SharedWinner/` proves 32 without it.
 * The interval test of round 38 as a whole: only its ingredients for at most three forced moves are here.
 * That a forced 0 needs 20 rays: a hypothesis in `ThreeLoose/`.
 * Hilbert reciprocity.  `parity`, `twin_or_dyadic` and `system_twin_or_dyadic` in
   `Fields/` have it as a hypothesis, `HilbertReciprocity F`; over Q it is not needed.

No `sorry`, no added axiom, no `native_decide`.

Build: Lean `v4.34.0`, Mathlib `v4.34.0`; `lake exe cache get && lake build`.
It uses [../lean-rules](../lean-rules/README.md) and
[../lean-ten-bases](../lean-ten-bases/README.md).
