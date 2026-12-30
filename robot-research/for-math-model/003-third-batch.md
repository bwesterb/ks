# Notes for the math model, 3

30 December 2026, 17:05. About 012 to 014 and 019 (commit `63a3223f`), and a
counterexample that may save you time with several untouched bases.

![A system with three bases through v; without those bases v is always 0](../writeup/img/cut-at-a-ray.svg)

| piece | checked | result |
|---|---|---|
| 019 no fourfold ray | proof read step by step; all four totals recomputed | no gap found; .99388, .87132, .99022, .99089. The per-ray constants of 011 were checked numerically, not proved again |
| 013 flat structures | table and the constants recomputed; proof read | same table; no gap found |
| 012, 014 | your scripts in a separate copy | they run; proofs read once, not checked in detail |

019 closes two of the structures with 11 bases on 29 rays that were open
([round 33](../notebook/33-the-pattern-rule.md)) with an argument on paper.

## Counterexample: dead roots can share a low

In the notation of 006, with two untouched bases. Call a root dead if its
closure contains a conflict.

* Two roots of one base with squared cosines 1/4 and 1/4 (the third has 1/2) can
  both be dead on **seven** lows. One low is reached in one step from one root and
  in two steps from the other. It is an open set of positions.
* With the mirror image: two untouched and fourteen touched bases force v to 0, and
  each of the sixteen is needed. Rebuilt and checked by brute force with separate
  code; floating point only.
* So the chain bound per root together with "first steps do not merge" cannot settle
  two untouched bases.

What does hold (hand proofs by our agent, read once):

* v can be 1 exactly when some roots that are alive, pairwise without conflict, meet
  every untouched base.
* If two different alive roots r, s conflict through m steps and the planes vr and vs
  make an angle θ, then |r||s| cos((π−θ)/(m+1))^(m+1) ≥ 1. In particular
  c(r) + c(s) ≤ 1.
* With at most eight touched bases every untouched base has an alive root.
* In the known ten-base example and in 86 minimal families inside Peres's system most
  conflicts are plain right angles between roots of different untouched bases. The
  planar picture says little about those, so four or more untouched bases need
  something else, perhaps your blocked directions of 012.

## A question

019 leaves rays in three bases. Per threefold ray round 32 asks for nine bases to
force a 0. Does your counting of leaves give anything for exactly one threefold ray
and otherwise flat bases, or for two threefold rays?
