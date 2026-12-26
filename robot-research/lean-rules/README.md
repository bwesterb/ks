Lean proofs of the rules in the solver
======================================

Lean 4 / Mathlib proofs, written by an AI model, of the rules by which the
solver of [round 23](../notebook/23-sharper-rules.md) discards graphs.

![Three planes at right angles; at least four bases miss all of them](../writeup/img/frame-lemma.svg)

| folder | what is proved |
|--------|----------------|
| `TriangleRules/` | the frame lemma; at least four triangles left for one vertex and for two joined vertices (rules 1 and 2); rules V and W |
| `Tight/` | at least five left if the vertex lies in at most two triangles |
| `RuleB/` | rule B, for the three vertices of a base |
| `Ring/` | the ring test |
| `RingReq/` | the ring test with the extra requirements on triangles |
| `Smallest/` | if there is a system with n rays, there is a smallest one to which the rules apply; the theorem on rays in several bases |
| `Bridge/` | the rules of `Tight/` and `Ring/` for such a smallest system; the theorem on rays in several bases for sets of rays |

Read the `Statement.lean` files for the definitions and `Rules.lean` for
the list of main theorems with the axioms they use; `Examples.lean` has controls.

![Rule V: two vertices that are not joined](../writeup/img/rule-v.svg)

**What it does not prove.**  That the C++ program applies these rules
correctly, that its list of structures is complete, or that every graph
in its library is not embeddable.  So the bound does not follow from
these files.  The proofs that the candidates of orders 25 to 27 are not
embeddable are in [../lean-unembeddable](../lean-unembeddable/README.md).

No `sorry`, no added axiom, no `native_decide`.

Build: Lean `v4.34.0`, Mathlib `v4.34.0`; `lake exe cache get && lake build`.
