import PentagonCut.Statement
import TypeCosts.Statement

/-!
# Twelve bases (055b): definitions and named hypotheses

`GRow` is `Row` for an abstract graph.  `ThreeTriangles` and `TwelveSearch` are the two computations of 055b, as statements about finite graphs.
-/

open TriangleRules Exchange Cutting

namespace PentagonCut

section graph
variable {W : Type} (G : SimpleGraph W) (c : Fin 5 → W)

/-- The selection `S` on the pentagon extends to the list `F` of triangles: some set of vertices without joined members meets every member of `F`, and
its members on the pentagon are the `c i` with `i ∈ S`. -/
def GRow (F : Finset (Finset W)) (S : Finset (Fin 5)) : Prop :=
  ∃ s : Set W, (∀ a ∈ s, ∀ b ∈ s, ¬G.Adj a b) ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ s) ∧ ∀ i, c i ∈ s ↔ i ∈ S

/-- A graph without a cycle of length four, a pentagon in it, and the list `F` of all its triangles. -/
structure PentagonGraph (F : Finset (Finset W)) : Prop where
  noSquare : SevenApart.NoSquare G
  inj : Function.Injective c
  adj : ∀ i, G.Adj (c i) (c (i + 1))
  all : ∀ t, t ∈ F ↔ G.IsNClique 3 t

end graph

/-- **The "separate conclusion" of 055b** (section 3, one to three bases; `twelve.py`, `contacts.cpp`).  In a finite graph without a cycle of length four
with at most three triangles, the empty row of a pentagon extends; at most one singleton row and at most one pair row fail; if one of each fails, the
pair contains the singleton. -/
def ThreeTriangles : Prop := ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : Fin 5 → W) (F : Finset (Finset W)), PentagonGraph G c F → F.card ≤ 3 →
  GRow G c F ∅ ∧ (∀ i j, ¬GRow G c F {i} → ¬GRow G c F {j} → i = j) ∧ (∀ i j, ¬GRow G c F {i, i + 2} → ¬GRow G c F {j, j + 2} → i = j) ∧
    ∀ i j, ¬GRow G c F {i} → ¬GRow G c F {j, j + 2} → i = j ∨ i = j + 2

/-- **The table and search of 055b, sections 2 and 3, for four and five bases** (`twelve.py`, `contacts.cpp`).  There is no finite graph `G` without a
cycle of length four, with a pentagon and `4` or `5` triangles, every vertex off the pentagon in one to three triangles and with three neighbours, whose rows fit
together with the angles `t` of a pentagon and the rows `S'`, `P'` of a second side with `b'` bases, `12` in all, under the rules of 055, section 1,
the incidence counts, and these further conditions of 055b: every vertex of the pentagon is in one to three bases; `G` has a singleton row; the
second side has a singleton row or a base at each vertex; and if `G` has five triangles and exactly three rows fail, all of them pair rows, then each
of these pairs extends over any three triangles of `G`. -/
def TwelveSearch : Prop := ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : Fin 5 → W) (F : Finset (Finset W)) (t : Fin 5 → ℝ) (b' : ℕ)
  (r' : Fin 5 → ℕ) (e' S' P' : Fin 5 → Prop), PentagonGraph G c F → F.card = 4 ∨ F.card = 5 →
  (∀ v, (∀ i, v ≠ c i) → (∃ s ∈ F, v ∈ s) ∧ mult F v ≤ 3 ∧ ∃ p q u, p ≠ q ∧ p ≠ u ∧ q ≠ u ∧ G.Adj v p ∧ G.Adj v q ∧ G.Adj v u) →
  (∀ i, 0 < t i) → (∀ i, t i < 1) → (∀ i, t i = (1 - t (i + 3)) * (1 - t (i + 2))) → F.card + b' = 12 →
  SideRules t F.card (fun i => mult F (c i)) (EdgeIn c F) (fun i => GRow G c F {i}) (fun i => GRow G c F {i, i + 2}) → SideRules t b' r' e' S' P' →
  SideCounts F.card (fun i => mult F (c i)) (EdgeIn c F) → SideCounts b' r' e' → (∀ i, ¬(EdgeIn c F i ∧ e' i)) →
  (∀ i, 1 ≤ mult F (c i) + r' i ∧ mult F (c i) + r' i ≤ 3) → (∀ i, ¬(GRow G c F {i} ∧ S' i)) → (∀ i, ¬(GRow G c F {i, i + 2} ∧ P' i)) →
  (∃ i, GRow G c F {i}) → ((∃ i, S' i) ∨ ∀ i, 1 ≤ r' i) →
  (F.card = 5 → (∀ i, GRow G c F {i}) → {i | ¬GRow G c F {i, i + 2}}.ncard = 3 →
    ∀ i, ¬GRow G c F {i, i + 2} → ∀ L ⊆ F, L.card = 3 → GRow G c L {i, i + 2}) → False

end PentagonCut
