import TriangleRules.Statement

/-!
# Four graphs without an embedding: definitions

Definitions only.  Theorems: `Main.lean`.  Controls: `Examples.lean`.  The reusable lemmas "one ray
at the pole, the others as cross products" are in `Pole.lean`.

An embedding (`TriangleRules.IsEmbedding`) gives every vertex a nonzero vector of ℝ³, different
vertices vectors on different lines, and joined vertices orthogonal vectors.

The graphs are the four lines of `four-graphs/graphs.txt`, numbered 0 to 3 as there.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourGraphs

/-- The graph on the vertices `0, …, n - 1` with the listed edges. -/
def graphOf (n : ℕ) (L : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val, j.val) ∈ L ∨ (j.val, i.val) ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (L : List (ℕ × ℕ)) : DecidableRel (graphOf n L).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i.val, j.val) ∈ L ∨ (j.val, i.val) ∈ L)))

/-- Edges of graph 0 (18 vertices, 30 edges). -/
def edges0 : List (ℕ × ℕ) := [
    (0, 1), (0, 2), (0, 17), (1, 2), (1, 16), (2, 10), (2, 13), (3, 4), (3, 5), (3, 17), (4, 5),
    (4, 15), (5, 8), (5, 13), (6, 7), (6, 8), (6, 12), (7, 8), (7, 9), (8, 16), (9, 10),
    (9, 11), (10, 15), (11, 12), (11, 13), (12, 13), (14, 15), (14, 16), (14, 17), (15, 16)]

/-- Graph 0 of the text. -/
abbrev graph0 : SimpleGraph (Fin 18) := graphOf 18 edges0

/-- Graph 0 without its last right angle 9-11. -/
abbrev open0 : SimpleGraph (Fin 18) := graphOf 18 (edges0.erase (9, 11))

/-- Edges of graph 1 (16 vertices, 27 edges). -/
def edges1 : List (ℕ × ℕ) := [
    (0, 1), (0, 2), (0, 15), (1, 2), (1, 14), (2, 8), (2, 11), (3, 4), (3, 5), (3, 15), (4, 5),
    (4, 13), (5, 10), (6, 7), (6, 8), (6, 15), (7, 8), (7, 9), (8, 13), (9, 10), (9, 11),
    (10, 11), (10, 14), (12, 13), (12, 14), (12, 15), (13, 14)]

/-- Graph 1 of the text. -/
abbrev graph1 : SimpleGraph (Fin 16) := graphOf 16 edges1

/-- Graph 1 without its last right angle 7-9. -/
abbrev open1 : SimpleGraph (Fin 16) := graphOf 16 (edges1.erase (7, 9))

/-- Edges of graph 2 (18 vertices, 31 edges). -/
def edges2 : List (ℕ × ℕ) := [
    (0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (1, 5), (1, 16), (2, 17), (3, 6), (3, 7), (3, 15),
    (4, 5), (4, 13), (5, 7), (6, 7), (6, 17), (7, 12), (8, 9), (8, 10), (8, 17), (9, 10),
    (9, 15), (10, 11), (11, 12), (11, 13), (11, 16), (12, 13), (14, 15), (14, 16), (14, 17),
    (15, 16)]

/-- Graph 2 of the text. -/
abbrev graph2 : SimpleGraph (Fin 18) := graphOf 18 edges2

/-- Graph 2 without its last right angle 4-13. -/
abbrev open2 : SimpleGraph (Fin 18) := graphOf 18 (edges2.erase (4, 13))

/-- Edges of graph 3 (17 vertices, 28 edges). -/
def edges3 : List (ℕ × ℕ) := [
    (0, 1), (0, 3), (0, 4), (1, 8), (1, 9), (1, 15), (2, 5), (2, 6), (2, 14), (3, 4), (3, 5),
    (3, 7), (3, 13), (4, 16), (5, 6), (5, 7), (6, 12), (7, 9), (8, 9), (8, 16), (9, 11),
    (10, 11), (10, 12), (10, 16), (11, 12), (13, 14), (13, 15), (14, 15)]

/-- Graph 3 of the text. -/
abbrev graph3 : SimpleGraph (Fin 17) := graphOf 17 edges3

/-- Graph 3 without its last right angle 1-15. -/
abbrev open3 : SimpleGraph (Fin 17) := graphOf 17 (edges3.erase (1, 15))

/-- `x` is a *solution* for the graph `G`: nonzero vectors, joined vertices orthogonal.  Different
vertices may have vectors on one line. -/
structure IsSolution {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  orth : ∀ v w, G.Adj v w → ⟪x v, x w⟫_ℝ = 0

/-- For every listed pair the two vectors are on different lines. -/
def DifferentOn {n : ℕ} (x : Fin n → E) (D : List (Fin n × Fin n)) : Prop :=
  ∀ p ∈ D, ∀ r : ℝ, x p.2 ≠ r • x p.1

/-- The pairs of graph 0 that the proof needs on different lines. -/
def used0 : List (Fin 18 × Fin 18) := [
    (17, 16), (17, 15), (17, 2), (17, 5), (2, 5), (5, 16), (2, 15), (16, 6), (13, 6), (10, 7)]

/-- The pairs of graph 1 that the proof needs on different lines. -/
def used1 : List (Fin 16 × Fin 16) := [
    (15, 13), (15, 14), (15, 2), (15, 5), (15, 7), (12, 0), (5, 14), (10, 2)]

/-- The pairs of graph 2 that the proof needs on different lines. -/
def used2 : List (Fin 18 × Fin 18) := [
    (17, 16), (17, 15), (17, 7), (17, 10), (17, 0), (14, 2), (1, 7), (10, 16), (11, 7)]

/-- The pairs of graph 3 that the proof needs on different lines. -/
def used3 : List (Fin 17 × Fin 17) := [
    (16, 1), (16, 9), (16, 3), (16, 12), (8, 4), (3, 9), (5, 12), (7, 13), (13, 2)]

end FourGraphs
