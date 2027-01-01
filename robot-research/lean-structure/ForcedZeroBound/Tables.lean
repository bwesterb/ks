import ForcedZeroBound.Statement

/-! # Finite facts about the labels of 091 (without classical decidability) -/

set_option maxRecDepth 4000

namespace ForcedZeroBound

/-- The six bases of active rays, and the selection. -/
def bases091 : List (Finset (Fin 18)) := [{0, 2, 8}, {1, 9, 10}, {3, 11, 12}, {8, 13, 14}, {9, 13, 15}, {14, 16, 17}]
def sel : Finset (Fin 18) := {0, 3, 9, 14}

def edges : List (Fin 18 × Fin 18) := [(0, 2), (0, 8), (2, 8), (1, 9), (1, 10), (9, 10), (3, 11), (3, 12), (11, 12), (8, 13), (8, 14), (13, 14), (9, 13), (9, 15), (13, 15), (14, 16), (14, 17), (16, 17)]
def selPairs : List (Fin 18 × Fin 18) := [(0, 3), (0, 9), (0, 14), (3, 9), (3, 14), (9, 14)]

theorem edges_all : ∀ t ∈ bases091, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (i, j) ∈ edges ∨ (j, i) ∈ edges := by
  intro t ht
  simp only [bases091, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem selPairs_all : ∀ i ∈ sel, ∀ j ∈ sel, i ≠ j → (i, j) ∈ selPairs ∨ (j, i) ∈ selPairs := by
  have k : ∀ i j : Fin 18, i ∈ sel → j ∈ sel → i ≠ j → (i, j) ∈ selPairs ∨ (j, i) ∈ selPairs := by decide +kernel
  exact fun i hi j hj n => k i j hi hj n

theorem missed : ∀ q ∈ pairs091, (∀ b ∈ q, b ∉ sel) → q = {4, 5} ∨ q = {6, 7} := by
  intro q hq m
  simp only [pairs091, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact absurd (by decide) (m 0 (by decide))
  · exact absurd (by decide) (m 3 (by decide))
  · exact Or.inl rfl
  · exact Or.inr rfl

def apartPairs : List (Finset (Fin 18) × Finset (Fin 18)) :=
  [({0, 1}, {2, 3}), ({0, 1}, {4, 5}), ({0, 1}, {6, 7}), ({2, 3}, {4, 5}), ({2, 3}, {6, 7}), ({4, 5}, {6, 7})]

theorem apart_all : ∀ q ∈ pairs091, ∀ q' ∈ pairs091, q ≠ q' → (q, q') ∈ apartPairs ∨ (q', q) ∈ apartPairs := by
  intro q hq q' hq' n
  simp only [pairs091, List.mem_cons, List.not_mem_nil, or_false] at hq hq'
  rcases hq with rfl | rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl | rfl <;> first
    | exact absurd rfl n
    | (left; simp only [apartPairs, List.mem_cons, true_or, or_true]; done)
    | (right; simp only [apartPairs, List.mem_cons, true_or, or_true]; done)

theorem card_three : ∀ t₀ ∈ bases091, t₀.card = 3 := by
  intro t ht
  simp only [bases091, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem hit : ∀ t₀ ∈ bases091, ∃ i ∈ t₀, i ∈ sel := by
  intro t ht
  simp only [bases091, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem nodup_pairs : pairs091.Nodup := by decide +kernel
theorem nodup_bases : bases091.Nodup := by decide +kernel

end ForcedZeroBound
