import ForcedConway.Statement

/-!
# The five lists of Conway and Kochen: kernel computations (056bp42, section 2)

This file does not open `Classical`: everything here is computed.
-/

open Finset

namespace ForcedConway

open Exchange.Examples

/-- The bases 2, 3, 5, 10, ..., 16 of the text. -/
def b10 : Fin 10 → Fin 3 → Fin 31 := ![![15, 6, 5], ![15, 7, 1], ![20, 10, 0], ![23, 16, 9], ![25, 14, 11], ![26, 21, 2], ![27, 24, 0], ![28, 19, 4], ![29, 17, 3], ![30, 13, 3]]
/-- Without the base `k` of the ten. -/
def b9 (k : Fin 10) : Fin 9 → Fin 3 → Fin 31 := fun i => b10 (k.succAbove i)
/-- The base of the ten that is deleted, for each of the four lists. -/
def del (S : Finset (Fin 17)) : Fin 10 := if 2 ∉ S then 0 else if 3 ∉ S then 1 else if 15 ∉ S then 8 else 9

variable {n : ℕ}

/-- The right angles between bases without a common ray, computed. -/
def wit (e : Fin n → Fin 3 → Fin 31) : Finset (Sym2 (Fin 31)) :=
  ((univ : Finset ((Fin n × Fin 3) × (Fin n × Fin 3))).filter fun q => q.1.1 < q.2.1 ∧ (∀ a b, e q.1.1 a ≠ e q.2.1 b) ∧ dot (z (e q.1.1 q.1.2)) (z (e q.2.1 q.2.2)) = 0).image fun q => s(e q.1.1 q.1.2, e q.2.1 q.2.2)

/-- The pairs of bases in contact, computed. -/
def tch (e : Fin n → Fin 3 → Fin 31) : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2 ∧ (∀ a b, e p.1 a ≠ e p.2 b) ∧ ∃ a b, dot (z (e p.1 a)) (z (e p.2 b)) = 0

/-- The same bases. -/
def same (e : Fin n → Fin 3 → Fin 31) (S : Finset (Fin 17)) : Prop :=
  (∀ i, ∃ t ∈ S, (∀ a, ∃ b, base17 t b = e i a) ∧ ∀ b, ∃ a, e i a = base17 t b) ∧ ∀ t ∈ S, ∃ i, (∀ a, ∃ b, base17 t b = e i a) ∧ ∀ b, ∃ a, e i a = base17 t b

set_option maxRecDepth 100000
theorem dels : del (ten.erase 2) = 0 ∧ del (ten.erase 3) = 1 ∧ del (ten.erase 15) = 8 ∧ del (ten.erase 16) = 9 := by decide +kernel
/-- The four lists, one at a time. -/
theorem four_lists {P : Finset (Fin 17) → Fin 10 → Prop} (h0 : P (ten.erase 2) 0) (h1 : P (ten.erase 3) 1) (h2 : P (ten.erase 15) 8) (h3 : P (ten.erase 16) 9) : ∀ S ∈ nines, P S (del S) := fun S hS => by
  rw [nines, mem_insert, mem_insert, mem_insert, mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl
  · rw [dels.1]; exact h0
  · rw [dels.2.1]; exact h1
  · rw [dels.2.2.1]; exact h2
  · rw [dels.2.2.2]; exact h3
theorem same9 : ∀ S ∈ nines, same (b9 (del S)) S := four_lists (P := fun S k => same (b9 k) S) (by unfold same; decide +kernel) (by unfold same; decide +kernel) (by unfold same; decide +kernel) (by unfold same; decide +kernel)
theorem same10 : same b10 ten := by unfold same; decide +kernel
theorem tch9 : ∀ S ∈ nines, (tch (b9 (del S))).card = 31 := four_lists (P := fun _ k => (tch (b9 k)).card = 31) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem tch10 : (tch b10).card = 38 := by decide +kernel
theorem wit9 : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 8 ∨ k = 9 → (wit (b9 k)).card = 24 := by decide +kernel
theorem wit10 : (wit b10).card = 25 := by decide +kernel
theorem del_mem : ∀ S ∈ nines, del S = 0 ∨ del S = 1 ∨ del S = 8 ∨ del S = 9 := four_lists (P := fun _ k => k = 0 ∨ k = 1 ∨ k = 8 ∨ k = 9) (by decide) (by decide) (by decide) (by decide)
theorem L9_mem : ∀ m ∈ [[15, 14, 13, 12, 11, 10, 5, 3, 2], [16, 14, 13, 12, 11, 10, 5, 3, 2], [16, 15, 14, 13, 12, 11, 10, 5, 2], [16, 15, 14, 13, 12, 11, 10, 5, 3]], (univ.filter fun a : Fin 17 => a.val ∈ m) ∈ nines := by decide +kernel
theorem L10_mem : ∀ m ∈ [[16, 15, 14, 13, 12, 11, 10, 5, 3, 2]], (univ.filter fun a : Fin 17 => a.val ∈ m) = ten := by decide +kernel
theorem bases10 : (∀ i a b, a ≠ b → b10 i a ≠ b10 i b ∧ dot (z (b10 i a)) (z (b10 i b)) = 0) ∧ ∀ i j, i ≠ j → ∃ a, ∀ b, b10 i a ≠ b10 j b := by decide +kernel

end ForcedConway
