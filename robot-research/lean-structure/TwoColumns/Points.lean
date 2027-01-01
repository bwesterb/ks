import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Small facts on the seven nonzero points of three-dimensional space over two elements, by the kernel -/

open Finset

namespace TwoColumns

abbrev F3 := Fin 3 → ZMod 2

set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000

theorem fano_size : ∀ I : Finset F3, 0 ∉ I → ∑ v ∈ I, v = 0 → I.card = 0 ∨ I.card = 3 ∨ I.card = 4 ∨ I.card = 7 := by decide +kernel
theorem fano_two : ∀ o p q : F3, p ≠ 0 → q ≠ 0 → p ≠ q → p ≠ o → q ≠ o → ∃ a, a ≠ 0 ∧ a ≠ p ∧ a ≠ q ∧ a ≠ o ∧ p + a ≠ 0 ∧ p + a ≠ p ∧ p + a ≠ q ∧ p + a ≠ o ∧ a ≠ p + a := by decide +kernel
theorem fano_five : ∀ o o' p q : F3, p ≠ 0 → q ≠ 0 → p ≠ q → p ≠ o → q ≠ o → p + q ≠ o → p ≠ o' → q ≠ o' → p + q ≠ o' →
    ∃ w, (w = p ∨ w = q ∨ w = p + q) ∧ ∃ a, a ≠ 0 ∧ a ≠ p ∧ a ≠ q ∧ a ≠ p + q ∧ a ≠ o ∧ a ≠ o' ∧ w + a ≠ 0 ∧ w + a ≠ p ∧ w + a ≠ q ∧ w + a ≠ p + q ∧ w + a ≠ o ∧ w + a ≠ o' ∧ a ≠ w + a := by decide +kernel
theorem fano_line : ∀ o o' : F3, ∃ p q : F3, p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧ p ≠ o ∧ q ≠ o ∧ p + q ≠ o ∧ p ≠ o' ∧ q ≠ o' ∧ p + q ≠ o' := by decide +kernel
theorem fano_four : ∀ a b c d : F3, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a + b + c = 0 ∨ a + b + d = 0 ∨ a + c + d = 0 ∨ b + c + d = 0 ∨ a + b + c + d = 0 := by decide +kernel
theorem fano_self : ∀ p : F3, p + p = 0 := by decide +kernel

end TwoColumns
