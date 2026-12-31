import UnavoidablePairs.Tests
import Mathlib.Data.Sym.Sym2

/-! # Small finite facts, by evaluation (this file does not open `Classical`) -/

namespace UnavoidablePairs

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
lemma cross_facts : ∀ i < 9, ∀ j < 9, bit 21438100656683399206824539617849259852080 i j = true →
    (i < 3 ∧ 3 ≤ j ∧ j < 6 ∧ ¬(i = 0 ∧ j = 3)) ∨ (j < 3 ∧ 3 ≤ i ∧ i < 6 ∧ ¬(j = 0 ∧ i = 3)) ∨
    (3 ≤ i ∧ i < 6 ∧ 6 ≤ j ∧ ¬((i = 3 ∨ i = 4) ∧ j = 6)) ∨ (3 ≤ j ∧ j < 6 ∧ 6 ≤ i ∧ ¬((j = 3 ∨ j = 4) ∧ i = 6)) ∨
    (i < 3 ∧ 6 ≤ j ∧ ¬((i = 0 ∨ i = 1) ∧ (j = 6 ∨ j = 7))) ∨ (j < 3 ∧ 6 ≤ i ∧ ¬((j = 0 ∨ j = 1) ∧ (i = 6 ∨ i = 7))) := by decide +kernel

lemma names_facts : ∀ s ∈ names, (∀ i < 8, s.getD i 0 < 8) ∧ (∀ i < 8, ∀ j < 8, s.getD i 0 = s.getD j 0 → i = j) ∧ ∀ k < 8, ∃ i < 8, s.getD i 0 = k := by
  decide +kernel

lemma shape_facts : ∀ i j : Fin 8, inShape i j = true ↔ s(i, j) = s(0, 1) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(0, 3) ∨ s(i, j) = s(0, 4) ∨
    s(i, j) = s(3, 4) ∨ s(i, j) = s(5, 6) ∨ s(i, j) = s(5, 7) ∨ s(i, j) = s(6, 7) ∨ s(i, j) = s(1, 5) ∨ s(i, j) = s(3, 6) := by decide +kernel

end UnavoidablePairs
