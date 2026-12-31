import NineRequired.SignCheck
import Mathlib

/-! # The tables of `SignTables.lean` are complete, by kernel computation -/

namespace NineRequired

/-- The code of three digits. -/
def cd (a b c : ℕ) : ℕ := a + 3 * b + 9 * c

theorem cd_lt {a b c : ℕ} (ha : a < 3) (hb : b < 3) (hc : c < 3) : cd a b c < 27 := by unfold cd; omega
theorem cd_0 {a b c : ℕ} (ha : a < 3) : cd a b c % 3 = a := by unfold cd; omega
theorem cd_1 {a b c : ℕ} (ha : a < 3) (hb : b < 3) : cd a b c / 3 % 3 = b := by unfold cd; omega
theorem cd_2 {a b c : ℕ} (ha : a < 3) (hb : b < 3) : cd a b c / 9 = c := by unfold cd; omega

/-! ### The tables are complete -/

def rowOK (a c k : ℕ) : Bool := (List.range 3).all fun t => bal (dgt c t) (orD a (col33 k t)) && bal (dgt a t) (orD c (row33 k t))

set_option maxRecDepth 100000 in
theorem TR_c0 : ∀ a < 3, ∀ c < 27, ∀ k < 126, rowOK (0 + a) c k = true → (TRm (0 + a) c).testBit k = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem TR_c1 : ∀ a < 3, ∀ c < 27, ∀ k < 126, rowOK (3 + a) c k = true → (TRm (3 + a) c).testBit k = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem TR_c2 : ∀ a < 3, ∀ c < 27, ∀ k < 126, rowOK (6 + a) c k = true → (TRm (6 + a) c).testBit k = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem TR_c3 : ∀ a < 3, ∀ c < 27, ∀ k < 126, rowOK (9 + a) c k = true → (TRm (9 + a) c).testBit k = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem TR_c4 : ∀ a < 3, ∀ c < 27, ∀ k < 126, rowOK (12 + a) c k = true → (TRm (12 + a) c).testBit k = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem TR_c5 : ∀ a < 3, ∀ c < 27, ∀ k < 126, rowOK (15 + a) c k = true → (TRm (15 + a) c).testBit k = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem TR_c6 : ∀ a < 3, ∀ c < 27, ∀ k < 126, rowOK (18 + a) c k = true → (TRm (18 + a) c).testBit k = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem TR_c7 : ∀ a < 3, ∀ c < 27, ∀ k < 126, rowOK (21 + a) c k = true → (TRm (21 + a) c).testBit k = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem TR_c8 : ∀ a < 3, ∀ c < 27, ∀ k < 126, rowOK (24 + a) c k = true → (TRm (24 + a) c).testBit k = true := by decide +kernel

theorem TR_complete : ∀ a < 27, ∀ c < 27, ∀ k < 126, rowOK a c k = true → (TRm a c).testBit k = true := by
  intro a ha c hc k hk h
  obtain ⟨q, r, hq, hr, rfl⟩ : ∃ q r, q < 9 ∧ r < 3 ∧ a = 3 * q + r := ⟨a / 3, a % 3, by omega, by omega, by omega⟩
  interval_cases q
  · exact TR_c0 r hr c hc k hk h
  · exact TR_c1 r hr c hc k hk h
  · exact TR_c2 r hr c hc k hk h
  · exact TR_c3 r hr c hc k hk h
  · exact TR_c4 r hr c hc k hk h
  · exact TR_c5 r hr c hc k hk h
  · exact TR_c6 r hr c hc k hk h
  · exact TR_c7 r hr c hc k hk h
  · exact TR_c8 r hr c hc k hk h

set_option maxRecDepth 100000 in
theorem TZ_complete : ∀ s < 3, ∀ t < 3, ∀ k < 126, dgt (row33 k s) t ≠ 0 → (TZm s t).testBit k = true := by decide +kernel

end NineRequired
