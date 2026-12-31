import EightMargin.SignCheck
import NineRequired.SignComplete2

/-! # The tables of `SignTables.lean` are complete, by kernel computation -/

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace EightMargin
open NineRequired (bal orD L23 r0 r1 slot colm TRm TZm cd)

/-- Matrix number `i` between a pair and a full triple. -/
def L (i : ℕ) : ℕ := L23.getD i 0

theorem mem_L {x : ℕ} (h : x ∈ L23) : ∃ i < 24, L i = x := by
  revert x; decide +kernel

theorem sl_eq : ∀ i < 24, sl i = slot (L i) := by decide +kernel
theorem co_eq : ∀ i < 24, co i = colm (L i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tq_complete : ∀ m < 15, ∀ x < 24, ∀ y < 24, bal (dig m 0 0) (orD (r0 (L x)) (r0 (L y))) = true →
    bal (dig m 0 1) (orD (r0 (L x)) (r1 (L y))) = true → bal (dig m 1 0) (orD (r1 (L x)) (r0 (L y))) = true →
    bal (dig m 1 1) (orD (r1 (L x)) (r1 (L y))) = true → (tq m x).testBit y = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem txm_eq : ∀ x < 24, ∀ y < 24, txm x y = Nat.land (Nat.land (TRm (r0 (L x)) (r0 (L y))) (TRm (r1 (L x)) (r1 (L y))))
    (cond (Nat.beq (sl x) (sl y)) (2 ^ 128 - 1) (TZm (co x) (co y))) := by decide +kernel

set_option maxRecDepth 100000 in
theorem trm_eq : ∀ a < 27, ∀ c < 27, trm a c = TRm a c := by decide +kernel

theorem nsc_complete : ∀ s < 2, ∀ c < 3, ∀ y < 24, ¬(sl y = s ∧ co y = c) → (nsc s c).testBit y = true := by decide +kernel
theorem cmx_complete : ∀ c < 4, ∀ y < 24, co y ≤ c → (cmx c).testBit y = true := by decide +kernel

/-- The 15 codes: every 2 by 2 matrix of signs with a plus in each row and column and not two zeros. -/
theorem code_ex' : ∀ a < 3, ∀ b < 3, ∀ c < 3, ∀ d < 3, ((a = 1 ∨ c = 1) ∧ (b = 1 ∨ d = 1) ∧ (a = 1 ∨ b = 1) ∧ (c = 1 ∨ d = 1) ∧
    ¬(a = 0 ∧ d = 0) ∧ ¬(b = 0 ∧ c = 0)) → ((List.range 15).any fun m => Nat.beq (dig m 0 0) a && Nat.beq (dig m 1 0) b &&
      Nat.beq (dig m 0 1) c && Nat.beq (dig m 1 1) d) = true := by decide +kernel

theorem code_ex {a b c d : ℕ} (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (h1 : a = 1 ∨ c = 1) (h2 : b = 1 ∨ d = 1)
    (h3 : a = 1 ∨ b = 1) (h4 : c = 1 ∨ d = 1) (h5 : ¬(a = 0 ∧ d = 0)) (h6 : ¬(b = 0 ∧ c = 0)) :
    ∃ m < 15, dig m 0 0 = a ∧ dig m 1 0 = b ∧ dig m 0 1 = c ∧ dig m 1 1 = d := by
  have := code_ex' a ha b hb c hc d hd ⟨h1, h2, h3, h4, h5, h6⟩
  rw [List.any_eq_true] at this
  obtain ⟨m, hm, h⟩ := this
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨m, List.mem_range.1 hm, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem code_con : ∀ m < 15, ∀ s < 2, ∀ t < 2, dig m s t = 0 → m ∈ con := by decide +kernel
theorem code_non : ∀ m < 15, (∀ s < 2, ∀ t < 2, dig m s t ≠ 0) → m ∈ non := by decide +kernel
theorem code_con00 : ∀ m < 15, dig m 0 0 = 0 → m ∈ con00 := by decide +kernel
theorem code_con0 : ∀ m < 15, ∀ t < 2, dig m 0 t = 0 → m ∈ con0 := by decide +kernel
theorem code_con1 : ∀ m < 15, ∀ s < 2, dig m s 0 = 0 → m ∈ con1 := by decide +kernel
theorem dig_swp : ∀ c < 15, ∀ s < 2, ∀ t < 2, swp c < 15 ∧ dig (swp c) t s = dig c s t := by decide +kernel
theorem dig_lt : ∀ c < 15, ∀ s < 2, ∀ t < 2, dig c s t < 3 := by decide +kernel

end EightMargin
