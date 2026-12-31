import EightPairs.Statement
import SevenApart.Linked

/-! # The signs of the inner products of real rays fit -/

open scoped InnerProductSpace
open TriangleRules

namespace EightPairs

/-- **Expansion in a base**, with positive weights. -/
theorem expand_base {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) :
    ∃ k l m : ℝ, 0 < k ∧ 0 < l ∧ 0 < m ∧
      ∀ p q : E, ⟪p, q⟫_ℝ = k * (⟪p, a⟫_ℝ * ⟪q, a⟫_ℝ) + l * (⟪p, b⟫_ℝ * ⟪q, b⟫_ℝ) + m * (⟪p, c⟫_ℝ * ⟪q, c⟫_ℝ) := by
  have na := norm_pos_iff.2 ha
  have nb := norm_pos_iff.2 hb
  have nc := norm_pos_iff.2 hc
  refine ⟨(‖a‖⁻¹) ^ 2, (‖b‖⁻¹) ^ 2, (‖c‖⁻¹) ^ 2, by positivity, by positivity, by positivity, fun p q => ?_⟩
  have h := SevenApart.expand (a := ‖a‖⁻¹ • a) (b := ‖b‖⁻¹ • b) (c := ‖c‖⁻¹ • c) (norm_smul_inv_norm (𝕜 := ℝ) ha)
    (norm_smul_inv_norm (𝕜 := ℝ) hb) (norm_smul_inv_norm (𝕜 := ℝ) hc) (by simp [real_inner_smul_left, real_inner_smul_right, hab])
    (by simp [real_inner_smul_left, real_inner_smul_right, hac]) (by simp [real_inner_smul_left, real_inner_smul_right, hbc]) p
  have e := congrArg (fun z => ⟪z, q⟫_ℝ) h
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right] at e
  rw [e, real_inner_comm q a, real_inner_comm q b, real_inner_comm q c]; ring

theorem neg_mul_iff {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) : s * t < 0 ↔ (decide (s < 0) ^^ decide (t < 0)) = true := by
  rcases lt_or_gt_of_ne hs with h | h <;> rcases lt_or_gt_of_ne ht with h' | h'
  · simp [h, h', (mul_pos_of_neg_of_neg h h').le]
  · simp [h, h'.le, mul_neg_of_neg_of_pos h h']
  · simp [h.le, h', mul_neg_of_pos_of_neg h h']
  · simp [not_lt.2 h.le, not_lt.2 h'.le, not_lt.2 (mul_pos h h').le]

/-- **Real rays have signs that fit**: the refutation by signs is correct. -/
theorem signsFit {W : Type} {x : W → E} (h0 : ∀ v, x v ≠ 0) : SignsFit (orthGraph x) := by
  refine ⟨fun p q => decide (⟪x p, x q⟫_ℝ < 0), fun p q => by simp only [real_inner_comm], ?_⟩
  intro a b c p q hab hac hbc pa pb pc qa qb qc hpq hc
  obtain ⟨k, l, m, hk, hl, hm, H⟩ := expand_base (h0 a) (h0 b) (h0 c) hab.2 hac.2 hbc.2
  have H := H (x p) (x q)
  have zero : ∀ z, Zero (orthGraph x) p q z → ⟪x p, x z⟫_ℝ * ⟪x q, x z⟫_ℝ = 0 := fun z h => by
    rcases h with h | h
    · rw [h.2, zero_mul]
    · rw [h.2, mul_zero]
  have nz : ∀ z, p ≠ z → q ≠ z → ¬Zero (orthGraph x) p q z → ⟪x p, x z⟫_ℝ ≠ 0 ∧ ⟪x q, x z⟫_ℝ ≠ 0 := fun z h1 h2 h =>
    ⟨fun e => h (Or.inl ⟨h1, e⟩), fun e => h (Or.inr ⟨h2, e⟩)⟩
  rw [zero c hc, mul_zero, add_zero] at H
  refine ⟨fun hb => ⟨fun o => ?_, fun o => ?_⟩, fun na nb o => ?_⟩
  · by_contra na
    obtain ⟨h1, h2⟩ := nz a pa qa na
    rw [zero b hb, mul_zero, add_zero, o.2] at H
    exact mul_ne_zero hk.ne' (mul_ne_zero h1 h2) H.symm
  · have o' : ⟪x p, x q⟫_ℝ ≠ 0 := fun e => o ⟨hpq, e⟩
    rw [zero b hb, mul_zero, add_zero] at H
    have na : ¬Zero (orthGraph x) p q a := fun h => o' (by rw [H, zero a h, mul_zero])
    obtain ⟨h1, h2⟩ := nz a pa qa na
    refine ⟨na, Bool.eq_iff_iff.2 ((neg_mul_iff h1 h2).symm.trans ?_)⟩
    rw [decide_eq_true_iff, H]
    exact ⟨fun h => mul_neg_of_pos_of_neg hk h, fun h => by by_contra h'; exact absurd h (not_lt.2 (mul_nonneg hk.le (not_lt.1 h')))⟩
  · obtain ⟨h1, h2⟩ := nz a pa qa na
    obtain ⟨h3, h4⟩ := nz b pb qb nb
    rw [o.2] at H
    intro e
    have e := Bool.eq_iff_iff.1 e
    rw [← neg_mul_iff h1 h2, ← neg_mul_iff h3 h4] at e
    rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with h | h
    · have := e.1 h; nlinarith [mul_pos hk (neg_pos.2 h), mul_pos hl (neg_pos.2 this)]
    · have : 0 < ⟪x p, x b⟫_ℝ * ⟪x q, x b⟫_ℝ := lt_of_le_of_ne (not_lt.1 fun h' => absurd (e.2 h') (not_lt.2 h.le)) (mul_ne_zero h3 h4).symm
      nlinarith [mul_pos hk h, mul_pos hl this]

end EightPairs
