import TenDetermine.Statement
import SevenApart.Linked

/-! # The squared cosines of real rays fit -/

open scoped InnerProductSpace
open TriangleRules

namespace TenDetermine

/-- **Expansion of an inner product** of unit vectors in an orthonormal base. -/
theorem expand_inner {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0)
    (p q : E) : ⟪p, q⟫_ℝ = ⟪p, a⟫_ℝ * ⟪q, a⟫_ℝ + ⟪p, b⟫_ℝ * ⟪q, b⟫_ℝ + ⟪p, c⟫_ℝ * ⟪q, c⟫_ℝ := by
  have e := congrArg (fun z => ⟪z, q⟫_ℝ) (SevenApart.expand ha hb hc hab hac hbc p)
  simp only [inner_add_left, real_inner_smul_left] at e
  rw [e, real_inner_comm q a, real_inner_comm q b, real_inner_comm q c]

/-- Two vectors have a common perpendicular of length 1. -/
theorem third (b c : E) : ∃ d : E, ‖d‖ = 1 ∧ ⟪d, b⟫_ℝ = 0 ∧ ⟪d, c⟫_ℝ = 0 := by
  have hr : Module.finrank ℝ (Submodule.span ℝ ({b, c} : Set E)) < Module.finrank ℝ E := by
    have h1 := finrank_span_le_card (R := ℝ) ({b, c} : Set E)
    have h2 : ({b, c} : Set E).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]; exact Finset.card_le_two
    have h3 : Module.finrank ℝ E = 3 := by simp [E]
    omega
  obtain ⟨d, hd, d0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (Submodule.span ℝ ({b, c} : Set E))ᗮ) (fun h => by
    rw [Submodule.orthogonal_eq_bot_iff] at h
    rw [h, finrank_top] at hr
    exact lt_irrefl _ hr)
  rw [Submodule.mem_orthogonal'] at hd
  refine ⟨‖d‖⁻¹ • d, norm_smul_inv_norm (𝕜 := ℝ) d0, ?_, ?_⟩
  · rw [real_inner_smul_left, hd b (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_left, hd c (Submodule.subset_span (by simp)), mul_zero]

/-- **Real rays have squared cosines that fit**: the refutation by intervals is correct. -/
theorem cosinesFit {W : Type} {x : W → E} (h0 : ∀ v, x v ≠ 0) : CosinesFit (orthGraph x) := by
  let y : W → E := fun v => ‖x v‖⁻¹ • x v
  have n1 : ∀ v, ‖y v‖ = 1 := fun v => norm_smul_inv_norm (𝕜 := ℝ) (h0 v)
  have o : ∀ {a b}, (orthGraph x).Adj a b → ⟪y a, y b⟫_ℝ = 0 := fun {a b} h => by
    simp only [y, real_inner_smul_left, real_inner_smul_right, h.2, mul_zero]
  -- the squares of the coordinates in a base add up to 1
  have sum : ∀ {a b c : E}, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → ⟪a, b⟫_ℝ = 0 → ⟪a, c⟫_ℝ = 0 → ⟪b, c⟫_ℝ = 0 → ∀ u,
      ⟪y u, a⟫_ℝ ^ 2 + ⟪y u, b⟫_ℝ ^ 2 + ⟪y u, c⟫_ℝ ^ 2 = 1 := fun ha hb hc hab hac hbc u => by
    have := expand_inner ha hb hc hab hac hbc (y u) (y u)
    rw [real_inner_self_eq_norm_sq, n1] at this
    linarith
  refine ⟨fun a b => ⟪y a, y b⟫_ℝ ^ 2, fun a b => by simp only [real_inner_comm], fun a b => ⟨sq_nonneg _, ?_⟩, fun a b h => ?_,
    fun a b c u h1 h2 h3 => sum (n1 a) (n1 b) (n1 c) (o h1) (o h2) (o h3) u, fun a b u h => ?_, fun a b c d h1 h2 h3 _ _ => ?_⟩
  · have := abs_real_inner_le_norm (y a) (y b)
    rw [n1, n1, mul_one] at this
    exact (sq_le_one_iff_abs_le_one _).2 this
  · simp only [o h]; norm_num
  · obtain ⟨t, t1, t2, t3⟩ := third (y a) (y b)
    have := sum (n1 a) (n1 b) t1 (o h) (by rw [real_inner_comm]; exact t2) (by rw [real_inner_comm]; exact t3) u
    have := sq_nonneg ⟪y u, t⟫_ℝ
    simp only
    linarith
  · obtain ⟨t, t1, t2, t3⟩ := third (y b) (y c)
    have tb : ⟪y b, t⟫_ℝ = 0 := by rw [real_inner_comm]; exact t2
    have tc : ⟪y c, t⟫_ℝ = 0 := by rw [real_inner_comm]; exact t3
    have s1 := sum (n1 b) (n1 c) t1 (o h2) tb tc a
    have s2 := sum (n1 b) (n1 c) t1 (o h2) tb tc d
    have e := expand_inner (n1 b) (n1 c) t1 (o h2) tb tc (y a) (y d)
    rw [o h1] at s1 e
    rw [o h3.symm] at s2 e
    simp only
    rw [real_inner_comm (y d) (y b), e]
    have e1 : 1 - ⟪y a, y c⟫_ℝ ^ 2 = ⟪y a, t⟫_ℝ ^ 2 := by linarith
    have e2 : 1 - ⟪y d, y b⟫_ℝ ^ 2 = ⟪y d, t⟫_ℝ ^ 2 := by linarith
    rw [e1, e2]; ring

end TenDetermine
