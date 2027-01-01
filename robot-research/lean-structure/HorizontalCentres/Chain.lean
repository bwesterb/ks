import HorizontalCentres.Turns

/-! # Chains of projections between `k` lines (091r, section 1) -/

open Real
open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases

namespace HorizontalCentres

/-- The unit vector at the angle `θ` in the frame `e, m`. -/
noncomputable def dir (e m : E) (θ : ℝ) : E := cos θ • e + sin θ • m

/-- **What a slope in the closure of the root `ρ₀ e` satisfies** (`ρ₀ = |r|`): either it is so short that it conflicts with nothing on the root line, or it is at the angle
`θ` on one side of the root, a record angle `Θ` with `θ ≤ Θ < π` was reached with the lines of `A` at different angles in `(0, Θ]`, and its length is at most `|r| cos(Θ/n)ⁿ`, `n = |A|`. -/
def Inv {k : ℕ} (W : Fin k → E) (e m : E) (ρ₀ : ℝ) (v : E) : Prop :=
  ‖v‖ * ρ₀ < 1 ∨ ∃ (σ θ Θ ρ : ℝ) (A : Finset (Fin k)), (σ = 1 ∨ σ = -1) ∧ 0 ≤ θ ∧ θ ≤ Θ ∧ Θ < π ∧ Θ ≤ A.card * (π / 2) ∧ 0 ≤ ρ ∧ ρ ≤ ρ₀ * q A.card Θ ∧
    v = ρ • dir e (σ • m) θ ∧ ∀ i ∈ A, ∃ ψ η : ℝ, 0 < ψ ∧ ψ ≤ Θ ∧ W i = η • dir e (σ • m) ψ

variable {e m : E}

theorem dir_inner (ne : ‖e‖ = 1) (nm : ‖m‖ = 1) (o : ⟪e, m⟫_ℝ = 0) (α β : ℝ) : ⟪dir e m α, dir e m β⟫_ℝ = cos (α - β) := by
  unfold dir
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_self_one ne, inner_self_one nm, o, sy o]
  rw [cos_sub]; ring

theorem dir_norm (ne : ‖e‖ = 1) (nm : ‖m‖ = 1) (o : ⟪e, m⟫_ℝ = 0) (α : ℝ) : ‖dir e m α‖ = 1 :=
  norm_one_of (by rw [dir_inner ne nm o, sub_self, cos_zero])

theorem dir_neg (θ : ℝ) : dir e (-m) θ = dir e m (-θ) := by unfold dir; rw [cos_neg, sin_neg, smul_neg, neg_smul]

/-- A unit vector of the plane, up to sign, at most a right angle away from the angle `θ`. -/
theorem exists_turn {W : E} (ne : ‖e‖ = 1) (nm : ‖m‖ = 1) (o : ⟪e, m⟫_ℝ = 0) (nW : ‖W‖ = 1) (hW : W = ⟪e, W⟫_ℝ • e + ⟪m, W⟫_ℝ • m) (θ : ℝ) :
    ∃ τ η : ℝ, -(π / 2) ≤ τ ∧ τ ≤ π / 2 ∧ (η = 1 ∨ η = -1) ∧ W = η • dir e m (θ + τ) := by
  have main : ∀ {W : E}, ‖W‖ = 1 → W = ⟪e, W⟫_ℝ • e + ⟪m, W⟫_ℝ • m → 0 ≤ cos θ * ⟪e, W⟫_ℝ + sin θ * ⟪m, W⟫_ℝ → ∃ τ, -(π / 2) ≤ τ ∧ τ ≤ π / 2 ∧ W = dir e m (θ + τ) := by
    intro W nW hW pos
    have n1 : ⟪e, W⟫_ℝ ^ 2 + ⟪m, W⟫_ℝ ^ 2 = 1 := by
      have := inner_self_one nW
      nth_rw 1 [hW] at this
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at this; linarith
    have sc := sin_sq_add_cos_sq θ
    set a := ⟪e, W⟫_ℝ; set b := ⟪m, W⟫_ℝ
    have s1 : (cos θ * a + sin θ * b) ^ 2 + (cos θ * b - sin θ * a) ^ 2 = 1 := by linear_combination (a ^ 2 + b ^ 2) * sc + n1
    have hs : sin (arcsin (cos θ * b - sin θ * a)) = cos θ * b - sin θ * a := sin_arcsin (by nlinarith) (by nlinarith)
    have hc : cos (arcsin (cos θ * b - sin θ * a)) = cos θ * a + sin θ * b := by
      rw [cos_arcsin, show 1 - (cos θ * b - sin θ * a) ^ 2 = (cos θ * a + sin θ * b) ^ 2 by linarith, sqrt_sq pos]
    refine ⟨arcsin (cos θ * b - sin θ * a), neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _, ?_⟩
    rw [hW]; unfold dir
    rw [cos_add, sin_add, hs, hc]
    congr 2
    · linear_combination -a * sc
    · linear_combination -b * sc
  rcases le_total 0 (cos θ * ⟪e, W⟫_ℝ + sin θ * ⟪m, W⟫_ℝ) with h | h
  · obtain ⟨τ, a, b, c⟩ := main nW hW h
    exact ⟨τ, 1, a, b, Or.inl rfl, by rw [one_smul]; exact c⟩
  · obtain ⟨τ, a, b, c⟩ := main (W := -W) (by rw [norm_neg, nW]) (by rw [inner_neg_right, inner_neg_right, neg_smul, neg_smul, ← neg_add, ← hW]) (by rw [inner_neg_right, inner_neg_right]; linarith)
    exact ⟨τ, -1, a, b, Or.inr rfl, by rw [← c, neg_smul, one_smul, neg_neg]⟩

/-- **The step**: the projection to one of the lines. -/
theorem Inv.step {k : ℕ} {W : Fin k → E} {ρ₀ : ℝ} (ne : ‖e‖ = 1) (nm : ‖m‖ = 1) (o : ⟪e, m⟫_ℝ = 0) (r0 : 0 ≤ ρ₀) (H : ρ₀ ^ 2 * q (k + 1) π < 1)
    (nW : ∀ i, ‖W i‖ = 1) (hW : ∀ i, W i = ⟪e, W i⟫_ℝ • e + ⟪m, W i⟫_ℝ • m) {v : E} (h : Inv W e m ρ₀ v) (i : Fin k) : Inv W e m ρ₀ (⟪W i, v⟫_ℝ • W i) := by
  have pp := pi_pos
  rcases h with h | ⟨σ, θ, Θ, ρ, A, hσ, θ0, θΘ, Θπ, ΘA, ρ1, ρ2, rfl, hA⟩
  · left
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ r0) h
    rw [norm_smul, nW, mul_one]
    have := norm_inner_le_norm (𝕜 := ℝ) (W i) v
    rwa [nW, one_mul] at this
  have nm' : ‖σ • m‖ = 1 := by rw [norm_smul, nm, mul_one]; rcases hσ with rfl | rfl <;> simp
  have o' : ⟪e, σ • m⟫_ℝ = 0 := by rw [real_inner_smul_right, o, mul_zero]
  have σ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hW' : W i = ⟪e, W i⟫_ℝ • e + ⟪σ • m, W i⟫_ℝ • (σ • m) := by rw [real_inner_smul_left, smul_smul, mul_right_comm, σ2, one_mul]; exact hW i
  obtain ⟨τ, η, τ0, τ1, hη, e1⟩ := exists_turn ne nm' o' (nW i) hW' θ
  have η2 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have pr : ⟪W i, ρ • dir e (σ • m) θ⟫_ℝ • W i = (ρ * cos τ) • dir e (σ • m) (θ + τ) := by
    rw [e1, real_inner_smul_left, real_inner_smul_right, dir_inner ne nm' o', smul_smul, add_sub_cancel_left]
    congr 1; linear_combination ρ * cos τ * η2
  have cτ : 0 ≤ cos τ := cos_nonneg_of_mem_Icc ⟨τ0, τ1⟩
  have Θ0 : 0 ≤ Θ := θ0.trans θΘ
  obtain ⟨q0, q1⟩ := q_le_one Θ0 ΘA
  have ρρ : ρ ≤ ρ₀ := ρ2.trans (mul_le_of_le_one_right r0 q1)
  rw [pr]
  -- a new record
  have record : ∀ {t : ℝ}, 0 ≤ t → t ≤ τ → ρ * cos τ ≤ ρ₀ * q (A.card + 1) (Θ + t) := by
    intro t t0 tτ
    have c : cos τ ≤ cos t := cos_le_cos_of_nonneg_of_le_pi t0 (by linarith) tτ
    calc ρ * cos τ ≤ (ρ₀ * q A.card Θ) * cos t := mul_le_mul ρ2 c cτ (mul_nonneg r0 q0)
      _ = ρ₀ * (q A.card Θ * cos t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (turn Θ0 ΘA t0 (by linarith)) r0
  rcases lt_or_ge (θ + τ) 0 with h1 | h1
  · -- to the other side of the root
    right
    refine ⟨-σ, -(θ + τ), -(θ + τ), ρ * cos τ, {i}, by rcases hσ with rfl | rfl <;> simp, by linarith, le_rfl, by linarith, by rw [Finset.card_singleton]; push_cast; linarith, mul_nonneg ρ1 cτ, ?_, ?_, ?_⟩
    · rw [Finset.card_singleton]
      have : q 1 (-(θ + τ)) = cos (-(θ + τ)) := by simp [q]
      rw [this]
      have c : cos τ ≤ cos (-(θ + τ)) := by
        rw [← cos_neg τ]; exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      exact mul_le_mul ρρ c cτ r0
    · rw [neg_smul, dir_neg, neg_neg]
    · intro j hj
      rw [Finset.mem_singleton] at hj; subst hj
      exact ⟨_, η, by linarith, le_rfl, by rw [neg_smul, dir_neg, neg_neg]; exact e1⟩
  rcases le_or_gt (θ + τ) Θ with h2 | h2
  · right
    exact ⟨σ, θ + τ, Θ, ρ * cos τ, A, hσ, h1, h2, Θπ, ΘA, mul_nonneg ρ1 cτ, (mul_le_of_le_one_right ρ1 (cos_le_one _)).trans ρ2, rfl, hA⟩
  rcases lt_or_ge (θ + τ) π with h3 | h3
  · -- a new record on the same side
    right
    have new : i ∉ A := fun hi => by
      obtain ⟨ψ, η', p1, p2, e2⟩ := hA i hi
      have s : ∀ α : ℝ, ⟪dir e (σ • m) (θ + τ + π / 2), dir e (σ • m) α⟫_ℝ = -sin (θ + τ - α) := fun α => by
        rw [dir_inner ne nm' o', show θ + τ + π / 2 - α = θ + τ - α + π / 2 by ring, cos_add_pi_div_two]
      have a1 : ⟪dir e (σ • m) (θ + τ + π / 2), W i⟫_ℝ = 0 := by rw [e1, real_inner_smul_right, s, sub_self, sin_zero, neg_zero, mul_zero]
      rw [e2, real_inner_smul_right, s] at a1
      have sp := sin_pos_of_pos_of_lt_pi (x := θ + τ - ψ) (by linarith) (by linarith)
      have : η' = 0 := (mul_eq_zero.1 a1).resolve_right (neg_ne_zero.2 sp.ne')
      have := nW i; rw [e2, ‹η' = 0›, zero_smul, norm_zero] at this; exact zero_ne_one this
    have rc := record (t := θ + τ - Θ) (by linarith) (by linarith)
    rw [add_sub_cancel] at rc
    refine ⟨σ, θ + τ, θ + τ, ρ * cos τ, insert i A, hσ, h1, le_rfl, h3, ?_, mul_nonneg ρ1 cτ, by rw [Finset.card_insert_of_notMem new]; exact rc, rfl, ?_⟩
    · rw [Finset.card_insert_of_notMem new]; push_cast; linarith
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨_, η, by linarith, le_rfl, e1⟩
      · obtain ⟨ψ, η', p1, p2, e2⟩ := hA j hj; exact ⟨ψ, η', p1, by linarith, e2⟩
  · -- past the opposite of the root
    left
    have rc := record (t := π - Θ) (by linarith) (by linarith)
    rw [add_sub_cancel] at rc
    have c := Finset.card_le_univ A
    rw [Fintype.card_fin] at c
    have mono := q_mono (n := A.card + 1) (m := k + 1) (by omega) pp.le (by push_cast; linarith)
    rw [norm_smul, dir_norm ne nm' o', mul_one, norm_of_nonneg (mul_nonneg ρ1 cτ)]
    calc ρ * cos τ * ρ₀ ≤ ρ₀ * q (k + 1) π * ρ₀ := mul_le_mul_of_nonneg_right (rc.trans (mul_le_mul_of_nonneg_left mono r0)) r0
      _ = ρ₀ ^ 2 * q (k + 1) π := by ring
      _ < 1 := H

/-- **No conflict with the root**: no slope of the closure has product -1 with the root. -/
theorem Inv.no_conflict {k : ℕ} {W : Fin k → E} {ρ₀ : ℝ} (ne : ‖e‖ = 1) (nm : ‖m‖ = 1) (o : ⟪e, m⟫_ℝ = 0) (r0 : 0 ≤ ρ₀) (H : ρ₀ ^ 2 * q (k + 1) π < 1)
    {v : E} (h : Inv W e m ρ₀ v) : ⟪v, ρ₀ • e⟫_ℝ ≠ -1 := by
  have pp := pi_pos
  intro z
  rw [real_inner_smul_right] at z
  rcases h with h | ⟨σ, θ, Θ, ρ, A, hσ, θ0, θΘ, Θπ, ΘA, ρ1, ρ2, rfl, -⟩
  · have := (abs_le.1 (abs_real_inner_le_norm v e)).1
    rw [ne, mul_one] at this
    nlinarith
  have e0 : ⟪dir e (σ • m) θ, e⟫_ℝ = cos θ := by
    unfold dir
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_one ne, real_inner_smul_left, sy o]; ring
  rw [real_inner_smul_left, e0] at z
  have Θ0 : 0 ≤ Θ := θ0.trans θΘ
  obtain ⟨q0, q1⟩ := q_le_one Θ0 ΘA
  have neg : cos θ < 0 := by
    by_contra n; have := mul_nonneg r0 (mul_nonneg ρ1 (not_lt.1 n)); linarith
  have th : π / 2 < θ := by
    by_contra n; have := cos_nonneg_of_mem_Icc (x := θ) ⟨by linarith, not_lt.1 n⟩; linarith
  have c : -cos θ ≤ cos (π - Θ) := by
    rw [← cos_pi_sub]; exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have t := turn Θ0 ΘA (t := π - Θ) (by linarith) (by linarith)
  rw [add_sub_cancel] at t
  have cc := Finset.card_le_univ A
  rw [Fintype.card_fin] at cc
  have mono := q_mono (n := A.card + 1) (m := k + 1) (by omega) pp.le (by push_cast; linarith)
  have : ρ * -cos θ ≤ ρ₀ * q (k + 1) π := by
    calc ρ * -cos θ ≤ (ρ₀ * q A.card Θ) * cos (π - Θ) := mul_le_mul ρ2 c (by linarith) (mul_nonneg r0 q0)
      _ = ρ₀ * (q A.card Θ * cos (π - Θ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (t.trans mono) r0
  have := mul_le_mul_of_nonneg_left this r0
  nlinarith

end HorizontalCentres
