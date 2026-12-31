import FourAngles.Angle

/-! # `μ` is sharp (057zzq, section 4) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace FourAngles

theorem in3 (a b c a' b' c' : ℝ) : ⟪(!₂[a, b, c] : E), !₂[a', b', c']⟫_ℝ = a * a' + b * b' + c * c' := by
  rw [inner_eq]; simp

theorem ne3 {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : (!₂[a, b, c] : E) ≠ 0 := fun e => by
  have h0 := congrArg (fun v : E => v 0) e; have h1 := congrArg (fun v : E => v 1) e; have h2 := congrArg (fun v : E => v 2) e
  simp at h0 h1 h2
  tauto

theorem Different.nz {u v : E} (hv : v ≠ 0) (h : Different u v) : Different (nz u) (nz v) := fun r e => by
  have n : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine h (‖v‖ * r * ‖u‖⁻¹) ?_
  have := congrArg (fun w => ‖v‖ • w) e
  simp only [ThreeSquares.nz, smul_smul, mul_inv_cancel₀ n, one_smul] at this
  exact this.trans (by rw [mul_assoc])

theorem diff3 {a b c a' b' c' : ℝ} (h : ∀ r, a' = r * a → b' = r * b → c' = r * c → False) : Different (!₂[a, b, c] : E) !₂[a', b', c'] :=
  fun r e => h r (by simpa using congrArg (fun v : E => v 0) e) (by simpa using congrArg (fun v : E => v 1) e)
    (by simpa using congrArg (fun v : E => v 2) e)

/-- A lower bound for an overlap, without roots. -/
theorem overlap_gt {u v : E} {k c : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (k0 : 0 ≤ k) (c0 : 0 < c) (hc : c ≤ ⟪u, v⟫_ℝ)
    (h : k ^ 2 * (⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ) < c ^ 2) : k < |⟪nz u, nz v⟫_ℝ| := by
  have n1 := norm_pos_iff.2 hu; have n2 := norm_pos_iff.2 hv
  rw [inner_nz]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have : k * (‖u‖ * ‖v‖) < c := by
    refine lt_of_pow_lt_pow_left₀ 2 c0.le ?_
    calc _ = k ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by ring
      _ < _ := h
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  rw [← mul_assoc, ← mul_inv, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
  linarith

/-- **`μ` is sharp as a supremum**: for every `k < μ` there are two such bases and four different unit rays all of whose overlaps exceed
`k`. -/
theorem sharp {m k : ℝ} (hm : IsMu m) (hk : k < m) : ∃ (p q s t : E) (f g : Fin 3 → E), TwoBases p q s t f g ∧
    (‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ‖s‖ = 1 ∧ ‖t‖ = 1) ∧
    (Different p q ∧ Different p s ∧ Different p t ∧ Different q s ∧ Different q t ∧ Different s t) ∧
    k < |⟪p, q⟫_ℝ| ∧ k < |⟪p, s⟫_ℝ| ∧ k < |⟪p, t⟫_ℝ| ∧ k < |⟪q, s⟫_ℝ| ∧ k < |⟪q, t⟫_ℝ| ∧ k < |⟪s, t⟫_ℝ| := by
  wlog k0 : 0 ≤ k generalizing k
  · obtain ⟨p, q, s, t, f, g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := this hm.1 le_rfl
    have : k ≤ 0 := (not_le.1 k0).le
    exact ⟨p, q, s, t, f, g, h1, h2, h3, this.trans_lt h4, this.trans_lt h5, this.trans_lt h6, this.trans_lt h7, this.trans_lt h8,
      this.trans_lt h9⟩
  have m0 := hm.1
  obtain ⟨l, r, la, lb, ra, rb, hr, -, k1, -, k3⟩ := exists_lambda hm
  obtain ⟨L, L0, hL⟩ : ∃ L : ℝ, 0 < L ∧ L ^ 2 = 2 * l - 1 := ⟨√(2 * l - 1), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  have hl : l = (L ^ 2 + 1) / 2 := by linarith
  have L1 : L ^ 2 < 1 := by linarith
  subst hl
  obtain rfl : r = 3 * L ^ 2 := by rw [hr]; ring
  have a1 : (2 + L ^ 2) * m * (3 * L ^ 2) = 1 := by linear_combination k1
  have a2 : 1 + L ^ 2 + L ^ 4 = (2 + L ^ 2) * (3 * L ^ 2) ^ 2 := by
    refine mul_right_cancel₀ (b := (2 + L ^ 2) * m ^ 2) (by positivity) ?_
    linear_combination k3 - ((2 + L ^ 2) * m * (3 * L ^ 2) + 1) * a1
  have hk2 : k ^ 2 < m ^ 2 := pow_lt_pow_left₀ hk k0 two_ne_zero
  -- the perturbation
  have c1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), k ^ 2 * ((2 + L ^ 2 + 2 * ε + ε ^ 2) * (1 + L ^ 2 + L ^ 4)) < 1 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
    have : (2 + L ^ 2 + 2 * 0 + 0 ^ 2) * (1 + L ^ 2 + L ^ 4) * m ^ 2 = 1 := by
      linear_combination (2 + L ^ 2) * m ^ 2 * a2 + ((2 + L ^ 2) * m * (3 * L ^ 2) + 1) * a1
    have h := mul_lt_mul_of_pos_left hk2 (show 0 < (2 + L ^ 2 + 2 * 0 + 0 ^ 2) * (1 + L ^ 2 + L ^ 4) by positivity)
    rw [this, mul_comm] at h; exact h
  have c2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), k ^ 2 * ((2 + L ^ 2 + 2 * ε + ε ^ 2) * (2 + L ^ 2 + 2 * ε + ε ^ 2)) <
      (2 + L ^ 2 + 2 * ε) ^ 2 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    have : k ^ 2 < 1 := by have := hm.bounds; nlinarith
    have := mul_lt_mul_of_pos_right this (show 0 < (2 + L ^ 2) ^ 2 by positivity)
    linarith
  obtain ⟨ε, ⟨c1, c2⟩, e0⟩ := ((c1.and c2).and self_mem_nhdsWithin).exists
  have e0 : 0 < ε := e0
  have Ln := L0.ne'
  have pn : (!₂[1 + ε, 1, -L] : E) ≠ 0 := ne3 (by simp)
  have sn : (!₂[1, 1 + ε, -L] : E) ≠ 0 := ne3 (by simp)
  have qn : (!₂[1, L ^ 2, L] : E) ≠ 0 := ne3 (by simp)
  have tn : (!₂[L ^ 2, 1, L] : E) ≠ 0 := ne3 (by simp)
  have T : TwoBases !₂[1 + ε, 1, -L] !₂[1, L ^ 2, L] !₂[1, 1 + ε, -L] !₂[L ^ 2, 1, L]
      ![!₂[1, 0, 0], !₂[0, L, 1], !₂[0, 1, -L]] ![!₂[0, 1, 0], !₂[L, 0, 1], !₂[1, 0, -L]] := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> exact ne3 (by simp)
    · fin_cases i <;> exact ne3 (by simp)
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact (in3 _ _ _ _ _ _).trans (by ring)
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact (in3 _ _ _ _ _ _).trans (by ring)
    all_goals exact (in3 _ _ _ _ _ _).trans (by ring)
  have T' := T.scale (‖(!₂[1 + ε, 1, -L] : E)‖⁻¹) (‖(!₂[1, L ^ 2, L] : E)‖⁻¹) (‖(!₂[1, 1 + ε, -L] : E)‖⁻¹) (‖(!₂[L ^ 2, 1, L] : E)‖⁻¹)
  have pos : 0 < L ^ 2 := by positivity
  refine ⟨_, _, _, _, _, _, T', ⟨norm_nz pn, norm_nz qn, norm_nz sn, norm_nz tn⟩, ⟨Different.nz qn (diff3 ?_), Different.nz sn (diff3 ?_),
    Different.nz tn (diff3 ?_), Different.nz sn (diff3 ?_), Different.nz tn (diff3 ?_), Different.nz tn (diff3 ?_)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h1 h2 h3
    have : r = -1 := mul_right_cancel₀ Ln (by linarith)
    subst this; linarith
  · intro r h1 h2 h3
    have : r = 1 := mul_right_cancel₀ Ln (by linarith)
    subst this; linarith
  · intro r h1 h2 h3
    have : r = -1 := mul_right_cancel₀ Ln (by linarith)
    subst this; linarith
  · intro r h1 h2 h3
    have : r = -1 := mul_right_cancel₀ Ln (by linarith)
    subst this; linarith
  · intro r h1 h2 h3
    have : r = 1 := mul_right_cancel₀ Ln (by linarith)
    subst this; linarith
  · intro r h1 h2 h3
    have : r = -1 := mul_right_cancel₀ Ln (by linarith)
    subst this; linarith
  · refine overlap_gt pn qn k0 one_pos ?_ ?_ <;> simp only [in3]
    · linarith
    · linarith
  · refine overlap_gt pn sn k0 (show 0 < 2 + L ^ 2 + 2 * ε by positivity) ?_ ?_ <;> simp only [in3]
    · linarith
    · linarith
  · refine overlap_gt pn tn k0 one_pos ?_ ?_ <;> simp only [in3]
    · nlinarith [mul_pos pos e0]
    · linarith
  · refine overlap_gt qn sn k0 one_pos ?_ ?_ <;> simp only [in3]
    · nlinarith [mul_pos pos e0]
    · linarith
  · refine overlap_gt qn tn k0 (show 0 < 3 * L ^ 2 by positivity) ?_ ?_ <;> simp only [in3]
    · linarith
    · have h1 : (1 + L ^ 2 + L ^ 4) * m = 3 * L ^ 2 := by linear_combination m * a2 + 3 * L ^ 2 * a1
      have h2 : k * (1 + L ^ 2 + L ^ 4) < 3 * L ^ 2 := by
        rw [← h1, mul_comm]; exact mul_lt_mul_of_pos_left hk (by positivity)
      have := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
      linarith
  · refine overlap_gt sn tn k0 one_pos ?_ ?_ <;> simp only [in3]
    · linarith
    · linarith

end FourAngles
