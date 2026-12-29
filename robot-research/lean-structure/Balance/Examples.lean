import Balance.Cert

/-! Controls: the hypotheses can be met, and the statements fail without the key hypothesis. -/

open scoped InnerProductSpace

namespace Balance

open TriangleRules

/-! ### 1. The negative triple -/

/-- The four space diagonals of the cube. -/
def diag4 : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![-1, 1, 1]]

/-- The hypotheses of `negative_triple` can be met: the four space diagonals with weights 3/4. -/
theorem negative_triple_hyp : ∃ (v : Fin 4 → E) (w : Fin 4 → ℝ), (∀ i, ‖v i‖ = 1) ∧
    (∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≠ 0) ∧ (∀ i, 0 < w i) ∧
    ∑ i, w i • Matrix.vecMulVec (v i).ofLp (v i).ofLp = 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : (√3)⁻¹ * (√3)⁻¹ = 1 / 3 := by rw [← mul_inv, h3]; norm_num
  refine ⟨fun i => (√3)⁻¹ • toE (diag4 i), fun _ => 3 / 4, fun i => ?_, fun i j hij => ?_,
    fun _ => by norm_num, ?_⟩
  · have : ⟪(√3)⁻¹ • toE (diag4 i), (√3)⁻¹ • toE (diag4 i)⟫_ℝ = 1 := by
      have e : idot (diag4 i) (diag4 i) = 3 := by revert i; decide
      rw [real_inner_smul_left, real_inner_smul_right, inner_toE, e, ← mul_assoc, h3']; norm_num
    rw [real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · have e : idot (diag4 i) (diag4 j) ≠ 0 := by revert i j; decide
    rw [real_inner_smul_left, real_inner_smul_right, inner_toE, ← mul_assoc, h3']
    exact mul_ne_zero (by norm_num) (by exact_mod_cast e)
  · ext a b
    rw [Matrix.sum_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.vecMulVec_apply, toE, diag4, h3'] <;> norm_num

/-- `negative_triple` is false when orthogonal vectors are allowed: a base with weights 1. -/
theorem negative_triple_needs_orth : ∃ (v : Fin 3 → E) (w : Fin 3 → ℝ), (∀ i, ‖v i‖ = 1) ∧
    (∀ i, 0 < w i) ∧ ∑ i, w i • Matrix.vecMulVec (v i).ofLp (v i).ofLp = 1 ∧
    ¬∃ i j k, ⟪v i, v j⟫_ℝ * ⟪v i, v k⟫_ℝ * ⟪v j, v k⟫_ℝ < 0 := by
  refine ⟨fun i => EuclideanSpace.single i 1, fun _ => 1, fun i => by simp, fun _ => one_pos, ?_, ?_⟩
  · ext a b
    rw [Matrix.sum_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [Matrix.vecMulVec_apply]
  · rintro ⟨i, j, k, h⟩
    refine absurd h (not_lt.2 ?_)
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [inner3]

/-- `negative_triple` is false without `∑ w v vᵀ = I`: one vector. -/
theorem negative_triple_needs_sum : ∃ (v : Fin 1 → E) (w : Fin 1 → ℝ), (∀ i, ‖v i‖ = 1) ∧
    (∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≠ 0) ∧ (∀ i, 0 < w i) ∧
    ¬∃ i j k, ⟪v i, v j⟫_ℝ * ⟪v i, v k⟫_ℝ * ⟪v j, v k⟫_ℝ < 0 := by
  refine ⟨fun _ => EuclideanSpace.single 0 1, fun _ => 1, fun i => by simp,
    fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => one_pos, ?_⟩
  rintro ⟨i, j, k, h⟩
  exact absurd h (not_lt.2 (by simp))

/-! ### 2. The base -/

/-- `base_on_negative_triple` is false for some triples with a positive product: `(5,1,0)`,
`(5,0,1)`, `(5,1,1)`, three rays close together, no two parallel. -/
theorem base_needs_negative : ∃ p q r : E, 0 < ⟪p, q⟫_ℝ * ⟪p, r⟫_ℝ * ⟪q, r⟫_ℝ ∧
    IsRays ![p, q, r] ∧
    ¬∃ b : Fin 3 → E, IsBase b ∧ ⟪b 0, p⟫_ℝ = 0 ∧ ⟪b 1, q⟫_ℝ = 0 ∧ ⟪b 2, r⟫_ℝ = 0 := by
  let R : Fin 3 → Fin 3 → ℤ := ![![5, 1, 0], ![5, 0, 1], ![5, 1, 1]]
  refine ⟨toE (R 0), toE (R 1), toE (R 2), ?_, ?_, ?_⟩
  · simp only [inner_toE]
    have h : 0 < idot (R 0) (R 1) * idot (R 0) (R 2) * idot (R 1) (R 2) := by decide
    exact_mod_cast h
  · have := isRays_toE (R := R) (by decide) (by decide)
    convert this using 1
    funext k; fin_cases k <;> rfl
  · rintro ⟨b, hb, h0, h1, h2⟩
    -- `cos² ≤ 1/25, 1/25, 2/25` between the first axis and the rays of the base; the sum is 1
    have hs := hb.parseval (EuclideanSpace.single 0 1)
    rw [Fin.sum_univ_three] at hs
    have n := fun k => real_inner_self_pos.2 (hb.ne_zero k)
    have e0 : ⟪b 0, EuclideanSpace.single 0 1⟫_ℝ ^ 2 / ⟪b 0, b 0⟫_ℝ ≤ 1 / 25 := by
      rw [div_le_iff₀ (n 0)]
      simp only [inner3] at h0 ⊢
      simp [toE, R] at h0 ⊢
      have e : b 0 1 = -5 * b 0 0 := by linarith
      rw [e]
      nlinarith [sq_nonneg (b 0 0), sq_nonneg (b 0 2)]
    have e1 : ⟪b 1, EuclideanSpace.single 0 1⟫_ℝ ^ 2 / ⟪b 1, b 1⟫_ℝ ≤ 1 / 25 := by
      rw [div_le_iff₀ (n 1)]
      simp only [inner3] at h1 ⊢
      simp [toE, R] at h1 ⊢
      have e : b 1 2 = -5 * b 1 0 := by linarith
      rw [e]
      nlinarith [sq_nonneg (b 1 0), sq_nonneg (b 1 1)]
    have e2 : ⟪b 2, EuclideanSpace.single 0 1⟫_ℝ ^ 2 / ⟪b 2, b 2⟫_ℝ ≤ 2 / 25 := by
      rw [div_le_iff₀ (n 2)]
      simp only [inner3] at h2 ⊢
      simp [toE, R] at h2 ⊢
      have e : b 2 2 = -5 * b 2 0 - b 2 1 := by linarith
      rw [e]
      nlinarith [sq_nonneg (b 2 0), sq_nonneg (5 * b 2 0 + 2 * b 2 1)]
    have : ⟪(EuclideanSpace.single 0 1 : E), EuclideanSpace.single 0 1⟫_ℝ = 1 := by simp
    linarith

/-! ### 3. Extension to a KS system

The hypotheses can be met by a set that has colourings: `rays33_isRays`, `one33_colouring`,
`balanced33`. -/

/-- `ks_of_balanced` is false without "balanced": no rays at all (one colouring, `N = 1`). -/
theorem ks_needs_balanced : ∃ x : Empty → E, IsRays x ∧
    ¬∃ (W : Type) (_ : Fintype W) (y : W → E), IsKS y ∧
      Fintype.card W ≤ Fintype.card Empty + 3 * Nat.card {c // Colouring x c} := by
  refine ⟨Empty.elim, ⟨fun v => v.elim, fun v => v.elim⟩, ?_⟩
  rintro ⟨W, _, y, hy, hW⟩
  have h1 : Nat.card {c // Colouring (Empty.elim : Empty → E) c} ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.2 inferInstance
  have hW3 : Fintype.card W ≤ 3 := by rw [Fintype.card_empty] at hW; omega
  -- at most three rays: put one ray of a base to 1
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := hy.uncolourable ∅ (by simp)
  classical
  have h3 : ({u, v, w} : Finset W).card = 3 := Finset.card_eq_three.2 ⟨u, v, w, huv, huw, hvw, rfl⟩
  obtain ⟨a, b, c, hab, hac, hbc, -, -, -, ha, hb, hc⟩ := hy.uncolourable {u} (by
    intro v hv w hw hvw; exact (hvw (hv.trans hw.symm)).elim)
  have h4 : ({u, a, b, c} : Finset W).card = 4 := by
    rw [Finset.card_insert_of_notMem]
    · rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => ha e.symm, fun e => hb e.symm, fun e => hc e.symm⟩
  have := Finset.card_le_univ ({u, a, b, c} : Finset W)
  omega

/-! ### 4. Flexible by counting -/

/-- `flexible_by_counting` is false for `m = 2n - 3`: a base, `n = 3`, `m = 3`.  Every motion of
it is a rotation. -/
theorem flexible_sharp : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card + 3 = 2 * Fintype.card (Fin 3) ∧
    ∃ x : Fin 3 → E, IsBase x ∧ ∀ d, IsMotion ⊤ x d → IsRotation x d := by
  refine ⟨by decide, fun i => EuclideanSpace.single i 1, ⟨fun k => ?_, fun k l hkl => ?_⟩, ?_⟩
  · intro e
    have : (EuclideanSpace.single k (1 : ℝ) : E) k = 0 := by rw [e]; rfl
    simp at this
  · rw [EuclideanSpace.inner_single_left]; simp [hkl]
  · rintro d ⟨h1, h2⟩
    have a0 := h1 0
    have a1 := h1 1
    have a2 := h1 2
    have b0 := h2 0 1 (by simp)
    have b1 := h2 0 2 (by simp)
    have b2 := h2 1 2 (by simp)
    simp [inner3] at a0 a1 a2 b0 b1 b2
    refine ⟨![d 1 2, d 2 0, d 0 1], fun v => ?_⟩
    funext i
    fin_cases v <;> fin_cases i <;> simp [cross_apply] <;> linarith

end Balance
