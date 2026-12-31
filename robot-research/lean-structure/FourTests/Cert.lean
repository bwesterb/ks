import FourTests.Logs

/-! Section 2: the convex test and the certificates. -/

open Matrix

namespace FourTests

theorem quatForm_apply (S : M3) (q : Fin 4 → ℝ) : q ⬝ᵥ (quatForm S *ᵥ q) = ip S (rot q) := by
  simp [quatForm, ip, rot, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_three]; ring

theorem ip_single (T : Test) (W : M3) : ip (vecMulVec T.x (Pi.single T.label 1)) W = T.score W := by
  obtain ⟨x, i, t⟩ := T
  fin_cases i <;> simp [ip, Test.score, vecMulVec_apply, dotProduct, Fin.sum_univ_three, Pi.single_apply]

theorem dot_self (q : Fin 4 → ℝ) : q ⬝ᵥ q = len q := by simp [dotProduct, len, Fin.sum_univ_four]; ring

/-- `qᵀ H q = x · A(q) - t |q|²`. -/
theorem H_apply (T : Test) (q : Fin 4 → ℝ) : q ⬝ᵥ (T.H *ᵥ q) = T.score (rot q) - T.t * len q := by
  rw [Test.H, Matrix.sub_mulVec, dotProduct_sub, quatForm_apply, ip_single, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dot_self, smul_eq_mul]

theorem H_trace (T : Test) {Z : M4} (hZ : Zᵀ = Z) : (T.H * Z).trace = T.score (rotL Z) - T.t * Z.trace := by
  have s : ∀ i j, Z i j = Z j i := fun i j => congrFun (congrFun hZ j) i
  have key : (quatForm (vecMulVec T.x (Pi.single T.label 1)) * Z).trace = ip (vecMulVec T.x (Pi.single T.label 1)) (rotL Z) := by
    generalize vecMulVec T.x (Pi.single T.label 1) = S
    simp [quatForm, ip, rotL, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
    rw [s 1 0, s 2 0, s 2 1, s 3 0, s 3 1, s 3 2]; ring
  rw [Test.H, Matrix.sub_mul, Matrix.trace_sub, key, ip_single, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

theorem convexTest : ConvexTest := by
  intro ι T
  constructor
  · rintro ⟨W, hW, hp⟩
    obtain ⟨Z, hZ, tZ, rfl⟩ := (averages_iff W).1 hW
    exact ⟨Z, hZ, tZ, fun j => by rw [H_trace _ (by simpa using hZ.isHermitian.eq), tZ, mul_one]; exact sub_pos.2 (hp j)⟩
  · rintro ⟨Z, hZ, tZ, h⟩
    refine ⟨rotL Z, (averages_iff _).2 ⟨Z, hZ, tZ, rfl⟩, fun j => ?_⟩
    have := h j
    rw [H_trace _ (by simpa using hZ.isHermitian.eq), tZ, mul_one] at this; exact sub_pos.1 this

theorem quatForm_symm (S : M3) : (quatForm S)ᵀ = quatForm S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatForm]

theorem H_symm (T : Test) : T.Hᵀ = T.H := by rw [Test.H, Matrix.transpose_sub, quatForm_symm]; simp

variable {ι : Type} [Fintype ι]

theorem comb_apply (T : ι → Test) (p : ι → ℝ) (q : Fin 4 → ℝ) : q ⬝ᵥ ((-∑ j, p j • (T j).H) *ᵥ q) = -∑ j, p j * ((T j).score (rot q) - (T j).t * len q) := by
  rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.sum_mulVec, dotProduct_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_mulVec, dotProduct_smul, H_apply, smul_eq_mul]

theorem score_smul (T : Test) (a : ℝ) (W : M3) : T.score (a • W) = a * T.score W := by
  simp [Test.score, dotProduct, Fin.sum_univ_three, Matrix.col]; ring

/-- A certificate is a combination of the tests that no frame passes. -/
theorem certificate_iff (T : ι → Test) (p : ι → ℝ) :
    Certificate T p ↔ (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ ∀ R ∈ SO3, ∑ j, p j * (T j).score R ≤ ∑ j, p j * (T j).t := by
  have e : ∀ W l, ∑ j, p j * ((T j).score W - (T j).t * l) = ∑ j, p j * (T j).score W - l * ∑ j, p j * (T j).t := fun W l => by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  unfold Certificate
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h R hR => ?_, fun h => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := exists_quat hR
    have := h.dotProduct_mulVec_nonneg q
    rw [star_trivial, comb_apply, e, hq] at this; linarith
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun q => ?_
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg, Matrix.transpose_sum]
      simp [H_symm]
    · rw [star_trivial, comb_apply, e]
      by_cases hq : q = 0
      · subst hq; have : rot 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rot]
        have z : ∀ j, (T j).score 0 = 0 := fun j => by simpa using score_smul (T j) 0 0
        rw [this]; simp [z, len]
      · have := h _ (rot_div hq)
        simp only [score_smul] at this
        have hl := len_pos hq
        have e2 : ∑ j, p j * ((len q)⁻¹ * (T j).score (rot q)) = (len q)⁻¹ * ∑ j, p j * (T j).score (rot q) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [e2, inv_mul_le_iff₀ hl] at this; linarith

/-- The easy direction: a certificate excludes every average. -/
theorem certificate_excludes {T : ι → Test} {p : ι → ℝ} (h : Certificate T p) : ¬ ∃ W ∈ Averages, Passes T W := by
  rintro ⟨W, hW, hp⟩
  obtain ⟨h0, h1, h2⟩ := (certificate_iff T p).1 h
  have h3 : ∑ j, p j * (T j).score W ≤ ∑ j, p j * (T j).t := by
    have := (face (S := form T p) (a := ∑ j, p j * (T j).t) (A := Set.univ) convex_univ (fun R hR => ⟨by rw [ip_form]; exact h2 R hR, fun _ => trivial⟩) W hW).1
    rwa [ip_form] at this
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < p j := by
    by_contra hn; push Not at hn
    have := Finset.sum_nonpos hn; linarith
  exact absurd h3 (not_le.2 (Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hp j).le (h0 j)) ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hp j) hj⟩))

/-- The other direction: separation. -/
theorem exists_certificate {T : ι → Test} (h : ¬ ∃ W ∈ Averages, Passes T W) : ∃ p, Certificate T p := by
  classical
  let g : M3 → ι → ℝ := fun W j => (T j).score W - (T j).t
  have cO : Convex ℝ {v : ι → ℝ | ∀ j, 0 < v j} := by
    intro u hu v hv a b ha hb hab j
    have hu := hu j; have hv := hv j
    show 0 < a * u j + b * v j
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hv
    · have := mul_pos ha hu; have := mul_nonneg hb hv.le; linarith
  have oO : IsOpen {v : ι → ℝ | ∀ j, 0 < v j} := by
    simp only [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have cK : Convex ℝ (g '' Averages) := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ a b ha hb hab
    refine ⟨a • U + b • V, convex_convexHull ℝ _ hU hV ha hb hab, ?_⟩
    funext j; simp only [g, score_comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (T j).t * hab
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_open cO oO cK (by
    rw [Set.disjoint_left]; rintro _ hv ⟨W, hW, rfl⟩; exact h ⟨W, hW, fun j => sub_pos.1 (hv j)⟩)
  have fe : ∀ v, f v = ∑ j, v j * f (Pi.single j 1) := fun v => by
    conv_lhs => rw [pi_eq_sum_univ v, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]; congr 2; funext k; simp [Pi.single_apply, eq_comm]
  have hu : 0 ≤ u := by
    by_contra hn; push Not at hn
    have hd : 0 < |f 1| + 1 := by positivity
    have hs : 0 < -u / (|f 1| + 1) := div_pos (by linarith) hd
    have := h1 ((-u / (|f 1| + 1)) • 1) (fun j => by simpa using hs)
    rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, div_lt_iff₀ hd] at this
    have k := neg_abs_le (f 1)
    nlinarith
  have hf : ∀ j, f (Pi.single j 1) ≤ 0 := fun j => by
    by_contra hn; push Not at hn
    have hs : 0 ≤ (|u - f 1|) / f (Pi.single j 1) := by positivity
    have := h1 (((|u - f 1|) / f (Pi.single j 1)) • Pi.single j 1 + 1) (fun k => by
      by_cases e : k = j
      · subst e; simp; linarith
      · simp [e])
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne'] at this
    linarith [le_abs_self (u - f 1)]
  have hW : ∀ W ∈ Averages, 0 ≤ ∑ j, g W j * f (Pi.single j 1) := fun W hW => by rw [← fe]; exact hu.trans (h2 _ ⟨W, hW, rfl⟩)
  set P := ∑ j, -f (Pi.single j 1) with hP
  have hP0 : 0 < P := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => neg_nonneg.2 (hf j)) fun e => ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => neg_nonneg.2 (hf j))).1 e.symm
    have fz : ∀ v, f v = 0 := fun v => by rw [fe]; exact Finset.sum_eq_zero fun j hj => by rw [neg_eq_zero.1 (z j hj), mul_zero]
    have a := h1 1 (fun j => one_pos)
    have b := h2 _ ⟨1, subset_convexHull ℝ _ one_mem, rfl⟩
    rw [fz] at a b; linarith
  refine ⟨fun j => -f (Pi.single j 1) / P, (certificate_iff _ _).2 ⟨fun j => div_nonneg (neg_nonneg.2 (hf j)) hP0.le, ?_, fun R hR => ?_⟩⟩
  · rw [← Finset.sum_div]; exact div_self hP0.ne'
  · have := hW R (subset_convexHull ℝ _ hR)
    rw [← sub_nonpos, ← Finset.sum_sub_distrib]
    have e : ∑ j, (-f (Pi.single j 1) / P * (T j).score R - -f (Pi.single j 1) / P * (T j).t) = -(∑ j, g R j * f (Pi.single j 1)) / P := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by simp only [g]; ring
    rw [e]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hP0.le

theorem failureAverages : FailureAverages := fun _ _ _ => ⟨exists_certificate, fun ⟨_, h⟩ => certificate_excludes h⟩

theorem failureFrames : FailureFrames := fun ι _ T hT => by rw [oneFrame ι T hT]; exact failureAverages ι T

end FourTests
