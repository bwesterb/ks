import Turns.Scalar

/-! # The matrix inequality: facts 1 and 2 -/

open Matrix

namespace Turns

variable {R : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ}

/-! ### Symmetries -/

theorem perm_two : ∀ (f : Equiv.Perm (Fin 3)) (j : Fin 3),
    (f (j + 1) = f j + 1 ∧ f (j + 2) = f j + 2) ∨ (f (j + 1) = f j + 2 ∧ f (j + 2) = f j + 1) := by
  decide

theorem L_perm (e f : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    L c (R.submatrix e f) i j = L c R (e i) (f j) := by
  unfold L rowImb colImb
  simp only [submatrix_apply]
  rcases perm_two e i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases perm_two f j with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4]
  · rw [abs_sub_comm (R (e i) (f j + 2) ^ 2)]
  · rw [abs_sub_comm (R (e i + 2) (f j) ^ 2)]
  · rw [abs_sub_comm (R (e i) (f j + 2) ^ 2), abs_sub_comm (R (e i + 2) (f j) ^ 2)]

theorem L_transpose (i j : Fin 3) : L c Rᵀ i j = L c R j i := by
  unfold L rowImb colImb; simp only [transpose_apply]; ring

theorem orth_perm (h : Orth R) (e f : Equiv.Perm (Fin 3)) : Orth (R.submatrix e f) := by
  rw [Orth, mem_orthogonalGroup_iff] at h ⊢
  rw [transpose_submatrix, submatrix_mul_equiv, h, submatrix_one_equiv]

theorem orth_transpose (h : Orth R) : Orth Rᵀ := by
  have h' := (mem_orthogonalGroup_iff' _ _).1 h
  rw [Orth, mem_orthogonalGroup_iff]
  rwa [transpose_transpose]

theorem perm_pair : ∀ i k : Fin 3, i ≠ k → ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = k := by decide

/-! ### Sums of squares, cofactors -/

theorem row_sq (h : Orth R) (i j : Fin 3) : R i j ^ 2 + R i (j + 1) ^ 2 + R i (j + 2) ^ 2 = 1 := by
  have h' := (mem_orthogonalGroup_iff _ _).1 h
  have := congrFun (congrFun h' i) i
  simp only [mul_apply, transpose_apply, Fin.sum_univ_three, one_apply_eq] at this
  fin_cases j <;> simp <;> linarith

theorem col_sq (h : Orth R) (i j : Fin 3) : R i j ^ 2 + R (i + 1) j ^ 2 + R (i + 2) j ^ 2 = 1 :=
  row_sq (orth_transpose h) j i

theorem cofactors (h : Orth R) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ R.adjugate = σ • Rᵀ := by
  have h' := (mem_orthogonalGroup_iff _ _).1 h
  refine ⟨R.det, ?_, ?_⟩
  · have := congrArg det h'
    rw [det_mul, det_transpose, det_one] at this
    exact mul_self_eq_one_iff.1 this
  · calc R.adjugate = R.adjugate * (R * Rᵀ) := by rw [h', mul_one]
      _ = _ := by rw [← mul_assoc, adjugate_mul, smul_mul, one_mul]

/-! ### The parameter `t` -/

/-- `t = √((d² + e²)/2)`. -/
noncomputable def tt (R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  √((rowImb R i j ^ 2 + colImb R i j ^ 2) / 2)

theorem tt_nonneg (i j : Fin 3) : 0 ≤ tt R i j := Real.sqrt_nonneg _

theorem tt_sq (i j : Fin 3) : 2 * tt R i j ^ 2 = rowImb R i j ^ 2 + colImb R i j ^ 2 := by
  rw [tt, Real.sq_sqrt (by positivity)]; ring

theorem L_eq (i j : Fin 3) : L c R i j = 2 * |R i j| ^ 2 + 2 * c * tt R i j ^ 2 := by
  rw [L, ← tt_sq, sq_abs]; ring

theorem L_ge (hc : 0 ≤ c) (i j : Fin 3) : 2 * R i j ^ 2 ≤ L c R i j := by
  unfold L; have : 0 ≤ c * (rowImb R i j ^ 2 + colImb R i j ^ 2) := by positivity
  linarith

/-- What an entry says about an opposite one, at the entries `0 0` and `1 1`. -/
theorem across_zero (h : Orth R) (hn : R 0 0 ^ 2 < 1) :
    ∃ X Y δ ε : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ X ≤ 2 * |R 1 1| + |R 0 0| * Y ∧ X ^ 2 = (1 - δ) * (1 - ε) ∧
      Y ^ 2 = (1 + δ) * (1 + ε) ∧ 2 * tt R 0 0 ^ 2 = δ ^ 2 + ε ^ 2 := by
  obtain ⟨σ, hσ, hA⟩ := cofactors h
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [adjugate_fin_three] at hA
  have h11 := congrFun (congrFun hA 1) 1
  have h22 := congrFun (congrFun hA 2) 2
  simp [Matrix.smul_apply] at h11 h22
  have hr := row_sq h 0 0
  have hk := col_sq h 0 0
  simp at hr hk
  have hm : (1 - R 0 0 ^ 2) * R 1 1 = -(R 0 0 * R 0 1 * R 1 0) - σ * (R 0 2 * R 2 0) := by
    linear_combination (-(R 1 1)) * hσ2 - σ * h11 - R 0 0 * h22
  obtain ⟨X, Y, hX, hY, h1, h2, h3⟩ := across hσ2 hn hr hk hm
  refine ⟨X, Y, _, _, hX, hY, h1, h2, h3, ?_⟩
  rw [tt_sq, rowImb, colImb, div_pow, div_pow, div_pow, div_pow, sq_abs, sq_abs]
  simp

theorem lt_one (hc : 0 ≤ c) {i j : Fin 3} (hL : L c R i j < 1 / 3) : R i j ^ 2 < 1 := by
  have := L_ge (R := R) hc i j; linarith

/-! ### Fact 2 -/

theorem line_row (hc : 25 / 48 ≤ c) (h : Orth R) {i j l : Fin 3} (hjl : j ≠ l)
    (h1 : L c R i j < 1 / 3) : L c R i l < 1 / 3 → False := by
  have key : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Orth S → S 0 1 ^ 2 ≤ S 0 0 ^ 2 → 1 / 3 ≤ L c S 0 0 := by
    intro S hS h2
    have hr := row_sq hS 0 0
    simp at hr
    have := line_ne hc (sq_nonneg (S 0 1)) (sq_nonneg (S 0 2)) h2 hr
    have h3 : 0 ≤ c * colImb S 0 0 ^ 2 := by have : 0 ≤ c := by linarith
                                             positivity
    unfold L; rw [mul_add]; unfold rowImb; simp only [zero_add]
    linarith
  intro h2
  rcases le_total (R i l ^ 2) (R i j ^ 2) with h3 | h3
  · obtain ⟨f, f0, f1⟩ := perm_pair j l hjl
    have := key (R.submatrix (Equiv.swap 0 i) f) (orth_perm h _ _) (by simpa [f0, f1] using h3)
    rw [L_perm, f0, Equiv.swap_apply_left] at this
    linarith
  · obtain ⟨f, f0, f1⟩ := perm_pair l j hjl.symm
    have := key (R.submatrix (Equiv.swap 0 i) f) (orth_perm h _ _) (by simpa [f0, f1] using h3)
    rw [L_perm, f0, Equiv.swap_apply_left] at this
    linarith

theorem line_col (hc : 25 / 48 ≤ c) (h : Orth R) {i k j : Fin 3} (hik : i ≠ k)
    (h1 : L c R i j < 1 / 3) (h2 : L c R k j < 1 / 3) : False :=
  line_row hc (orth_transpose h) hik (by rwa [L_transpose]) (by rwa [L_transpose])

/-- A zero in the row of an entry that is not 0: not active. -/
theorem zero_row (hc : 25 / 48 ≤ c) (h : Orth R) {i j l : Fin 3} (h0 : R i l = 0)
    (h1 : L c R i j < 1 / 3) : R i j = 0 := by
  by_contra hne
  have hjl : j ≠ l := by rintro rfl; exact hne h0
  obtain ⟨f, f0, f1⟩ := perm_pair j l hjl
  set S := R.submatrix (Equiv.swap 0 i) f with hS
  have hSo : Orth S := orth_perm h _ _
  have e0 : S 0 0 = R i j := by simp [hS, f0]
  have e1 : S 0 1 = 0 := by simp [hS, f1, h0]
  have hL : L c S 0 0 < 1 / 3 := by rw [L_perm, f0, Equiv.swap_apply_left]; exact h1
  have hlt := lt_one (by linarith) hL
  have hr := row_sq hSo 0 0
  simp [e1] at hr
  have h3 : rowImb S 0 0 = 1 := by
    unfold rowImb; simp only [zero_add]
    rw [e1, show S 0 2 ^ 2 = 1 - S 0 0 ^ 2 by linarith, zero_pow two_ne_zero, zero_sub, abs_neg,
      abs_of_pos (by linarith), div_self (by linarith)]
  unfold L at hL; rw [h3] at hL
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (colImb S 0 0)]

theorem zero_col (hc : 25 / 48 ≤ c) (h : Orth R) {i k j : Fin 3} (h0 : R k j = 0)
    (h1 : L c R i j < 1 / 3) : R i j = 0 :=
  zero_row hc (orth_transpose h) (i := j) (j := i) (l := k) h0 (by rwa [L_transpose])

theorem factTwo (h : Admissible c) : FactTwo c := by
  have hc := admissible_ge h
  rintro R hR ⟨k, l, h0⟩ i j hL
  by_cases hik : i = k
  · subst hik; exact zero_row hc hR h0 hL
  by_cases hjl : j = l
  · subst hjl; exact zero_col hc hR h0 hL
  obtain ⟨e, e0, e1⟩ := perm_pair i k hik
  obtain ⟨f, f0, f1⟩ := perm_pair j l hjl
  exfalso
  have hSL : L c (R.submatrix e f) 0 0 < 1 / 3 := by rwa [L_perm, e0, f0]
  obtain ⟨X, Y, δ, ε, hX, hY, h1, h2, h3, h4⟩ :=
    across_zero (orth_perm hR e f) (lt_one (by linarith) hSL)
  have e11 : (R.submatrix e f) 1 1 = 0 := by simp [e1, f1, h0]
  rw [e11, abs_zero] at h1
  have := no_zero hc (abs_nonneg _) hX hY h1 h2 h3 (tt_nonneg _ _) h4
  rw [← L_eq] at this
  linarith

/-! ### Two and three active entries -/

theorem look (h : Orth R) {i j k l : Fin 3} (hik : i ≠ k) (hjl : j ≠ l) (hn : R i j ^ 2 < 1)
    (ht : tt R i j ≤ 1 / 2) : 1 ≤ 2 * |R k l| + |R i j| + (1 + |R i j|) * tt R i j := by
  obtain ⟨e, e0, e1⟩ := perm_pair i k hik
  obtain ⟨f, f0, f1⟩ := perm_pair j l hjl
  have a0 : (R.submatrix e f) 0 0 = R i j := by simp [e0, f0]
  have a1 : (R.submatrix e f) 1 1 = R k l := by simp [e1, f1]
  have at0 : tt (R.submatrix e f) 0 0 = tt R i j := by
    have h1 := L_eq (c := 1) (R := R.submatrix e f) 0 0
    have h2 := L_eq (c := 1) (R := R) i j
    rw [L_perm, e0, f0, h2, a0] at h1
    exact ((sq_eq_sq₀ (tt_nonneg _ _) (tt_nonneg _ _)).1 (by linarith)).symm
  obtain ⟨X, Y, δ, ε, hX, hY, h1, h2, h3, h4⟩ := across_zero (orth_perm h e f) (by rwa [a0])
  rw [a0, a1] at h1
  rw [at0] at h4
  exact two (abs_nonneg _) hX hY h1 h2 h3 (tt_nonneg _ _) h4 ht

theorem two_active (h : Admissible c) (hR : Orth R) {i j k l : Fin 3} (hik : i ≠ k) (hjl : j ≠ l)
    (h1 : L c R i j < 1 / 3) (h2 : L c R k l < 1 / 3) : 1 / 3 ≤ L c R i j + L c R k l := by
  have hc := admissible_ge h
  rw [L_eq, L_eq]
  exact pair h (abs_nonneg _) (abs_nonneg _) (tt_nonneg _ _) (tt_nonneg _ _)
    (look hR hik hjl (lt_one (by linarith) h1)) (look hR hik.symm hjl.symm (lt_one (by linarith) h2))

/-- One diagonal entry: `d² + e² ≥ 2 w²`, where `w` is the difference of two opposite squares. -/
theorem imb_ge {A p q r s w : ℝ} (hA : 0 ≤ A) (h1 : A < 1) (h : |(p - q) - (r - s)| = 2 * |w|) :
    2 * w ^ 2 ≤ (|p - q| / (1 - A)) ^ 2 + (|r - s| / (1 - A)) ^ 2 := by
  have h2 : (p - q - (r - s)) ^ 2 = 4 * w ^ 2 := by
    rw [← sq_abs, h, mul_pow, sq_abs]; norm_num
  have h3 : 2 * w ^ 2 ≤ (p - q) ^ 2 + (r - s) ^ 2 := by nlinarith [sq_nonneg (p - q + (r - s))]
  rw [div_pow, div_pow, sq_abs, sq_abs, ← add_div, le_div_iff₀ (by nlinarith)]
  have : (1 - A) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg w]

theorem sq_small (hc : 0 ≤ c) {i j : Fin 3} (hL : L c R i j < 1 / 3) : |R i j| ≤ 41 / 100 := by
  have := L_ge (R := R) hc i j
  rw [← sq_abs] at this
  nlinarith [abs_nonneg (R i j)]

theorem diag_active (hc : 25 / 48 ≤ c) (hR : Orth R)
    (h0 : L c R 0 0 < 1 / 3) (h1 : L c R 1 1 < 1 / 3) (h2 : L c R 2 2 < 1 / 3) :
    2 / 3 ≤ L c R 0 0 + L c R 1 1 + L c R 2 2 := by
  have hc0 : 0 ≤ c := by linarith
  have r0 := row_sq hR 0 0
  have r1 := row_sq hR 1 0
  have r2 := row_sq hR 2 0
  have k0 := col_sq hR 0 0
  have k1 := col_sq hR 0 1
  have k2 := col_sq hR 0 2
  simp at r0 r1 r2 k0 k1 k2
  obtain ⟨σ, hσ, hA⟩ := cofactors hR
  rw [adjugate_fin_three] at hA
  have h22 := congrFun (congrFun hA 2) 2
  simp [Matrix.smul_apply] at h22
  obtain ⟨w, hw⟩ : ∃ w, w = R 0 1 ^ 2 - R 1 0 ^ 2 := ⟨_, rfl⟩
  have a0 := sq_small hc0 h0
  have a1 := sq_small hc0 h1
  have a2 := sq_small hc0 h2
  -- the bound for `w²`, with the signs of the diagonal entries absorbed in `σ`
  have hW : |R 0 0| + |R 1 1| + |R 2 2| ≤ 1 →
      2 / 9 * (1 - (|R 0 0| + |R 1 1| + |R 2 2|) ^ 2) ≤ w ^ 2 := by
    intro hs
    have e1 : w ^ 2 = (1 - R 0 0 ^ 2 - R 1 1 ^ 2 + R 2 2 ^ 2) ^ 2 -
        4 * (R 0 0 * R 1 1 - σ * R 2 2) ^ 2 := by
      have e2 : R 0 1 * R 1 0 = R 0 0 * R 1 1 - σ * R 2 2 := by linarith
      have e3 : 1 - R 0 0 ^ 2 - R 1 1 ^ 2 + R 2 2 ^ 2 = R 0 1 ^ 2 + R 1 0 ^ 2 := by linarith
      rw [← e2, e3, hw]; ring
    have e4 : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
        (R 0 0 * R 1 1 - σ * R 2 2) ^ 2 = (|R 0 0| * |R 1 1| - τ * |R 2 2|) ^ 2 := by
      rcases hσ with rfl | rfl <;> rcases abs_choice (R 0 0) with e | e <;>
        rcases abs_choice (R 1 1) with e' | e' <;> rcases abs_choice (R 2 2) with e'' | e'' <;>
        rw [e, e', e''] <;>
        first
        | exact ⟨1, Or.inl rfl, by ring1⟩
        | exact ⟨-1, Or.inr rfl, by ring1⟩
    obtain ⟨τ, hτ, e5⟩ := e4
    rw [e1, e5, ← sq_abs (R 0 0), ← sq_abs (R 1 1), ← sq_abs (R 2 2)]
    exact w_sq hτ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) a0 a1 a2 hs
  have g0 : 2 * w ^ 2 ≤ rowImb R 0 0 ^ 2 + colImb R 0 0 ^ 2 := by
    refine imb_ge (sq_nonneg _) (lt_one hc0 h0) ?_
    simp only [zero_add]
    rw [← abs_two, ← abs_mul]; congr 1; rw [hw]; linarith
  have g1 : 2 * w ^ 2 ≤ rowImb R 1 1 ^ 2 + colImb R 1 1 ^ 2 := by
    refine imb_ge (sq_nonneg _) (lt_one hc0 h1) ?_
    rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    rw [← abs_two, ← abs_mul]; congr 1; rw [hw]; linarith
  have g2 : 2 * w ^ 2 ≤ rowImb R 2 2 ^ 2 + colImb R 2 2 ^ 2 := by
    refine imb_ge (sq_nonneg _) (lt_one hc0 h2) ?_
    rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    rw [← abs_two, ← abs_mul]; congr 1; rw [hw]; linarith
  have c0 : ∀ z : ℝ, 2 * w ^ 2 ≤ z → w ^ 2 ≤ c * z := fun z hz => by
    have k1 := mul_le_mul_of_nonneg_left hz hc0
    have k2 := mul_le_mul_of_nonneg_right hc (sq_nonneg w)
    linarith [sq_nonneg w]
  have d0 := c0 _ g0
  have d1 := c0 _ g1
  have d2 := c0 _ g2
  unfold L
  rw [← sq_abs (R 0 0), ← sq_abs (R 1 1), ← sq_abs (R 2 2)]
  clear hA h22 g0 g1 g2 c0
  have cs : (|R 0 0| + |R 1 1| + |R 2 2|) ^ 2 ≤ 3 * (|R 0 0| ^ 2 + |R 1 1| ^ 2 + |R 2 2| ^ 2) := by
    nlinarith [sq_nonneg (|R 0 0| - |R 1 1|), sq_nonneg (|R 0 0| - |R 2 2|),
      sq_nonneg (|R 1 1| - |R 2 2|)]
  by_cases hs : |R 0 0| + |R 1 1| + |R 2 2| ≤ 1
  · have := hW hs; linarith
  · have : 1 ≤ (|R 0 0| + |R 1 1| + |R 2 2|) ^ 2 := by nlinarith
    linarith [sq_nonneg w, d0, d1, d2]

theorem three_active (hc : 25 / 48 ≤ c) (hR : Orth R) (f : Equiv.Perm (Fin 3))
    (h : ∀ i, L c R i (f i) < 1 / 3) : 2 / 3 ≤ ∑ i, L c R i (f i) := by
  have := diag_active hc (orth_perm hR (Equiv.refl _) f)
    (by rw [L_perm]; exact h 0) (by rw [L_perm]; exact h 1) (by rw [L_perm]; exact h 2)
  simp only [L_perm, Equiv.refl_apply] at this
  rwa [Fin.sum_univ_three]

/-! ### Fact 1 -/

/-- Fact 1 with any constant `0 ≤ κ ≤ 1/3` in the place of `1/3`. -/
theorem factOne_general (h : Admissible c) {κ : ℝ} (h0 : 0 ≤ κ) (h3 : κ ≤ 1 / 3) (hR : Orth R) :
    ∑ i, ∑ j, max 0 (κ - L c R i j) ≤ κ := by
  have hc := admissible_ge h
  -- the sum over a row is 0, or it is the term of the only active entry
  have row : ∀ i, (∑ j, max 0 (κ - L c R i j) = 0) ∨
      ∃ j, L c R i j < κ ∧ ∑ j, max 0 (κ - L c R i j) = κ - L c R i j := by
    intro i
    by_cases hx : ∃ j, L c R i j < κ
    · obtain ⟨j, hj⟩ := hx
      refine Or.inr ⟨j, hj, ?_⟩
      rw [Finset.sum_eq_single j, max_eq_right (by linarith)]
      · intro l _ hl
        apply max_eq_left
        by_contra hh
        exact line_row hc hR hl.symm (by linarith) (by linarith : L c R i l < 1 / 3)
      · simp
    · push Not at hx
      exact Or.inl (Finset.sum_eq_zero fun j _ => max_eq_left (by linarith [hx j]))
  have col : ∀ {i k j l}, i ≠ k → L c R i j < κ → L c R k l < κ → j ≠ l := by
    rintro i k j l hik h1 h2 rfl
    exact line_col hc hR hik (lt_of_lt_of_le h1 h3) (lt_of_lt_of_le h2 h3)
  have pos : ∀ i j, 0 ≤ L c R i j := fun i j =>
    le_trans (by positivity) (L_ge (R := R) (by linarith : 0 ≤ c) i j)
  have pr : ∀ {i k j l}, i ≠ k → L c R i j < κ → L c R k l < κ →
      1 / 3 ≤ L c R i j + L c R k l := fun hik h1 h2 =>
    two_active h hR hik (col hik h1 h2) (by linarith) (by linarith)
  rw [Fin.sum_univ_three]
  rcases row 0 with e0 | ⟨j0, l0, e0⟩ <;> rcases row 1 with e1 | ⟨j1, l1, e1⟩ <;>
    rcases row 2 with e2 | ⟨j2, l2, e2⟩ <;> rw [e0, e1, e2]
  · linarith
  · linarith [pos 2 j2]
  · linarith [pos 1 j1]
  · linarith [pr (by decide) l1 l2]
  · linarith [pos 0 j0]
  · linarith [pr (by decide) l0 l2]
  · linarith [pr (by decide) l0 l1]
  · have inj : Function.Injective ![j0, j1, j2] := by
      have a := col (by decide) l0 l1
      have b := col (by decide) l0 l2
      have d := col (by decide) l1 l2
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp_all
    have := three_active hc hR (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)) (by
      intro i; fin_cases i <;> simp <;> linarith)
    rw [Fin.sum_univ_three] at this
    simp at this
    linarith

theorem factOne (h : Admissible c) : FactOne c := fun _ hR =>
  factOne_general h (by norm_num) le_rfl hR

end Turns
