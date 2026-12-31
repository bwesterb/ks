import OddFive.Paths

/-!
# The five contexts in the plane (056an, section 1) and the first two external pairs (section 4)

`B, C, U, E, W` are the slopes of the rays `b, c, u, e, w` of the text; the slopes of `a, d` are `opp B`, `opp C`.
-/

open scoped InnerProductSpace
open Real OneFullTriple AngularRecords

set_option linter.unusedSectionVars false

namespace OddFive

variable {A : Finset ℂ} {B C U E W V X Y Z P Q : ℂ}

/-! ### Two slopes in the plane -/

theorem lagrange (X Y Z : ℂ) : ⟪X, Y⟫_ℝ * ⟪Y, Z⟫_ℝ - cr X Y * cr Y Z = ‖Y‖ ^ 2 * ⟪X, Z⟫_ℝ := by
  rw [inner_eq, inner_eq, inner_eq, norm_sq_eq]; unfold cr; ring

theorem cr_sq (X Y : ℂ) : cr X Y ^ 2 = ‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫_ℝ ^ 2 := by
  rw [inner_eq, norm_sq_eq, norm_sq_eq]; unfold cr; ring

theorem cr_swap (X Y : ℂ) : cr Y X = -cr X Y := by unfold cr; ring

theorem norm_sub_sq' (X Y : ℂ) : ‖Y - X‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪X, Y⟫_ℝ := by rw [norm_sub_sq_real, real_inner_comm]; ring

/-- In the plane only `0` is orthogonal to two independent slopes. -/
theorem eq_zero_of_perp (h : ⟪X, Z⟫_ℝ = 0) (h' : ⟪Y, Z⟫_ℝ = 0) (c : cr X Y ≠ 0) : Z = 0 := by
  rw [inner_eq] at h h'
  unfold cr at c
  apply Complex.ext
  · exact (mul_eq_zero.1 (show (X.re * Y.im - X.im * Y.re) * Z.re = 0 by linear_combination Y.im * h - X.im * h')).resolve_left c
  · exact (mul_eq_zero.1 (show (X.re * Y.im - X.im * Y.re) * Z.im = 0 by linear_combination X.re * h' - Y.re * h)).resolve_left c

/-- **The foot of the perpendicular**: a common projection `Q ≠ 0` of `X` and `Y` lies on their line, at the place given by the inner products. -/
theorem foot (h : Step X Q) (h' : Step Y Q) (Q0 : Q ≠ 0) :
    (‖Y - X‖ ^ 2 : ℝ) • Q = (‖Y - X‖ ^ 2 : ℝ) • X + (‖X‖ ^ 2 - ⟪X, Y⟫_ℝ : ℝ) • (Y - X) := by
  by_cases e : Y = X
  · subst e; simp
  have q := sq_pos Q0
  have d := sq_pos (sub_ne_zero.2 e)
  unfold Step at h h'
  have o : ⟪Y - X, Q⟫_ℝ = 0 := by rw [inner_sub_left, h, h', sub_self]
  have xd : ⟪Y - X, X⟫_ℝ = -(‖X‖ ^ 2 - ⟪X, Y⟫_ℝ) := by rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]; ring
  refine sub_eq_zero.1 (eq_zero_of_perp (X := Y - X) (Y := Q) ?_ ?_ fun c => ?_)
  · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, o, xd, real_inner_self_eq_norm_sq]; ring
  · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm X Q, h, real_inner_comm (Y - X) Q, o]; ring
  · have := cr_sq (Y - X) Q
    rw [c, o] at this
    nlinarith [mul_pos d q]

/-- Two different slopes have at most one common projection. -/
theorem foot_unique (ne : Y ≠ X) (h : Step X P) (h' : Step Y P) (P0 : P ≠ 0) (k : Step X Q) (k' : Step Y Q) (Q0 : Q ≠ 0) : P = Q := by
  have d := (sq_pos (sub_ne_zero.2 ne)).ne'
  have := (foot h h' P0).trans (foot k k' Q0).symm
  exact smul_right_injective _ d this

theorem foot_cr (h : Step X Q) (h' : Step Y Q) (Q0 : Q ≠ 0) : ‖Y - X‖ ^ 2 * cr X Q = (‖X‖ ^ 2 - ⟪X, Y⟫_ℝ) * cr X Y := by
  have e := foot h h' Q0
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at e1 e2
  unfold cr
  linear_combination X.re * e2 - X.im * e1

theorem foot_inner (h : Step X Q) (h' : Step Y Q) (Q0 : Q ≠ 0) (Z : ℂ) :
    ‖Y - X‖ ^ 2 * ⟪Q, Z⟫_ℝ = ‖Y - X‖ ^ 2 * ⟪X, Z⟫_ℝ + (‖X‖ ^ 2 - ⟪X, Y⟫_ℝ) * (⟪Y, Z⟫_ℝ - ⟪X, Z⟫_ℝ) := by
  have e := congrArg (fun q => ⟪q, Z⟫_ℝ) (foot h h' Q0)
  simpa only [inner_add_left, inner_sub_left, real_inner_smul_left] using e

theorem step_self (P : ℂ) : Step P P := real_inner_self_eq_norm_sq P

theorem norm_lt_of_cr {s : ℝ} (h : Step Y Q) (c : 0 < s * cr Y Q) : ‖Q‖ < ‖Y‖ := by
  refine step_lt h fun e => ?_
  rw [e] at c
  unfold cr at c
  rw [mul_comm Y.im, sub_self, mul_zero] at c
  exact lt_irrefl _ c

/-! ### Section 1 -/

theorem overlap_opp (h : B ≠ 0) : overlap (opp B) = 1 - overlap B := by
  have := sq_pos h
  unfold overlap
  rw [norm_opp]; field_simp; ring

/-- The numbers and inner products of section 1.  `p, q, t, s, f` are the squared overlaps of `B, C, U, E, W`. -/
structure Five (B C U E W : ℂ) : Prop where
  B0 : B ≠ 0
  C0 : C ≠ 0
  U0 : U ≠ 0
  one : overlap B + overlap C + overlap U = 1
  inv : overlap E * ((overlap B)⁻¹ + (overlap C)⁻¹ + (overlap U)⁻¹) = 1
  diff : overlap W = overlap B - overlap E
  UB : ⟪U, B⟫_ℝ = -1
  UC : ⟪U, C⟫_ℝ = -1
  BC : ⟪B, C⟫_ℝ = -1
  WB : Step W B
  WC : ⟪W, C⟫_ℝ < -1
  UW : ⟪U, W⟫_ℝ = overlap E / (overlap U * overlap W) - 1

theorem conflict_ne_zero (h : Conflict X Y) : X ≠ 0 := by
  rintro rfl
  unfold Conflict at h
  rw [inner_zero_left] at h; norm_num at h

theorem five (t : Triple B C U) (hED : Conflict (opp C) E) (tW : Triple E (opp B) W) : Five B C U E W := by
  have B0 := conflict_ne_zero t.ab
  have C0 := conflict_ne_zero t.bk
  have U0 := conflict_ne_zero t.ak.symm
  have b0 := overlap_pos B
  have c0 := overlap_pos C
  have u0 := overlap_pos U
  have e0 := overlap_pos E
  have w0 := overlap_pos W
  have one := t.sum
  have BC : ⟪B, C⟫_ℝ = -1 := t.ab
  have BU : ⟪B, U⟫_ℝ = -1 := t.ak
  have CU : ⟪C, U⟫_ℝ = -1 := t.bk
  have EB : ⟪E, B⟫_ℝ = ‖B‖ ^ 2 := (step_iff B0).2 tW.ab
  have EC : ⟪E, C⟫_ℝ = ‖C‖ ^ 2 := (step_iff C0).2 hED.symm
  have WB : Step W B := (step_iff B0).2 tW.bk.symm
  have nB := sq_eq B
  have nC := sq_eq C
  have nU := sq_eq U
  have nE := sq_eq E
  -- `E = B + C - U`
  have hE : E = B + C - U := by
    refine sub_eq_zero.1 (eq_zero_of_perp (X := B) (Y := C) ?_ ?_ fun c => ?_)
    · rw [inner_sub_right, inner_sub_right, inner_add_right, real_inner_comm, EB, BC, BU, real_inner_self_eq_norm_sq]; ring
    · rw [inner_sub_right, inner_sub_right, inner_add_right, real_inner_comm, EC, real_inner_comm, BC, CU, real_inner_self_eq_norm_sq]; ring
    · have := cr_sq B C
      rw [c, BC, nB, nC] at this
      have e : ((overlap B)⁻¹ - 1) * ((overlap C)⁻¹ - 1) - 1 = overlap U / (overlap B * overlap C) := by field_simp; linear_combination -one
      have := div_pos u0 (mul_pos b0 c0)
      nlinarith
  have center := t.center
  have EU : overlap U * ⟪E, U⟫_ℝ = -(1 + overlap U) := by
    have := congrArg (fun z => ⟪E, z⟫_ℝ) center
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, EB, EC, nB, nC, mul_sub, mul_inv_cancel₀ b0.ne', mul_inv_cancel₀ c0.ne'] at this
    linarith
  have inv : overlap E * ((overlap B)⁻¹ + (overlap C)⁻¹ + (overlap U)⁻¹) = 1 := by
    have : ‖E‖ ^ 2 = ⟪E, B⟫_ℝ + ⟪E, C⟫_ℝ - ⟪E, U⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, ← inner_sub_right, ← hE]
    have x : ⟪E, U⟫_ℝ = -((overlap U)⁻¹ + 1) := by field_simp; linear_combination EU
    rw [EB, EC, x, nB, nC, nE] at this
    have : (overlap B)⁻¹ + (overlap C)⁻¹ + (overlap U)⁻¹ = (overlap E)⁻¹ := by linarith
    rw [this, mul_inv_cancel₀ e0.ne']
  have diff : overlap W = overlap B - overlap E := by have := tW.sum; rw [overlap_opp B0] at this; linarith
  -- `f W = p B - s E`
  have cW : overlap W • W = overlap B • B - overlap E • E := by
    have h := tW.center
    have o : overlap (opp B) • opp B = -(overlap B • B) := by
      rw [overlap_opp B0, opp, smul_neg, smul_smul, nB]
      congr 2
      have b1 : 1 - overlap B ≠ 0 := by linarith
      rw [show (overlap B)⁻¹ - 1 = (1 - overlap B) / overlap B by field_simp, inv_div]
      field_simp
    rw [o] at h
    linear_combination (exp := 1) h
  have WC : overlap W * ⟪W, C⟫_ℝ = -overlap B - overlap E * ‖C‖ ^ 2 := by
    rw [← real_inner_smul_left, cW, inner_sub_left, real_inner_smul_left, real_inner_smul_left, BC, EC]; ring
  have WU : overlap W * ⟪W, U⟫_ℝ = -overlap B - overlap E * ⟪E, U⟫_ℝ := by
    rw [← real_inner_smul_left, cW, inner_sub_left, real_inner_smul_left, real_inner_smul_left, BU]; ring
  refine ⟨B0, C0, U0, one, inv, diff, (real_inner_comm _ _).trans BU, (real_inner_comm _ _).trans CU, BC, WB, ?_, ?_⟩
  · have := mul_pos e0 (sq_pos C0)
    by_contra hh
    nlinarith
  · rw [real_inner_comm]
    have x : ⟪E, U⟫_ℝ = -((overlap U)⁻¹ + 1) := by field_simp; linear_combination EU
    rw [x] at WU
    have : ⟪W, U⟫_ℝ = (-overlap B - overlap E * -((overlap U)⁻¹ + 1)) / overlap W := by rw [← WU]; field_simp
    rw [this, eq_sub_iff_add_eq, div_add_one w0.ne', diff]
    field_simp; ring

/-- `s ≤ 1/9` (the text's (1)), and `s ≤ t(1-t)/(1+3t)`. -/
theorem Five.s_le (h : Five B C U E W) : overlap E ≤ 1 / 9 ∧ overlap E * (1 + 3 * overlap U) ≤ overlap U * (1 - overlap U) := by
  have b0 := overlap_pos B
  have c0 := overlap_pos C
  have u0 := overlap_pos U
  have e0 := overlap_pos E
  have one := h.one
  have inv := h.inv
  generalize overlap B = p at *
  generalize overlap C = q at *
  generalize overlap U = t at *
  generalize overlap E = s at *
  have k : 4 ≤ (p⁻¹ + q⁻¹) * (1 - t) := by
    have : p⁻¹ + q⁻¹ = (p + q) / (p * q) := by field_simp; ring
    rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← one]
    nlinarith [sq_nonneg (p - q)]
  have t1 : 0 < 1 - t := by linarith
  have two : s * (1 + 3 * t) ≤ t * (1 - t) := by
    have e : s * (p⁻¹ + q⁻¹) * t = t - s := by field_simp at inv ⊢; linear_combination inv
    nlinarith [mul_le_mul_of_nonneg_left k (mul_pos e0 u0).le]
  refine ⟨?_, two⟩
  have : s * (1 + 3 * t) ≤ (1 + 3 * t) / 9 := two.trans (by nlinarith [sq_nonneg (3 * t - 1)])
  by_contra hh
  nlinarith

/-! ### Section 4 -/

/-- **Section 4.**  `A` are the external long options.  If from `U` all of them are used, and from `W` all of them and `B`, with `B` projected directly from `W`, and `p, q, t, s, f` satisfy the
inequalities of the text, there is a contradiction. -/
theorem no_two_sweeps {N : ℂ} (h : Five B C U E W) (h2 : 2 ≤ A.card) (hA : ∀ T ∈ A, 1 ≤ ‖T‖) (hC : 1 < ‖C‖) (BA : B ∉ A) (sU : Swept A U N) (sW : Swept (insert B A) W B)
    (h1 : overlap E < overlap U) (h3 : overlap E < overlap W) (h4 : overlap U * overlap W < overlap E) : False := by
  classical
  obtain ⟨σ, hσ⟩ := sU
  obtain ⟨τ, hτ⟩ := sW
  have b0 := overlap_pos B
  have u0 := overlap_pos U
  have e0 := overlap_pos E
  have w0 := overlap_pos W
  have UB := h.UB
  have WB : ⟪W, B⟫_ℝ = ‖B‖ ^ 2 := h.WB
  have nz : ∀ T ∈ A, T ≠ 0 := fun T hT e => by have := hA T hT; rw [e, norm_zero] at this; linarith
  -- the inner product of `U` and `W`
  have i0 : 0 < ⟪U, W⟫_ℝ := by rw [h.UW, sub_pos, lt_div_iff₀ (by positivity)]; linarith
  have i1 : ⟪U, W⟫_ℝ < ‖U‖ ^ 2 := by
    rw [h.UW, sq_eq, sub_lt_sub_iff_right, div_lt_iff₀ (by positivity)]; field_simp; exact h3
  have i2 : ⟪U, W⟫_ℝ < ‖W‖ ^ 2 := by
    rw [h.UW, sq_eq, sub_lt_sub_iff_right, div_lt_iff₀ (by positivity)]; field_simp; exact h1
  have UW : W ≠ U := by rintro rfl; rw [real_inner_self_eq_norm_sq] at i1; exact lt_irrefl _ i1
  have nUW := sq_pos (sub_ne_zero.2 UW)
  have nUW' := sq_pos (sub_ne_zero.2 UW.symm)
  have x0 : cr U W ≠ 0 := by
    intro e
    have := cr_sq U W
    rw [e] at this
    nlinarith [mul_pos (sub_pos.2 i1) (sub_pos.2 i2)]
  -- the orientation `ε` of the turn from `U` to `W`
  set ε := cr U W with hε
  have ee := mul_self_pos.2 x0
  have WBp : 0 < ε * cr W B := by
    have := lagrange U W B
    rw [UB, WB] at this
    have a := mul_pos i0 (sq_pos h.B0)
    nlinarith [sq_nonneg ‖W‖]
  -- nothing is projected from both `U` and `B`
  have notUB : ∀ T ∈ A, Step U T → Step B T → False := by
    intro T hT s1 s2
    have ne : B ≠ U := by rintro rfl; rw [real_inner_self_eq_norm_sq] at UB; nlinarith [sq_nonneg ‖B‖]
    have := foot_unique ne s1 s2 (nz T hT) ((step_opp_iff h.C0).2 h.UC) ((step_opp_iff h.C0).2 h.BC) (opp_ne h.C0)
    have l := hA T hT
    rw [this, norm_opp] at l
    exact absurd ((one_le_inv₀ (by linarith)).1 l) (not_le.2 hC)
  -- the longest external option
  obtain ⟨P, hP, maxP⟩ := A.exists_max_image (fun T => ‖T‖) (Finset.card_pos.1 (by omega))
  have P0 := nz P hP
  obtain ⟨y, hy, UP, cP, -⟩ := hσ P hP
  obtain rfl : y = U := hy.resolve_right fun ⟨m, _⟩ => absurd (norm_lt_of_cr UP cP) (not_lt.2 (maxP y m))
  obtain ⟨z, hz, WP, dP, -⟩ := hτ P (Finset.mem_insert_of_mem hP)
  obtain rfl : z = W := by
    rcases hz with hz | ⟨m, _⟩
    · exact hz
    · rcases Finset.mem_insert.1 m with rfl | m
      · exact (notUB P hP UP WP).elim
      · exact absurd (norm_lt_of_cr WP dP) (not_lt.2 (maxP z m))
  -- its place: strictly between `U` and `W`
  have UPp : 0 < ε * cr y P := by
    have := foot_cr UP WP P0
    rw [← hε] at this
    have : 0 < ‖z - y‖ ^ 2 * (ε * cr y P) := by
      have e : ‖z - y‖ ^ 2 * (ε * cr y P) = (‖y‖ ^ 2 - ⟪y, z⟫_ℝ) * (ε * ε) := by linear_combination ε * this
      rw [e]; exact mul_pos (sub_pos.2 i1) ee
    exact (mul_pos_iff_of_pos_left nUW).1 this
  have WPn : ε * cr z P < 0 := by
    have := foot_cr WP UP P0
    rw [cr_swap y z, ← hε, real_inner_comm] at this
    have : 0 < ‖y - z‖ ^ 2 * (-(ε * cr z P)) := by
      have e : ‖y - z‖ ^ 2 * (-(ε * cr z P)) = (‖z‖ ^ 2 - ⟪y, z⟫_ℝ) * (ε * ε) := by linear_combination -ε * this
      rw [e]; exact mul_pos (sub_pos.2 i2) ee
    linarith [(mul_pos_iff_of_pos_left nUW').1 this]
  have nB := sq_pos h.B0
  have PB1 : -1 < ⟪P, B⟫_ℝ := by
    have := foot_inner UP WP P0 B
    rw [UB, WB] at this
    have a := mul_pos (sub_pos.2 i1) (show 0 < ‖B‖ ^ 2 - -1 by linarith)
    by_contra hh
    nlinarith
  have PB2 : ⟪P, B⟫_ℝ < ‖B‖ ^ 2 := by
    have := foot_inner WP UP P0 B
    rw [UB, WB, real_inner_comm y z] at this
    have a := mul_pos (sub_pos.2 i2) (show 0 < ‖B‖ ^ 2 - -1 by linarith)
    by_contra hh
    nlinarith
  have BPn : ε * cr B P < 0 := by
    have := lagrange y P B
    rw [UB] at this
    have uP : ⟪y, P⟫_ℝ = ‖P‖ ^ 2 := UP
    rw [uP] at this
    have pP := mul_pos (sq_pos P0) (show 0 < 1 + ⟪P, B⟫_ℝ by linarith)
    have c1 : 0 < cr y P * cr P B := by linarith
    have c2 : 0 < (ε * cr y P) * (ε * cr P B) := by
      have : (ε * cr y P) * (ε * cr P B) = (ε * ε) * (cr y P * cr P B) := by ring
      rw [this]; exact mul_pos ee c1
    have c3 := (mul_pos_iff_of_pos_left UPp).1 c2
    rw [cr_swap P B]; linarith
  -- directions of the arms
  have same : ∀ {s a b : ℝ}, 0 < s * a → 0 < s * b → 0 < a * b := by
    intro s a b h1 h2
    have : 0 < (s * s) * (a * b) := by have := mul_pos h1 h2; linarith
    exact pos_of_mul_pos_right this (mul_self_nonneg s)
  obtain ⟨w, hw, -, dB, eB⟩ := hτ B (Finset.mem_insert_self _ _)
  obtain rfl := eB rfl
  -- the second longest
  obtain ⟨Q, hQ, maxQ⟩ := (A.erase P).exists_max_image (fun T => ‖T‖) (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hP]; omega))
  obtain ⟨QP, hQ⟩ := Finset.mem_erase.1 hQ
  have Q0 := nz Q hQ
  have isP : ∀ v ∈ A, ‖Q‖ < ‖v‖ → v = P := fun v hv lt => by
    by_contra ne
    exact absurd lt (not_lt.2 (maxQ v (Finset.mem_erase.2 ⟨ne, hv⟩)))
  obtain ⟨a, ha, aQ, cQ, -⟩ := hσ Q hQ
  obtain ⟨b, hb, bQ, dQ, -⟩ := hτ Q (Finset.mem_insert_of_mem hQ)
  have yP : P ≠ y := by rintro rfl; unfold cr at UPp; rw [mul_comm P.im, sub_self, mul_zero] at UPp; exact lt_irrefl _ UPp
  have wP : P ≠ w := by rintro rfl; unfold cr at WPn; rw [mul_comm P.im, sub_self, mul_zero] at WPn; exact lt_irrefl _ WPn
  have ha' : a = y ∨ (a = P ∧ σ P = σ Q) := by
    rcases ha with ha | ⟨m, e⟩
    · exact Or.inl ha
    · obtain rfl := isP a m (norm_lt_of_cr aQ cQ); exact Or.inr ⟨rfl, e⟩
  have hb' : b = w ∨ (b = B ∧ τ B = τ Q) ∨ (b = P ∧ τ P = τ Q) := by
    rcases hb with hb | ⟨m, e⟩
    · exact Or.inl hb
    · rcases Finset.mem_insert.1 m with rfl | m
      · exact Or.inr (Or.inl ⟨rfl, e⟩)
      · obtain rfl := isP b m (norm_lt_of_cr bQ dQ); exact Or.inr (Or.inr ⟨rfl, e⟩)
  rcases ha' with rfl | ⟨rfl, ea⟩
  · rcases hb' with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact QP (foot_unique UW aQ bQ Q0 UP WP P0)
    · exact notUB Q hQ aQ bQ
    · exact QP (foot_unique yP aQ bQ Q0 UP (step_self _) P0)
  · rcases hb' with rfl | ⟨rfl, eb⟩ | ⟨rfl, eb⟩
    · exact QP (foot_unique wP bQ aQ Q0 WP (step_self _) P0)
    · -- from `B` to `Q` the turn is negative, but `B` is on the positive arm of `W`
      rw [← eb] at dQ
      have c := same dB dQ
      have := foot_cr bQ aQ Q0
      have k : (‖b‖ ^ 2 - ⟪b, a⟫_ℝ) * (ε * cr b a) < 0 := mul_neg_of_pos_of_neg (by rw [real_inner_comm]; linarith) BPn
      have k2 : ‖a - b‖ ^ 2 * (ε * cr b Q) < 0 := by
        have : ‖a - b‖ ^ 2 * (ε * cr b Q) = (‖b‖ ^ 2 - ⟪b, a⟫_ℝ) * (ε * cr b a) := by linear_combination ε * this
        rw [this]; exact k
      have k3 : 0 < ε * cr b Q := by
        have := mul_pos WBp c
        have e : ε * cr w b * (cr w b * cr b Q) = (cr w b * cr w b) * (ε * cr b Q) := by ring
        rw [e] at this
        exact pos_of_mul_pos_right this (mul_self_nonneg _)
      nlinarith [sq_nonneg ‖a - b‖]
    · rw [← ea] at cQ
      rw [← eb] at dQ
      have c := same cP cQ
      have d := same dP dQ
      have k := mul_pos_of_neg_of_neg WPn (show ε * cr y b * -1 < 0 by linarith)
      have : 0 < (ε * ε) * (cr y b * cr w b) := by
        have h1 : 0 < (cr b Q * cr b Q) * (cr y b * cr w b) := by have := mul_pos c d; linarith
        exact mul_pos ee (pos_of_mul_pos_right h1 (mul_self_nonneg _))
      linarith

end OddFive
