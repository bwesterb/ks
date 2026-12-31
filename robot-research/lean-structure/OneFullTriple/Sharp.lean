import OneFullTriple.Numbers

/-! Section 1: the bound `c_b` is best possible for every number `b ≥ 2` of pairs and every slope above it. -/

open scoped InnerProductSpace
open Real

set_option linter.unusedSectionVars false

namespace OneFullTriple

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {A : Finset P} {r g h : P}

/-- The unit vector at angle `φ` from `g` towards `h`. -/
noncomputable def dir (g h : P) (φ : ℝ) : P := cos φ • g + sin φ • h

theorem dir_inner (hg : ‖g‖ = 1) (hh : ‖h‖ = 1) (o : ⟪g, h⟫_ℝ = 0) (φ ψ : ℝ) : ⟪dir g h φ, dir g h ψ⟫_ℝ = cos (ψ - φ) := by
  have o' : ⟪h, g⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
  unfold dir
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, o, o', real_inner_self_eq_norm_sq, hg, hh]
  rw [cos_sub]; ring

theorem dir_norm (hg : ‖g‖ = 1) (hh : ‖h‖ = 1) (o : ⟪g, h⟫_ℝ = 0) (φ : ℝ) : ‖dir g h φ‖ = 1 := by
  have := dir_inner hg hh o φ φ
  rw [sub_self, cos_zero, real_inner_self_eq_norm_sq] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this

open Classical in
/-- **A chain of `b` pairs that prevents `s g`**: turn by `θ` and project, `b` times; the last slope conflicts with the first if
`s² cos(θ)^b cos(π - b θ) = 1`. -/
theorem blocks_of_turns (hg : ‖g‖ = 1) (hh : ‖h‖ = 1) (o : ⟪g, h⟫_ℝ = 0) {s θ : ℝ} (hs : 0 < s) (hθ : 0 < cos θ) {b : ℕ}
    (e : s ^ 2 * (cos θ ^ b * cos (π - b * θ)) = 1) :
    ∃ A : Finset P, A.card ≤ b ∧ (0 : P) ∉ A ∧ Blocks A (s • g) := by
  set w : ℕ → P := fun k => (s * cos θ ^ k) • dir g h (k * θ) with hw
  have wn : ∀ k, ‖w k‖ = s * cos θ ^ k := by
    intro k; rw [hw]; simp only; rw [norm_smul, dir_norm hg hh o, mul_one, Real.norm_of_nonneg (by positivity)]
  have w0 : ∀ k, w k ≠ 0 := fun k => norm_pos_iff.1 (by rw [wn]; positivity)
  have st : ∀ k, Step (w k) (w (k + 1)) := by
    intro k
    unfold Step
    rw [wn, hw]; simp only
    rw [real_inner_smul_left, real_inner_smul_right, dir_inner hg hh o]
    push_cast
    rw [show ((k : ℝ) + 1) * θ - k * θ = θ by ring]; ring
  have z : w 0 = s • g := by rw [hw]; simp [dir]
  refine ⟨(Finset.range b).image fun k => w (k + 1), Finset.card_image_le.trans (by rw [Finset.card_range]), ?_, ?_⟩
  · intro hm
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hm
    exact w0 _ hk
  · intro c hc hr
    by_contra hh'
    push Not at hh'
    have all : ∀ k ≤ b, w k ∈ c := by
      intro k
      induction k with
      | zero => intro _; rw [z]; exact hr
      | succ k ih =>
        intro hk
        by_contra hn
        have := hh' (w (k + 1)) (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩) hn
        exact hc _ (ih (by omega)) _ this ((step_iff (w0 _)).1 (st k))
    refine hc _ (all b le_rfl) _ hr ?_
    have i0 := dir_inner hg hh o (b * θ) 0
    rw [show dir g h 0 = g by simp [dir], zero_sub, cos_neg] at i0
    unfold Conflict
    rw [hw]; simp only
    rw [real_inner_smul_left, real_inner_smul_right, i0]
    rw [cos_pi_sub] at e
    linear_combination -e

/-- **Section 1, sharpness.**  In dimension at least two let `b ≥ 2` and `1/|r|² ≤ p_b`.  Then some `b` pairs prevent `r`. -/
theorem exists_blocks (hP : 2 ≤ Module.finrank ℝ P) {b : ℕ} (hb : 2 ≤ b) {r : P} (r0 : r ≠ 0) (hr : (‖r‖ ^ 2)⁻¹ ≤ p b) :
    ∃ A : Finset P, A.card ≤ b ∧ (0 : P) ∉ A ∧ Blocks A r := by
  have n0 := norm_pos_iff.2 r0
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  -- a unit vector orthogonal to `r`
  obtain ⟨h, hh, o⟩ : ∃ h : P, ‖h‖ = 1 ∧ ⟪r, h⟫_ℝ = 0 := by
    have : FiniteDimensional ℝ P := Module.finite_of_finrank_pos (by omega)
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ r)
    rw [finrank_span_singleton r0] at h1
    obtain ⟨⟨y, hy⟩, y0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := (ℝ ∙ r)ᗮ)).1 (by omega)
    have y0 : y ≠ 0 := fun e => y0 (Subtype.ext e)
    refine ⟨‖y‖⁻¹ • y, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 y0)], ?_⟩
    rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy, mul_zero]
  -- the right turn
  have lo : 0 < π / (2 * b) := by positivity
  have le : π / (2 * b) ≤ π / (b + 1) := div_le_div_of_nonneg_left pi_pos.le (by positivity) (by linarith)
  have ev : ∃ θ ∈ Set.Icc (π / (2 * b)) (π / (b + 1)), cos θ ^ b * cos (π - b * θ) = (‖r‖ ^ 2)⁻¹ := by
    have c : ContinuousOn (fun θ : ℝ => cos θ ^ b * cos (π - b * θ)) (Set.Icc (π / (2 * b)) (π / (b + 1))) := by fun_prop
    refine intermediate_value_Icc le c ⟨?_, ?_⟩
    · rw [show π - b * (π / (2 * b)) = π / 2 by field_simp; ring, cos_pi_div_two, mul_zero]; positivity
    · rw [show π - b * (π / (b + 1)) = π / (b + 1) by field_simp; ring, ← pow_succ]; exact hr
  obtain ⟨θ, ⟨t1, t2⟩, hθ⟩ := ev
  have c0 : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [angle_small hb]⟩
  obtain ⟨A, a1, a2, a3⟩ := blocks_of_turns (g := ‖r‖⁻¹ • r) (h := h) (s := ‖r‖) (θ := θ) (b := b)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']) hh (by rw [real_inner_smul_left, o, mul_zero]) n0 c0
    (by rw [hθ]; exact mul_inv_cancel₀ (pow_pos n0 2).ne')
  exact ⟨A, a1, a2, by rwa [smul_smul, mul_inv_cancel₀ n0.ne', one_smul] at a3⟩

/-- **Section 1, complete answer**: in dimension at least two, some list of at most `b ≥ 2` binary pairs prevents `r` if and only if
`c(r) ≤ c_b`.  (For `b ≤ 1` there is none: `two_le_card`.) -/
theorem blocks_iff_overlap (hP : 2 ≤ Module.finrank ℝ P) {b : ℕ} (hb : 2 ≤ b) (r : P) :
    (∃ A : Finset P, A.card ≤ b ∧ (0 : P) ∉ A ∧ Blocks A r) ↔ overlap r ≤ bound b := by
  constructor
  · rintro ⟨A, h1, h2, h3⟩; exact overlap_le h2 h3 h1
  · intro h
    have r0 : r ≠ 0 := by
      rintro rfl
      have p0 := p_pos hb
      have : bound b < 1 := by rw [bound, div_lt_one (by linarith)]; linarith
      simp [overlap] at h; linarith
    exact exists_blocks hP hb r0 ((overlap_le_iff (p_pos hb) r r0).1 h)

/-- `c_b` is attained: a slope with `c(r) = c_b` exactly. -/
theorem attained (hP : 2 ≤ Module.finrank ℝ P) {b : ℕ} (hb : 2 ≤ b) : ∃ (r : P) (A : Finset P), A.card ≤ b ∧ (0 : P) ∉ A ∧ Blocks A r ∧ overlap r = bound b := by
  have : Nontrivial P := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have p0 := p_pos hb
  obtain ⟨r, hr⟩ := exists_norm_eq P (sqrt_nonneg (p b)⁻¹)
  have e : overlap r = bound b := by
    rw [overlap, hr, sq_sqrt (by positivity), bound]; field_simp; ring
  obtain ⟨A, h1, h2, h3⟩ := (blocks_iff_overlap hP hb r).2 e.le
  exact ⟨r, A, h1, h2, h3, e⟩

end OneFullTriple
