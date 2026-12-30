import SeventeenActive.Main

/-! # A cross product in Euclidean 3-space, and the closing pair for one mistake -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive

namespace ForcedOne

/-- The cross product, as a vector of `E`. -/
noncomputable def cr (a b : E) : E :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma cr_0 (a b : E) : cr a b 0 = a 1 * b 2 - a 2 * b 1 := by simp [cr]
lemma cr_1 (a b : E) : cr a b 1 = a 2 * b 0 - a 0 * b 2 := by simp [cr]
lemma cr_2 (a b : E) : cr a b 2 = a 0 * b 1 - a 1 * b 0 := by simp [cr]

lemma cr_left (a b : E) : ⟪cr a b, a⟫_ℝ = 0 := by
  rw [inner_eq_dot]; simp only [dot, cr_0, cr_1, cr_2]; ring
lemma cr_right (a b : E) : ⟪cr a b, b⟫_ℝ = 0 := by
  rw [inner_eq_dot]; simp only [dot, cr_0, cr_1, cr_2]; ring
lemma cr_cr (a b c d : E) : ⟪cr a b, cr c d⟫_ℝ = ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ := by
  simp only [inner_eq_dot, dot, cr_0, cr_1, cr_2]; ring

/-- `a × b = 0` only for parallel vectors. -/
lemma par_of_cr {a b : E} (ha : a ≠ 0) (h : cr a b = 0) : ∃ r : ℝ, b = r • a := by
  have haa : ⟪a, a⟫_ℝ ≠ 0 := inner_self_ne_zero.2 ha
  refine ⟨⟪a, b⟫_ℝ / ⟪a, a⟫_ℝ, ?_⟩
  have h0 : a 1 * b 2 - a 2 * b 1 = 0 := by rw [← cr_0, h]; rfl
  have h1 : a 2 * b 0 - a 0 * b 2 = 0 := by rw [← cr_1, h]; rfl
  have h2 : a 0 * b 1 - a 1 * b 0 = 0 := by rw [← cr_2, h]; rfl
  ext k
  rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff haa]
  simp only [inner_eq_dot, dot]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (-a 1) * h2 + a 2 * h1
  · linear_combination a 0 * h2 - a 2 * h0
  · linear_combination (-a 0) * h1 + a 1 * h0

/-- The directions `z`, `y` cannot both get a 1 when the direction `v` has a 1: one of them is at a
right angle to `v`, or there are two directions `a ⟂ z`, `b ⟂ y` at a right angle whose plane contains
`v` (one of the two then has a 1). -/
def Closed (v z y : E) : Prop :=
  ⟪z, v⟫_ℝ = 0 ∨ ⟪y, v⟫_ℝ = 0 ∨ ∃ a b : E, ⟪a, v⟫_ℝ ≠ 0 ∧ ⟪b, v⟫_ℝ ≠ 0 ∧ ⟪a, z⟫_ℝ = 0 ∧
    ⟪b, y⟫_ℝ = 0 ∧ ⟪a, b⟫_ℝ = 0 ∧ v ∈ Submodule.span ℝ {a, b}

lemma Closed.symm {v z y : E} (h : Closed v z y) : Closed v y z := by
  rcases h with h | h | ⟨a, b, ha, hb, h1, h2, h3, h4⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨b, a, hb, ha, h2, h1, symm0 h3, by rwa [Set.pair_comm]⟩)

/-- A direction `c ⟂ v` for which the planes of `c` with `z` and with `y` are at a right angle. -/
theorem closed_of_axis {v z y c : E} (hz : z ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0)
    (hcv : ⟪c, v⟫_ℝ = 0) (h : ⟪c, c⟫_ℝ * ⟪z, y⟫_ℝ = ⟪c, z⟫_ℝ * ⟪c, y⟫_ℝ) : Closed v z y := by
  have par : ∀ w : E, w ≠ 0 → cr c w = 0 → ⟪w, v⟫_ℝ = 0 := by
    intro w _ h0
    obtain ⟨r, rfl⟩ := par_of_cr hc h0
    rw [real_inner_smul_left, hcv, mul_zero]
  by_cases h1 : ⟪z, v⟫_ℝ = 0
  · exact Or.inl h1
  by_cases h2 : ⟪y, v⟫_ℝ = 0
  · exact Or.inr (Or.inl h2)
  have ha : cr c z ≠ 0 := fun e => h1 (par z hz e)
  have hb : cr c y ≠ 0 := fun e => h2 (par y hy e)
  have hab : ⟪cr c z, cr c y⟫_ℝ = 0 := by
    rw [cr_cr, h, real_inner_comm z c]; ring
  obtain ⟨r, s, e⟩ := mem_span_pair ha hb hc hab (symm0 (cr_left c z)) (symm0 (cr_left c y)) hcv
  refine Or.inr (Or.inr ⟨cr c z, cr c y, ?_, ?_, cr_right _ _, cr_right _ _, hab,
    Submodule.mem_span_pair.2 ⟨r, s, e.symm⟩⟩)
  · intro h0
    -- then `v` is on the line of `cr c y`, so at a right angle to `y`
    apply h2
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, hab, mul_zero, add_zero] at h0
    have hr := (mul_eq_zero.1 h0).resolve_right (inner_self_ne_zero.2 ha)
    rw [e, hr, zero_smul, zero_add, real_inner_smul_right, symm0 (cr_right c y), mul_zero]
  · intro h0
    apply h1
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, symm0 hab, mul_zero,
      zero_add] at h0
    have hr := (mul_eq_zero.1 h0).resolve_right (inner_self_ne_zero.2 hb)
    rw [e, hr, zero_smul, add_zero, real_inner_smul_right, symm0 (cr_right c z), mul_zero]

/-- If `z ⟂ y`, every direction `v` closes the pair. -/
theorem closed_of_orth {v z y : E} (hv : v ≠ 0) (hz : z ≠ 0) (hy : y ≠ 0) (h : ⟪z, y⟫_ℝ = 0) :
    Closed v z y := by
  by_cases h0 : cr v z = 0
  · obtain ⟨r, rfl⟩ := par_of_cr hv h0
    have hr : r ≠ 0 := by rintro rfl; exact hz (zero_smul _ _)
    rw [real_inner_smul_left] at h
    exact Or.inr (Or.inl (symm0 ((mul_eq_zero.1 h).resolve_left hr)))
  · exact closed_of_axis hz hy h0 (cr_left v z) (by rw [h, cr_right]; ring)

/-- `F c = |c|² z·y - (c·z)(c·y)` changes sign in the plane at right angles to `v`: the pair is closed. -/
theorem closed_of_sign {v z y c : E} (hv : v ≠ 0) (hz : z ≠ 0) (hy : y ≠ 0) (hzy : 0 < ⟪z, y⟫_ℝ)
    (hcv : ⟪c, v⟫_ℝ = 0) (hcy : ⟪c, y⟫_ℝ ≠ 0)
    (h : ⟪c, c⟫_ℝ * ⟪z, y⟫_ℝ ≤ ⟪c, z⟫_ℝ * ⟪c, y⟫_ℝ) : Closed v z y := by
  have hc : c ≠ 0 := by rintro rfl; exact hcy (inner_zero_left _)
  have hcc : 0 < ⟪c, c⟫_ℝ := real_inner_self_pos.2 hc
  have hcz : ⟪c, z⟫_ℝ ≠ 0 := by
    intro e; rw [e, zero_mul] at h; exact absurd h (not_le.2 (mul_pos hcc hzy))
  by_cases h0 : cr v z = 0
  · obtain ⟨r, rfl⟩ := par_of_cr hv h0
    exact absurd (by rw [real_inner_smul_right, hcv, mul_zero]) hcz
  set d := cr v z with hd
  have hdd : 0 < ⟪d, d⟫_ℝ := real_inner_self_pos.2 h0
  have hdz : ⟪d, z⟫_ℝ = 0 := cr_right v z
  have hdv : ⟪d, v⟫_ℝ = 0 := cr_left v z
  let w : ℝ → E := fun s => (1 - s) • c + s • d
  let F : ℝ → ℝ := fun s => ⟪w s, w s⟫_ℝ * ⟪z, y⟫_ℝ - ⟪w s, z⟫_ℝ * ⟪w s, y⟫_ℝ
  have hF : Continuous F := by simp only [F, w]; fun_prop
  have F0 : F 0 ≤ 0 := by simp only [F, w]; simpa using h
  have F1 : 0 ≤ F 1 := by
    simp only [F, w]; simp [hdz]
    exact mul_nonneg (sq_nonneg _) hzy.le
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hF.continuousOn ⟨F0, F1⟩
  refine closed_of_axis (c := w s) hz hy ?_ ?_ (sub_eq_zero.1 hs)
  · intro e
    have e1 : ⟪w s, z⟫_ℝ = 0 := by rw [e, inner_zero_left]
    simp only [w] at e1 e
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hdz, mul_zero, add_zero] at e1
    have := (mul_eq_zero.1 e1).resolve_right hcz
    rw [this, zero_smul, zero_add, sub_eq_zero.1 this |>.symm, one_smul] at e
    exact h0 e
  · simp only [w]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hcv, hdv]; simp

/-- **One mistake is closed.**  `z`, `y` are seen from `u` at a right angle (heights 1), `X` is in the
plane at right angles to `u`, and `z` is on the far side of the line `X`. -/
theorem closed_of_far {u z y X : E} (huu : ⟪u, u⟫_ℝ = 1) (hzu : ⟪z, u⟫_ℝ = 1) (hyu : ⟪y, u⟫_ℝ = 1)
    (hzy : ⟪z, y⟫_ℝ = 1) (hX : ⟪X, u⟫_ℝ = 0) (h : 1 ≤ ⟪z, X⟫_ℝ) : Closed (X - u) z y := by
  have hz : z ≠ 0 := by rintro rfl; simp at hzu
  have hy : y ≠ 0 := by rintro rfl; simp at hyu
  have hv : X - u ≠ 0 := by
    intro e
    have : ⟪X - u, u⟫_ℝ = -1 := by rw [inner_sub_left, hX, huu]; norm_num
    rw [e, inner_zero_left] at this; norm_num at this
  set q := ⟪z, X⟫_ℝ with hq
  have hq0 : 0 < q := by linarith
  set t := q⁻¹ with ht
  have tq : t * q = 1 := inv_mul_cancel₀ hq0.ne'
  have t0 : 0 < t := inv_pos.2 hq0
  have t1 : t ≤ 1 := inv_le_one_of_one_le₀ h
  have hzz : 1 ≤ ⟪z, z⟫_ℝ := by
    have := real_inner_mul_inner_self_le z u
    rw [hzu, huu] at this; linarith
  have huX : ⟪u, X⟫_ℝ = 0 := symm0 hX
  have huz : ⟪u, z⟫_ℝ = 1 := by rw [real_inner_comm]; exact hzu
  have huy : ⟪u, y⟫_ℝ = 1 := by rw [real_inner_comm]; exact hyu
  have cy : ⟪(1 - t) • u + t • z, y⟫_ℝ = 1 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, huy, hzy]; ring
  refine closed_of_sign (c := (1 - t) • u + t • z) hv hz hy (by rw [hzy]; exact one_pos) ?_
    (by rw [cy]; exact one_ne_zero) ?_
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
      huX, huu, ← hq, hzu]
    linear_combination tq
  · rw [cy, hzy]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu, huz,
      hzu]
    nlinarith [mul_nonneg (mul_nonneg t0.le (sub_nonneg.2 t1)) (sub_nonneg.2 hzz)]

end ForcedOne
