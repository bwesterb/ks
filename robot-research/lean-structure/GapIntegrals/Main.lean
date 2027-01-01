import GapIntegrals.Sphere

/-!
# The chances from the integrals (062c section 3, 062f section 3)
-/

open MeasureTheory Set TriangleRules FrameCover
open IndependentHoles (Top Same EdgeChance FlagChance)
open scoped InnerProductSpace ENNReal
namespace GapIntegrals

/-! ### The three integrands on the sphere; the coordinates are `d, a, b` or `b, a, d` -/

/-- `b ≤ a < 1/√2`. -/
noncomputable def F1 (c : Fin 3 → ℝ) : ℝ≥0∞ :=
  if c 0 = 0 then ∞ else if c 2 ≤ c 1 ∧ 2 * c 1 ^ 2 < 1 then ENNReal.ofReal (H (c 1) (c 2) (c 0)) else 0
/-- `a ≥ 1/√2`; only `b = c 0` is tested. -/
noncomputable def F3 (c : Fin 3 → ℝ) : ℝ≥0∞ := if 1 ≤ 2 * c 1 ^ 2 then ENNReal.ofReal (2 * M (c 0)) else 0
/-- The flagged conflict, `b ≤ a`. -/
noncomputable def F5 (c : Fin 3 → ℝ) : ℝ≥0∞ :=
  if c 1 = 0 then ∞ else if c 2 ≤ c 1 then (if 3 * c 0 ^ 2 < 1 then ENNReal.ofReal (L (U (c 0)) (M (c 2)) (Real.arctan (c 0 * (c 2 / c 1)))) else 0) else 0

theorem meas_F1 : Measurable F1 := by
  have c := fun i => measurable_pi_apply (X := fun _ : Fin 3 => ℝ) i
  unfold F1
  refine Measurable.ite (measurableSet_eq_fun (c 0) measurable_const) measurable_const (Measurable.ite ?_ (meas_H (c 1) (c 2) (c 0)).ennreal_ofReal measurable_const)
  exact (measurableSet_le (c 2) (c 1)).inter (measurableSet_lt (((c 1).pow_const 2).const_mul 2) measurable_const)
theorem meas_F3 : Measurable F3 := by
  have c := fun i => measurable_pi_apply (X := fun _ : Fin 3 => ℝ) i
  unfold F3
  exact Measurable.ite (measurableSet_le measurable_const (((c 1).pow_const 2).const_mul 2)) ((meas_M.comp (c 0)).const_mul 2).ennreal_ofReal measurable_const
theorem meas_F5 : Measurable F5 := by
  have c := fun i => measurable_pi_apply (X := fun _ : Fin 3 => ℝ) i
  unfold F5
  refine Measurable.ite (measurableSet_eq_fun (c 1) measurable_const) measurable_const (Measurable.ite (measurableSet_le (c 2) (c 1))
    (Measurable.ite (measurableSet_lt (((c 0).pow_const 2).const_mul 3) measurable_const) ?_ measurable_const) measurable_const)
  exact (meas_L (meas_U.comp (c 0)) (meas_M.comp (c 2)) (Real.measurable_arctan.comp ((c 0).mul ((c 2).div (c 1))))).ennreal_ofReal

theorem root_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])

/-- Above `π/4` the sine is the larger one. -/
theorem half_range {f : ℝ → ℝ≥0∞} (h : ∀ φ ∈ Ioo (Real.pi / 4) (Real.pi / 2), f φ = 0) :
    ∫⁻ φ in Ioo 0 (Real.pi / 2), f φ = ∫⁻ φ in Ioo 0 (Real.pi / 4), f φ := by
  have T := Real.pi_pos
  rw [split f (b := Real.pi / 4) (by linarith) (by linarith), setLIntegral_congr_fun measurableSet_Ioo h, lintegral_zero, add_zero]

theorem sin_gt {φ : ℝ} (h : φ ∈ Ioo (Real.pi / 4) (Real.pi / 2)) : Real.cos φ < Real.sin φ := by
  rw [← Real.cos_pi_div_two_sub]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [h.2]) (by linarith [h.2, Real.pi_pos]) (by linarith [h.1])
theorem sin_le {φ : ℝ} (h : φ ∈ Ioo 0 (Real.pi / 4)) : Real.sin φ ≤ Real.cos φ := by
  rw [← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi h.1.le (by linarith [h.1, Real.pi_pos]) (by linarith [h.2])

/-- The function under the integral `q`. -/
noncomputable def q0 (z : ℝ × ℝ) : ℝ := if 2 * ha z.1 z.2 ^ 2 < 1 then H (ha z.1 z.2) (hb z.1 z.2) z.1 else 0

theorem int_F1 : ∫⁻ p, F1 (ab ax p) ∂bm = ENNReal.ofReal (2 / Real.pi) * ENNReal.ofReal (∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (Real.pi / 4), q0 z) := by
  have mq : Measurable q0 := Measurable.ite (measurableSet_lt ((meas_ha.pow_const 2).const_mul 2) measurable_const) (meas_H meas_ha meas_hb measurable_fst) measurable_const
  rw [sphere meas_F1, ← to_real mq measurableSet_Ioo measurableSet_Ioo (by simp) (by simp) (K := Real.pi)
    (fun z => by unfold q0; split_ifs; exacts [H_nonneg _ _ _, le_rfl]) (fun z => by unfold q0; split_ifs; exacts [H_le _ _ _, Real.pi_pos.le])]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have r := root_pos ht
  try dsimp only
  rw [half_range fun φ hφ => ?_]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have : hb t φ ≤ ha t φ := mul_le_mul_of_nonneg_left (sin_le hφ) r.le
    simp only [F1, q0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ht.1.ne', ite_false, this, true_and]
    split_ifs <;> simp
  · have : ¬hb t φ ≤ ha t φ := not_le.2 (mul_lt_mul_of_pos_left (sin_gt hφ) r)
    simp only [F1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ht.1.ne', ite_false, this, false_and]

theorem int_F3 : ∫⁻ p, F3 (ab ax p) ∂bm ≤ ENNReal.ofReal (2 / Real.pi) * ENNReal.ofReal (2 * ∫ s in Ioo (0 : ℝ) 1, M s * A s) := by
  have T := Real.pi_pos
  rw [sphere meas_F3]
  refine mul_le_mul_right ?_ _
  have int : Integrable (fun s => 2 * (M s * A s)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.of_bound ((meas_M.mul meas_A).const_mul 2).aestronglyMeasurable (2 * (Real.pi / 4 * (Real.pi / 2))) (Filter.Eventually.of_forall fun s => ?_)
    have m := M_bounds s; have a := A_bounds s
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := mul_nonneg m.1 a.1; linarith)]
    have := mul_le_mul m.2 a.2 a.1 (by linarith); linarith
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal int (Filter.Eventually.of_forall fun s => by
    have := mul_nonneg (M_bounds s).1 (A_bounds s).1; simp only [Pi.zero_apply]; linarith)]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have m := M_bounds s
  have sub : ∀ φ ∈ Ioo 0 (Real.pi / 2), F3 ![s, ha s φ, hb s φ] ≤ (Ioc 0 (A s)).indicator (fun _ => ENNReal.ofReal (2 * M s)) φ := fun φ hφ => by
    have v3 : F3 ![s, ha s φ, hb s φ] = if 1 ≤ 2 * ha s φ ^ 2 then ENNReal.ofReal (2 * M s) else 0 := rfl
    by_cases h : 1 ≤ 2 * ha s φ ^ 2
    swap
    · rw [v3, ite_eq_right h]; exact bot_le
    rw [v3, ite_eq_left h]
    have c0 := Real.cos_pos_of_mem_Ioo (x := φ) ⟨by linarith [hφ.1], hφ.2⟩
    have s0 := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2])
    have cs := Real.cos_sq_add_sin_sq φ
    have r : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    unfold ha at h
    rw [mul_pow, Real.sq_sqrt r.le] at h
    have lt : 2 * s ^ 2 < 1 := by
      have : Real.cos φ ^ 2 < 1 := by nlinarith
      nlinarith
    have mem : φ ∈ Ioc 0 (A s) := by
     refine ⟨hφ.1, ?_⟩
     unfold A; rw [ite_eq_left lt]
     by_contra k
     push Not at k
     have g := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arctan_nonneg.2 (Real.sqrt_nonneg (1 - 2 * s ^ 2))) (by linarith [hφ.2]) k
     have g2 := pow_lt_pow_left₀ g c0.le two_ne_zero
     rw [Real.cos_sq_arctan, Real.sq_sqrt (by linarith), lt_div_iff₀ (by linarith)] at g2
     nlinarith
    rw [indicator_of_mem mem]
  refine (setLIntegral_mono' measurableSet_Ioo sub).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by linarith [m.1])]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The function under the integral of 062f. -/
noncomputable def f0 (z : ℝ × ℝ) : ℝ := L (U z.1) (M (√(1 - z.1 ^ 2) * (z.2 / √(1 + z.2 ^ 2)))) (Real.arctan (z.1 * z.2)) / (1 + z.2 ^ 2)

theorem int_F5 : ∫⁻ p, F5 (ab ax p) ∂bm = ENNReal.ofReal (2 / Real.pi) * ENNReal.ofReal (∫ z in Ioo (0 : ℝ) (1 / √3) ×ˢ Ioo (0 : ℝ) 1, f0 z) := by
  have T := Real.pi_pos
  have mf : Measurable f0 := by
    refine (meas_L (meas_U.comp measurable_fst) (meas_M.comp ?_) (Real.measurable_arctan.comp (measurable_fst.mul measurable_snd))).div (by fun_prop)
    fun_prop
  rw [sphere meas_F5, ← to_real mf measurableSet_Ioo measurableSet_Ioo (by simp) (by simp) (K := Real.pi / 2)
    (fun z => by unfold f0; have := L_nonneg (U z.1) (M (√(1 - z.1 ^ 2) * (z.2 / √(1 + z.2 ^ 2)))) (Real.arctan (z.1 * z.2)); positivity)
    (fun z => by
      unfold f0
      have h0 := L_nonneg (U z.1) (M (√(1 - z.1 ^ 2) * (z.2 / √(1 + z.2 ^ 2)))) (Real.arctan (z.1 * z.2))
      refine (div_le_self h0 (by nlinarith [sq_nonneg z.2])).trans (L_le _ _ _ (M_bounds _).2))]
  congr 1
  have s3 : 1 / √3 ≤ (1 : ℝ) := by rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 (by norm_num)
  have sub : Ioo (0 : ℝ) (1 / √3) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right s3
  have st : ∀ g : ℝ → ℝ≥0∞, ∫⁻ t in Ioo (0 : ℝ) (1 / √3), g t = ∫⁻ t in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) (1 / √3)).indicator g t := fun g => by
    rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 sub]
  rw [st]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have r := root_pos ht
  have lim : t ∈ Ioo (0 : ℝ) (1 / √3) ↔ 3 * t ^ 2 < 1 := by
    have q := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have q' : 0 < √3 := by positivity
    have q2 : (t * √3) ^ 2 = 3 * t ^ 2 := by rw [mul_pow, q, mul_comm]
    have q3 : 0 < t * √3 := mul_pos ht.1 q'
    rw [mem_Ioo, and_iff_right ht.1, lt_div_iff₀ q', ← q2]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  try dsimp only
  rw [half_range fun φ hφ => ?_]
  swap
  · have a0 : ha t φ ≠ 0 := (mul_pos r (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩)).ne'
    have : ¬hb t φ ≤ ha t φ := not_le.2 (mul_lt_mul_of_pos_left (sin_gt hφ) r)
    simp only [F5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, a0, ite_false, this]
  have val : ∀ φ ∈ Ioo 0 (Real.pi / 4), F5 ![t, ha t φ, hb t φ] =
      if 3 * t ^ 2 < 1 then ENNReal.ofReal (L (U t) (M (hb t φ)) (Real.arctan (t * Real.tan φ))) else 0 := fun φ hφ => by
    have c0 := Real.cos_pos_of_mem_Ioo (x := φ) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have a0 : ha t φ ≠ 0 := (mul_pos r c0).ne'
    have l : hb t φ ≤ ha t φ := mul_le_mul_of_nonneg_left (sin_le hφ) r.le
    have e : hb t φ / ha t φ = Real.tan φ := by unfold ha hb; rw [mul_div_mul_left _ _ r.ne', Real.tan_eq_sin_div_cos]
    simp only [F5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, a0, ite_false, l, ite_true, e]
  rw [setLIntegral_congr_fun measurableSet_Ioo val]
  by_cases h : 3 * t ^ 2 < 1
  swap
  · rw [indicator_of_notMem fun k => h (lim.1 k)]; simp [h]
  rw [indicator_of_mem (lim.2 h)]
  simp only [h, ite_true]
  have im : Real.arctan '' Ioo 0 1 = Ioo 0 (Real.pi / 4) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Real.arctan_pos.2 hx.1, by rw [← Real.arctan_one]; exact Real.arctan_strictMono hx.2⟩
    · intro hy
      refine ⟨Real.tan y, ⟨Real.tan_pos_of_pos_of_lt_pi_div_two hy.1 (by linarith [hy.2]), ?_⟩, Real.arctan_tan (by linarith [hy.1]) (by linarith [hy.2])⟩
      rw [← Real.tan_pi_div_four]; exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hy.1]) (by linarith) hy.2
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (fun x _ => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    Real.arctan_strictMono.injective.injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  have p : 0 < 1 + x ^ 2 := by positivity
  try dsimp only
  rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), Real.tan_arctan]
  congr 1
  unfold f0 hb
  rw [Real.sin_arctan]
  ring

/-! ### The chances -/

theorem meas_both (u v : E) (i : Fin 3) : MeasurableSet {e : Fin 3 → E | Top e u i ∧ Top e v i} :=
  (IndependentHoles.meas_top u i).inter (IndependentHoles.meas_top v i)

theorem top_neg {e : Fin 3 → E} {u : E} {i : Fin 3} : Top (fun i => -e i) u i ↔ Top e u i := by
  unfold IndependentHoles.Top ab; simp only [inner_neg_right, abs_neg]
theorem gp_neg {e : Fin 3 → E} {u : E} : Gp (ab (fun i => -e i) u) ↔ Gp (ab e u) := by
  unfold Gp ab; simp only [inner_neg_right, abs_neg]

/-- All three indices are alike. -/
theorem index_free (X : E → (Fin 3 → E) → Prop) {u v w : E} (hX : ∀ σ : Equiv.Perm (Fin 3), ∀ e, X w (e ∘ σ) ↔ X w e)
    (mX : MeasurableSet {e : Fin 3 → E | X w e}) (i : Fin 3) :
    nu {g | (Top (mv g ax) u i ∧ Top (mv g ax) v i) ∧ X w (mv g ax)} = nu {g | (Top (mv g ax) u 2 ∧ Top (mv g ax) v 2) ∧ X w (mv g ax)} := by
  let σ := Equiv.swap i (2 : Fin 3)
  have on : Orthonormal ℝ (ax ∘ σ) := ax_on.comp σ σ.injective
  obtain ⟨k, hk⟩ := ex_mv ax_on on
  have h := nu_right ((meas_both u v i).inter mX) k ax
  rw [hk] at h
  refine h.symm.trans (congrArg nu ?_)
  ext g
  have e : mv g (ax ∘ σ) = mv g ax ∘ σ := rfl
  have t : ∀ y, Top (mv g ax ∘ σ) y i ↔ Top (mv g ax) y 2 := fun y => by
    unfold IndependentHoles.Top
    have a : ∀ k, ab (mv g ax ∘ σ) y k = ab (mv g ax) y (σ k) := fun k => rfl
    simp only [a]
    have si : σ i = 2 := Equiv.swap_apply_left _ _
    rw [si]
    constructor
    · intro q k hk
      have := q (σ k) (fun z => hk (by rw [← si, ← z]; exact (Equiv.swap_apply_self _ _ _).symm))
      rwa [show σ (σ k) = k from Equiv.swap_apply_self _ _ _] at this
    · intro q k hk
      exact q _ fun z => hk (σ.injective (z.trans si.symm))
  change ((Top (mv g (ax ∘ σ)) u i ∧ Top (mv g (ax ∘ σ)) v i) ∧ X w (mv g (ax ∘ σ))) ↔ _
  rw [e, t, t, hX]; rfl

section
variable {u v w : E}

/-- The unit vectors of an orthogonal triple, in any order. -/
theorem triple (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) (vw : ⟪v, w⟫_ℝ = 0) : Orthonormal ℝ ![u, v, w] := by
  refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
  have vu := (real_inner_comm u v).trans uv
  have wu := (real_inner_comm u w).trans uw
  have wv := (real_inner_comm v w).trans vw
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption

theorem bessel (o : Orthonormal ℝ ![u, v, w]) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    ⟪u, e 2⟫_ℝ ^ 2 + ⟪v, e 2⟫_ℝ ^ 2 + ⟪w, e 2⟫_ℝ ^ 2 = 1 := by
  have s := inner_sum o (e 2) (e 2)
  rw [real_inner_self_eq_norm_sq, he.1 2] at s
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, real_inner_comm _ (e 2)] at s
  nlinarith

/-- `|⟪y i, third axis⟫|`. -/
noncomputable def cr (y : Fin 3 → E) (g : U3) : Fin 3 → ℝ := fun i => |⟪y i, mv g ax 2⟫_ℝ|

theorem meas_cr (y : Fin 3 → E) : Measurable (cr y) := by
  refine measurable_pi_iff.2 fun i => ?_
  have : Measurable fun g : U3 => mv g ax 2 := (measurable_pi_apply 2).comp (meas_mv_left ax)
  have h : Measurable fun z : E => |⟪y i, z⟫_ℝ| := by fun_prop
  exact h.comp this

theorem add_cr {f : U3 → ℝ≥0∞} {y : Fin 3 → E} {F : (Fin 3 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, (f g + F (cr y g)) ∂nu = (∫⁻ g, f g ∂nu) + ∫⁻ g, F (cr y g) ∂nu := lintegral_add_right _ (hF.comp (meas_cr y))

theorem both_le (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) (vw : ⟪v, w⟫_ℝ = 0) (g : U3) :
    volume ({θ | Top (tu θ (mv g ax)) u 2 ∧ Top (tu θ (mv g ax)) v 2} ∩ Ioc 0 (Real.pi / 2)) ≤
      F1 (cr ![w, u, v] g) + F1 (cr ![w, v, u] g) + F3 (cr ![v, u, w] g) + F3 (cr ![u, v, w] g) := by
  have he := on_mv g ax_on
  have sum := bessel (triple hu hv hw uv uw vw) he
  have vu := (real_inner_comm u v).trans uv
  have swap : {θ | Top (tu θ (mv g ax)) u 2 ∧ Top (tu θ (mv g ax)) v 2} = {θ | Top (tu θ (mv g ax)) v 2 ∧ Top (tu θ (mv g ax)) u 2} := by
    ext; exact and_comm
  have c1 : F1 (cr ![w, u, v] g) = if |⟪w, mv g ax 2⟫_ℝ| = 0 then ∞ else if |⟪v, mv g ax 2⟫_ℝ| ≤ |⟪u, mv g ax 2⟫_ℝ| ∧ 2 * |⟪u, mv g ax 2⟫_ℝ| ^ 2 < 1 then
    ENNReal.ofReal (H |⟪u, mv g ax 2⟫_ℝ| |⟪v, mv g ax 2⟫_ℝ| |⟪w, mv g ax 2⟫_ℝ|) else 0 := rfl
  have c2 : F1 (cr ![w, v, u] g) = if |⟪w, mv g ax 2⟫_ℝ| = 0 then ∞ else if |⟪u, mv g ax 2⟫_ℝ| ≤ |⟪v, mv g ax 2⟫_ℝ| ∧ 2 * |⟪v, mv g ax 2⟫_ℝ| ^ 2 < 1 then
    ENNReal.ofReal (H |⟪v, mv g ax 2⟫_ℝ| |⟪u, mv g ax 2⟫_ℝ| |⟪w, mv g ax 2⟫_ℝ|) else 0 := rfl
  have c3 : F3 (cr ![v, u, w] g) = if 1 ≤ 2 * |⟪u, mv g ax 2⟫_ℝ| ^ 2 then ENNReal.ofReal (2 * M |⟪v, mv g ax 2⟫_ℝ|) else 0 := rfl
  have c4 : F3 (cr ![u, v, w] g) = if 1 ≤ 2 * |⟪v, mv g ax 2⟫_ℝ| ^ 2 then ENNReal.ofReal (2 * M |⟪u, mv g ax 2⟫_ℝ|) else 0 := rfl
  by_cases w0 : ⟪w, mv g ax 2⟫_ℝ = 0
  · rw [c1, w0, abs_zero, ite_eq_left rfl, top_add, top_add, top_add]; exact le_top
  have w0' : ¬|⟪w, mv g ax 2⟫_ℝ| = 0 := by rwa [abs_eq_zero]
  by_cases h3 : 1 ≤ 2 * |⟪u, mv g ax 2⟫_ℝ| ^ 2
  · rw [c3, ite_eq_left h3]
    rw [sq_abs] at h3
    exact (spin_one he hv (by nlinarith [sq_nonneg ⟪w, mv g ax 2⟫_ℝ])).trans (le_add_right le_add_self)
  by_cases h4 : 1 ≤ 2 * |⟪v, mv g ax 2⟫_ℝ| ^ 2
  · rw [c4, ite_eq_left h4, swap]
    rw [sq_abs] at h4
    exact (spin_one he hu (by nlinarith [sq_nonneg ⟪w, mv g ax 2⟫_ℝ])).trans le_add_self
  rcases le_total |⟪v, mv g ax 2⟫_ℝ| |⟪u, mv g ax 2⟫_ℝ| with l | l
  · rw [c1, ite_eq_right w0', ite_eq_left ⟨l, not_le.1 h3⟩]
    exact (spin_both he hu hv uv sum w0).trans (le_add_right (le_add_right le_self_add))
  · rw [c2, ite_eq_right w0', ite_eq_left ⟨l, not_le.1 h4⟩, swap]
    exact (spin_both he hv hu vu (by linarith) w0).trans (le_add_right (le_add_right le_add_self))

theorem flag_le (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) (vw : ⟪v, w⟫_ℝ = 0) (g : U3) :
    volume ({θ | (Top (tu θ (mv g ax)) u 2 ∧ Top (tu θ (mv g ax)) v 2) ∧ Gp (ab (tu θ (mv g ax)) w)} ∩ Ioc 0 (Real.pi / 2)) ≤
      F5 (cr ![w, u, v] g) + F5 (cr ![w, v, u] g) := by
  have he := on_mv g ax_on
  have sum := bessel (triple hu hv hw uv uw vw) he
  have swap : {θ | (Top (tu θ (mv g ax)) u 2 ∧ Top (tu θ (mv g ax)) v 2) ∧ Gp (ab (tu θ (mv g ax)) w)} =
      {θ | (Top (tu θ (mv g ax)) v 2 ∧ Top (tu θ (mv g ax)) u 2) ∧ Gp (ab (tu θ (mv g ax)) w)} := by
    ext; exact and_congr_left fun _ => and_comm
  have key : ∀ {u v : E}, ‖u‖ = 1 → ‖v‖ = 1 → ⟪v, w⟫_ℝ = 0 → ⟪u, mv g ax 2⟫_ℝ ^ 2 + ⟪v, mv g ax 2⟫_ℝ ^ 2 + ⟪w, mv g ax 2⟫_ℝ ^ 2 = 1 →
      |⟪v, mv g ax 2⟫_ℝ| ≤ |⟪u, mv g ax 2⟫_ℝ| →
      volume ({θ | (Top (tu θ (mv g ax)) u 2 ∧ Top (tu θ (mv g ax)) v 2) ∧ Gp (ab (tu θ (mv g ax)) w)} ∩ Ioc 0 (Real.pi / 2)) ≤ F5 (cr ![w, u, v] g) :=
    fun {u v} hu hv vw sum l => by
      have c : F5 (cr ![w, u, v] g) = if |⟪u, mv g ax 2⟫_ℝ| = 0 then ∞ else if |⟪v, mv g ax 2⟫_ℝ| ≤ |⟪u, mv g ax 2⟫_ℝ| then
        (if 3 * |⟪w, mv g ax 2⟫_ℝ| ^ 2 < 1 then ENNReal.ofReal (L (U |⟪w, mv g ax 2⟫_ℝ|) (M |⟪v, mv g ax 2⟫_ℝ|)
          (Real.arctan (|⟪w, mv g ax 2⟫_ℝ| * (|⟪v, mv g ax 2⟫_ℝ| / |⟪u, mv g ax 2⟫_ℝ|)))) else 0) else 0 := rfl
      by_cases u0 : ⟪u, mv g ax 2⟫_ℝ = 0
      · rw [c, u0, abs_zero, ite_eq_left rfl]; exact le_top
      rw [c, ite_eq_right (by rwa [abs_eq_zero]), ite_eq_left l]
      exact spin_flag he hu hv hw vw sum u0 l
  rcases le_total |⟪v, mv g ax 2⟫_ℝ| |⟪u, mv g ax 2⟫_ℝ| with l | l
  · exact (key hu hv vw sum l).trans le_self_add
  · rw [swap]; exact (key hv hu uw (by linarith) l).trans le_add_self

/-- The mean over the third axis does not depend on the triple. -/
theorem mean_cr {y : Fin 3 → E} (hy : Orthonormal ℝ y) {F : (Fin 3 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (cr y g) ∂nu = ∫⁻ p, F (ab ax p) ∂bm := third_axis hy hF

end

/-- Any two orthogonal unit vectors have a common unit perpendicular. -/
theorem ex_third {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (uv : ⟪u, v⟫_ℝ = 0) : ∃ w : E, ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0 ∧ ⟪v, w⟫_ℝ = 0 := by
  let w : E := WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have i : ∀ x y : E, ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y => by
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have w0 : w 0 = u 1 * v 2 - u 2 * v 1 := rfl
  have w1 : w 1 = u 2 * v 0 - u 0 * v 2 := rfl
  have w2 : w 2 = u 0 * v 1 - u 1 * v 0 := rfl
  have a : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by rw [← i, real_inner_self_eq_norm_sq, hu]; norm_num
  have b : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by rw [← i, real_inner_self_eq_norm_sq, hv]; norm_num
  rw [i] at uv
  refine ⟨w, ?_, by rw [i, w0, w1, w2]; ring, by rw [i, w0, w1, w2]; ring⟩
  have : ‖w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, i, w0, w1, w2]
    linear_combination (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * a + b - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * uv
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

theorem top_unit {e : Fin 3 → E} {u : E} (hu : u ≠ 0) {i : Fin 3} : Top e (nz u) i ↔ Top e u i := by unfold IndependentHoles.Top; rw [ab_nz' e hu]

/-- Nothing is added above `1/√2`. -/
theorem P_range : ∫ s in Ioo (0 : ℝ) 1, M s * A s = ∫ s in Ioo (0 : ℝ) √(1 / 2), M s * A s := by
  have c1 : √(1 / 2 : ℝ) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioo (Ioo_subset_Ioo_right c1) fun s hs => ?_
  have h : √(1 / 2) ≤ s := not_lt.1 fun k => hs.2 ⟨hs.1.1, k⟩
  have h2 := (Real.sqrt_le_left hs.1.1.le).1 h
  unfold A; rw [ite_eq_right (by linarith), mul_zero]

/-- **062c section 3**: the chance of a conflict is at most `2P + q`. -/
theorem edge_bound {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) {u' v' : E} (hu' : u' ≠ 0) (hv' : v' ≠ 0) (h' : ⟪u', v'⟫_ℝ = 0) :
    μ.real {e | Same e u' v'} ≤ 2 * (24 / Real.pi ^ 2 * ∫ s in Ioo (0 : ℝ) √(1 / 2), M s * A s) +
      24 / Real.pi ^ 2 * ∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (Real.pi / 4),
        (if 2 * ha z.1 z.2 ^ 2 < 1 then H (ha z.1 z.2) (hb z.1 z.2) z.1 else 0) := by
  rw [← P_range]
  change _ ≤ _ + 24 / Real.pi ^ 2 * ∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (Real.pi / 4), q0 z
  have := hμ.prob
  have T := Real.pi_pos
  have same : {e : Fin 3 → E | Same e u' v'} = {e | Same e (nz u') (nz v')} := by
    ext e; exact exists_congr fun i => and_congr (top_unit hu').symm (top_unit hv').symm
  rw [same]
  have hu := nz_norm hu'
  have hv := nz_norm hv'
  have uv : ⟪nz u', nz v'⟫_ℝ = 0 := nz_orth h'
  generalize nz u' = u at hu uv ⊢
  generalize nz v' = v at hv uv ⊢
  obtain ⟨w, hw, uw, vw⟩ := ex_third hu hv uv
  have vu := (real_inner_comm u v).trans uv
  have wu := (real_inner_comm u w).trans uw
  have wv := (real_inner_comm v w).trans vw
  have mΩ := IndependentHoles.meas_same u v
  have e1 := haar_eq hμ mΩ fun e => exists_congr fun i => and_congr top_neg top_neg
  let N := nu {g | Top (mv g ax) u 2 ∧ Top (mv g ax) v 2}
  have e2 : nu {g | mv g ax ∈ {e : Fin 3 → E | Same e u v}} ≤ 3 * N := by
    have : {g | mv g ax ∈ {e : Fin 3 → E | Same e u v}} = ⋃ i, {g | Top (mv g ax) u i ∧ Top (mv g ax) v i} := by ext; simp [Same]
    rw [this]
    refine (measure_iUnion_le _).trans (le_of_eq ?_)
    rw [tsum_fintype, Finset.sum_congr rfl fun i _ => ?_, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; · rfl
    have := index_free (fun _ _ => True) (u := u) (v := v) (w := w) (fun _ _ => Iff.rfl) MeasurableSet.univ i
    simpa using this
  have e3 : ENNReal.ofReal (Real.pi / 2) * N ≤ 2 * ∫⁻ p, F1 (ab ax p) ∂bm + 2 * ∫⁻ p, F3 (ab ax p) ∂bm := by
    have s := spin (meas_both u v 2) (T := Real.pi / 2) (by linarith)
    refine (le_of_eq s).trans ((lintegral_mono fun g => both_le hu hv hw uv uw vw g).trans (le_of_eq ?_))
    rw [add_cr meas_F3, add_cr meas_F3, add_cr meas_F1,
      mean_cr (triple hw hu hv wu wv uv) meas_F1, mean_cr (triple hw hv hu wv wu vu) meas_F1, mean_cr (triple hv hu hw vu vw uw) meas_F3,
      mean_cr (triple hu hv hw uv uw vw) meas_F3]
    ring
  set Q := ∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (Real.pi / 4), q0 z with hQ'
  set P := ∫ s in Ioo (0 : ℝ) 1, M s * A s with hP'
  have Q0 : 0 ≤ Q := integral_nonneg fun z => by simp only [q0, Pi.zero_apply]; split_ifs; exacts [H_nonneg _ _ _, le_rfl]
  have P0 : 0 ≤ P := integral_nonneg fun s => mul_nonneg (M_bounds s).1 (A_bounds s).1
  have Nt : N ≠ ∞ := measure_ne_top _ _
  have e4 : Real.pi / 2 * N.toReal ≤ 2 * (2 / Real.pi * Q) + 2 * (2 / Real.pi * (2 * P)) := by
    have h : ENNReal.ofReal (Real.pi / 2) * N ≤ ENNReal.ofReal (2 * (2 / Real.pi * Q) + 2 * (2 / Real.pi * (2 * P))) := by
      refine e3.trans ?_
      rw [int_F1, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (q := 2 / Real.pi * Q) (show (0 : ℝ) ≤ 2 by norm_num),
        ENNReal.ofReal_mul (q := 2 / Real.pi * (2 * P)) (show (0 : ℝ) ≤ 2 by norm_num),
        ENNReal.ofReal_mul (q := Q) (show 0 ≤ 2 / Real.pi by positivity), ENNReal.ofReal_mul (q := 2 * P) (show 0 ≤ 2 / Real.pi by positivity), show ENNReal.ofReal 2 = 2 by norm_num]
      exact add_le_add le_rfl (mul_le_mul_right int_F3 _)
    rw [← ENNReal.ofReal_toReal Nt, ← ENNReal.ofReal_mul (by linarith)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have e5 : μ.real {e : Fin 3 → E | Same e u v} ≤ 3 * N.toReal := by
    unfold Measure.real
    rw [e1]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) Nt) e2
    rwa [ENNReal.toReal_mul] at this
  have e6 : 3 * N.toReal ≤ 24 / Real.pi ^ 2 * Q + 2 * (24 / Real.pi ^ 2 * P) := by
    have := mul_le_mul_of_nonneg_left e4 (show 0 ≤ 6 / Real.pi by positivity)
    have a1 : 6 / Real.pi * (Real.pi / 2 * N.toReal) = 3 * N.toReal := by field_simp; ring
    have a2 : 6 / Real.pi * (2 * (2 / Real.pi * Q) + 2 * (2 / Real.pi * (2 * P))) = 24 / Real.pi ^ 2 * Q + 2 * (24 / Real.pi ^ 2 * P) := by
      field_simp; ring
    rwa [a1, a2] at this
  linarith

theorem edgeChance (hP : IntegralP) (hQ : IntegralQ) : EdgeChance := fun _ hμ _ _ hu hv h => by
  have := edge_bound hμ hu hv h
  unfold IntegralP at hP; unfold IntegralQ at hQ
  linarith

/-- **062f section 3**: the chance of a flagged conflict. -/
theorem flag_bound {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) {u' v' w' : E} (hu' : u' ≠ 0) (hv' : v' ≠ 0) (hw' : w' ≠ 0)
    (h1 : ⟪u', v'⟫_ℝ = 0) (h2 : ⟪w', u'⟫_ℝ = 0) (h3 : ⟪w', v'⟫_ℝ = 0) :
    μ.real {e | Same e u' v' ∧ Gp (ab e w')} ≤ 24 / Real.pi ^ 2 * ∫ z in Ioo (0 : ℝ) (1 / √3) ×ˢ Ioo (0 : ℝ) 1,
      L (U z.1) (M (√(1 - z.1 ^ 2) * (z.2 / √(1 + z.2 ^ 2)))) (Real.arctan (z.1 * z.2)) / (1 + z.2 ^ 2) := by
  change _ ≤ 24 / Real.pi ^ 2 * ∫ z in Ioo (0 : ℝ) (1 / √3) ×ˢ Ioo (0 : ℝ) 1, f0 z
  have := hμ.prob
  have T := Real.pi_pos
  have same : {e : Fin 3 → E | Same e u' v' ∧ Gp (ab e w')} = {e | Same e (nz u') (nz v') ∧ Gp (ab e (nz w'))} := by
    ext e; exact and_congr (exists_congr fun i => and_congr (top_unit hu').symm (top_unit hv').symm) (by rw [ab_nz' e hw'])
  rw [same]
  have hu := nz_norm hu'
  have hv := nz_norm hv'
  have hw := nz_norm hw'
  have uv : ⟪nz u', nz v'⟫_ℝ = 0 := nz_orth h1
  have wu : ⟪nz w', nz u'⟫_ℝ = 0 := nz_orth h2
  have wv : ⟪nz w', nz v'⟫_ℝ = 0 := nz_orth h3
  generalize nz u' = u at *
  generalize nz v' = v at *
  generalize nz w' = w at *
  have vu := (real_inner_comm u v).trans uv
  have uw := (real_inner_comm w u).trans wu
  have vw := (real_inner_comm w v).trans wv
  have mG := IndependentHoles.meas_gp w
  have mΩ := (IndependentHoles.meas_same u v).inter mG
  have e1 := haar_eq hμ mΩ fun e => and_congr (exists_congr fun i => and_congr top_neg top_neg) gp_neg
  let N := nu {g | (Top (mv g ax) u 2 ∧ Top (mv g ax) v 2) ∧ Gp (ab (mv g ax) w)}
  have e2 : nu {g | mv g ax ∈ {e : Fin 3 → E | Same e u v} ∩ {e | Gp (ab e w)}} ≤ 3 * N := by
    have : {g | mv g ax ∈ {e : Fin 3 → E | Same e u v} ∩ {e | Gp (ab e w)}} = ⋃ i, {g | (Top (mv g ax) u i ∧ Top (mv g ax) v i) ∧ Gp (ab (mv g ax) w)} := by
      ext; simp [Same]
    rw [this]
    refine (measure_iUnion_le _).trans (le_of_eq ?_)
    rw [tsum_fintype, Finset.sum_congr rfl fun i _ => ?_, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; · rfl
    exact index_free (fun w e => Gp (ab e w)) (fun σ e => ⟨fun h i => by have := h (σ.symm i); simpa [ab] using this, fun h i => h (σ i)⟩) mG i
  have e3 : ENNReal.ofReal (Real.pi / 2) * N ≤ 2 * ∫⁻ p, F5 (ab ax p) ∂bm := by
    have s := spin ((meas_both u v 2).inter mG) (T := Real.pi / 2) (by linarith)
    refine (le_of_eq s).trans ((lintegral_mono fun g => flag_le hu hv hw uv uw vw g).trans (le_of_eq ?_))
    rw [add_cr meas_F5, mean_cr (triple hw hu hv wu wv uv) meas_F5, mean_cr (triple hw hv hu wv wu vu) meas_F5]
    ring
  set Q := ∫ z in Ioo (0 : ℝ) (1 / √3) ×ˢ Ioo (0 : ℝ) 1, f0 z with hQ'
  have Q0 : 0 ≤ Q := integral_nonneg fun z => by
    simp only [f0, Pi.zero_apply]; exact div_nonneg (L_nonneg _ _ _) (by positivity)
  have Nt : N ≠ ∞ := measure_ne_top _ _
  have e4 : Real.pi / 2 * N.toReal ≤ 2 * (2 / Real.pi * Q) := by
    have h : ENNReal.ofReal (Real.pi / 2) * N ≤ ENNReal.ofReal (2 * (2 / Real.pi * Q)) := by
      refine e3.trans (le_of_eq ?_)
      rw [int_F5, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity), show ENNReal.ofReal 2 = 2 by norm_num]
    rw [← ENNReal.ofReal_toReal Nt, ← ENNReal.ofReal_mul (by linarith)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have e5 : μ.real {e : Fin 3 → E | Same e u v ∧ Gp (ab e w)} ≤ 3 * N.toReal := by
    unfold Measure.real
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) Nt) (e1.le.trans e2)
    rwa [ENNReal.toReal_mul] at this
  have e6 : 3 * N.toReal ≤ 24 / Real.pi ^ 2 * Q := by
    have := mul_le_mul_of_nonneg_left e4 (show 0 ≤ 6 / Real.pi by positivity)
    have a1 : 6 / Real.pi * (Real.pi / 2 * N.toReal) = 3 * N.toReal := by field_simp; ring
    have a2 : 6 / Real.pi * (2 * (2 / Real.pi * Q)) = 24 / Real.pi ^ 2 * Q := by field_simp; ring
    rwa [a1, a2] at this
  linarith

theorem flagChance (hF : IntegralF) : FlagChance := fun _ hμ _ _ _ hu hv hw h1 h2 h3 => by
  have := flag_bound hμ hu hv hw h1 h2 h3
  unfold IntegralF at hF
  linarith

/-- **062f from the certified integrals.** -/
theorem through30 (hP : IntegralP) (hQ : IntegralQ) (hF : IntegralF) : IndependentHoles.Through30 :=
  IndependentHoles.through30 (edgeChance hP hQ) (flagChance hF)
theorem through77 (hP : IntegralP) (hQ : IntegralQ) (hF : IntegralF) : IndependentHoles.Through77 :=
  IndependentHoles.through77 (edgeChance hP hQ) (flagChance hF)

/-- **062g**: only the third constant is still a statement about chances. -/
theorem through31 (hP : IntegralP) (hQ : IntegralQ) (hF : IntegralF) (B : IndependentHoles.BridgeChance) : IndependentHoles.Through31 :=
  IndependentHoles.through31 (edgeChance hP hQ) (flagChance hF) B

end GapIntegrals
