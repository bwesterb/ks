import NegativeSixth.Symmetry

/-! # Inequality (3), second part: the constant, exact -/

open MeasureTheory Set
open scoped InnerProductSpace
open TriangleRules Classical

namespace NegativeSixth

open PatternRule (dir)
open Polygon (Frame)
open ThirtyFiveContacts (pnt pnt_inner measurable_pnt)
open Independent (ht an measurable_ht measurable_an)

variable {a b c : E}

/-! ### Integrals in height and azimuth -/

theorem mean_real (h : Frame a b c) {g : E → ℝ} (mg : Measurable g) {C : ℝ} (hC : ∀ p, ‖g p‖ ≤ C) (hg : ∀ (r : ℝ) p, r ≠ 0 → g (r • p) = g p) :
    IntegrableOn (fun s => ∫ t in Ioo (0:ℝ) 1, g (pnt a b c t s)) (Ioo (-Real.pi) Real.pi) ∧
    ∫ p, g p ∂dir = 1 / (2 * Real.pi) * ∫ s in Ioo (-Real.pi) Real.pi, ∫ t in Ioo (0:ℝ) 1, g (pnt a b c t s) := by
  have hπ := Real.pi_pos
  have mm : Measurable fun p : E => (ht a p, an b c p) := (measurable_ht a).prodMk (measurable_an b c)
  let A : Set E := {p | 0 < ⟪p, a⟫_ℝ}
  have mA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have ig : Integrable g dir := Integrable.of_bound mg.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have mG : Measurable fun w : ℝ × ℝ => g (pnt a b c w.1 w.2) := mg.comp (measurable_pnt a b c)
  have half : ∫ p, g p ∂dir = 2 * ∫ p in A, g p ∂dir := by
    have s1 := integral_add_compl mA ig
    have s2 : ∫ p in Aᶜ, g p ∂dir = ∫ p in {p : E | -p ∈ A}, g p ∂dir := by
      refine setIntegral_congr_set ?_
      have : ∀ᵐ p ∂dir, ⟪p, a⟫_ℝ ≠ 0 := by rw [ae_iff]; simpa using ThirtyFiveContacts.plane_null (frame_ne h).1
      filter_upwards [this] with p hp
      apply propext
      show ¬(0 < ⟪p, a⟫_ℝ) ↔ 0 < ⟪-p, a⟫_ℝ
      rw [inner_neg_left, not_lt, neg_pos]; exact ⟨fun h => lt_of_le_of_ne h hp, le_of_lt⟩
    have s3 : ∫ p in {p : E | -p ∈ A}, g p ∂dir = ∫ p in A, g p ∂dir := by
      have e : ∀ p, g (-p) = g p := fun p => by rw [← neg_one_smul ℝ, hg _ _ (by norm_num)]
      have := PatternRule.dir_integral (LinearIsometryEquiv.neg ℝ (E := E)) A g
      simpa [e, preimage] using this
    rw [← s1, s2, s3, two_mul]
  have cyl : ∫ p in A, g p ∂dir = 1 / (4 * Real.pi) *
      ∫ w, g (pnt a b c w.1 w.2) ∂(volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [setIntegral_congr_fun mA (g := fun p => g (pnt a b c (ht a p) (an b c p))) fun p hp => ?_]
    · rw [← integral_map (f := fun w : ℝ × ℝ => g (pnt a b c w.1 w.2)) mm.aemeasurable mG.aestronglyMeasurable, OddCycleMean.map_cyl h,
        integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    · have p0 : p ≠ 0 := by rintro rfl; simp [A] at hp
      obtain ⟨e1, e2, e3⟩ := OddCycleMean.pt_eq h p0
      have : p = ‖p‖ • pnt a b c (ht a p) (an b c p) := by
        nth_rw 1 [ThirtyFiveContacts.frame_expand h p]
        unfold pnt; rw [e1, e2, e3, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      show g p = _
      nth_rw 1 [this]
      exact hg _ _ (norm_ne_zero_iff.2 p0)
  have iG : Integrable (fun w : ℝ × ℝ => g (pnt a b c w.1 w.2)) ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
    Integrable.of_bound mG.aestronglyMeasurable C (Filter.Eventually.of_forall fun _ => hC _)
  refine ⟨iG.integral_prod_right, ?_⟩
  rw [half, cyl, integral_prod_symm _ iG]
  field_simp; norm_num

/-! ### The integrand -/

/-- `√(9/8) U·Y` at the height `t`, with `k = cos 4θ`. -/
noncomputable def den (k t : ℝ) : ℝ :=
  (-15 + 63 * k) / 128 + (315 - 819 * k) / 128 * t ^ 2 + (-945 + 1449 * k) / 128 * t ^ 4 + (693 - 693 * k) / 128 * t ^ 6

/-- its primitive in `t` -/
noncomputable def pri (k t : ℝ) : ℝ :=
  (-15 + 63 * k) / 128 * t + (315 - 819 * k) / 384 * t ^ 3 + (-945 + 1449 * k) / 640 * t ^ 5 + (693 - 693 * k) / 896 * t ^ 7

theorem pri_deriv (k t : ℝ) : HasDerivAt (pri k) (den k t) t := by
  have h := ((((hasDerivAt_id t).const_mul ((-15 + 63 * k) / 128)).add ((hasDerivAt_pow 3 t).const_mul ((315 - 819 * k) / 384))).add
    ((hasDerivAt_pow 5 t).const_mul ((-945 + 1449 * k) / 640))).add ((hasDerivAt_pow 7 t).const_mul ((693 - 693 * k) / 896))
  refine h.congr_deriv ?_
  unfold den; push_cast; ring

theorem cos_four (θ : ℝ) : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
  rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring

theorem su_polar {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (θ : ℝ) :
    su t (√(1 - t ^ 2) * Real.cos θ) (√(1 - t ^ 2) * Real.sin θ) = den (Real.cos (4 * θ)) t := by
  have r := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2])
  have s := Real.sin_sq θ
  have s4 : ∀ q : ℝ, q ^ 4 = (q ^ 2) ^ 2 := fun q => by ring
  have s6 : ∀ q : ℝ, q ^ 6 = (q ^ 2) ^ 3 := fun q => by ring
  rw [cos_four]
  unfold su den
  rw [s4 (_ * Real.cos θ), s6 (_ * Real.cos θ), s4 (_ * Real.sin θ), s6 (_ * Real.sin θ), mul_pow _ (Real.cos θ), mul_pow _ (Real.sin θ), r, s]
  ring

/-- `k/√(1+k²)`: the height at which the axis is as strong as a ray of the plane at the azimuth difference `arccos k`. -/
noncomputable def lk (k : ℝ) : ℝ := k / √(1 + k ^ 2)

theorem lk_lt {k t : ℝ} (hk : 0 ≤ k) (ht : 0 < t) : lk k < t ↔ (1 - t ^ 2) * k ^ 2 < t ^ 2 := by
  have w : 0 < √(1 + k ^ 2) := by positivity
  have w2 := Real.sq_sqrt (show 0 ≤ 1 + k ^ 2 by positivity)
  rw [lk, div_lt_iff₀ w, ← sq_lt_sq₀ hk (mul_pos ht w).le, mul_pow, w2]
  constructor <;> intro h <;> linarith

theorem lt_lk {k t : ℝ} (hk : 0 ≤ k) (ht : 0 < t) : t < lk k ↔ t ^ 2 < (1 - t ^ 2) * k ^ 2 := by
  have w : 0 < √(1 + k ^ 2) := by positivity
  have w2 := Real.sq_sqrt (show 0 ≤ 1 + k ^ 2 by positivity)
  rw [lk, lt_div_iff₀ w, ← sq_lt_sq₀ (mul_pos ht w).le hk, mul_pow, w2]
  constructor <;> intro h <;> linarith

theorem lk_mem {k : ℝ} (hk : 0 < k) : 0 < lk k ∧ lk k < 1 := by
  have w : 0 < √(1 + k ^ 2) := by positivity
  refine ⟨div_pos hk w, (div_lt_one w).2 (Real.lt_sqrt_of_sq_lt (by linarith))⟩

/-- The primitives in the azimuth. -/
noncomputable def Gp (X : ℝ) : ℝ := -(3 / 16) * X + 3 / 4 * X ^ 2 - 3 / 5 * X ^ 3 - 3 / 10 * X ^ 4
noncomputable def Gm (X : ℝ) : ℝ := 9 / 640 + 111 / 320 * X - 243 / 320 * X ^ 2 + 3 / 5 * X ^ 3 + 3 / 10 * X ^ 4

noncomputable def Qp (u : ℝ) : ℝ := Real.sin u * Gp (Real.cos u ^ 2) / √(1 + Real.cos u ^ 2) ^ 5
noncomputable def Qm (u : ℝ) : ℝ := Real.sin u * Gm (Real.cos u ^ 2) / √(1 + Real.cos u ^ 2) ^ 5

theorem root_deriv (u : ℝ) : HasDerivAt (fun u => √(1 + Real.cos u ^ 2)) (-(Real.cos u * Real.sin u) / √(1 + Real.cos u ^ 2)) u := by
  have h := (((Real.hasDerivAt_cos u).fun_pow 2).const_add 1).sqrt (by positivity : 1 + Real.cos u ^ 2 ≠ 0)
  refine h.congr_deriv ?_
  have : √(1 + Real.cos u ^ 2) ≠ 0 := by positivity
  field_simp; norm_num; ring

theorem Q_deriv {G : ℝ → ℝ} {G' : ℝ} {k u : ℝ} (hG : HasDerivAt G G' (Real.cos u ^ 2))
    (e : (Real.cos u * G (Real.cos u ^ 2) - 2 * Real.cos u * (1 - Real.cos u ^ 2) * G') * (1 + Real.cos u ^ 2)
        + 5 * Real.cos u * (1 - Real.cos u ^ 2) * G (Real.cos u ^ 2) =
      (-15 + 63 * k) / 128 * Real.cos u * (1 + Real.cos u ^ 2) ^ 3 + (315 - 819 * k) / 384 * Real.cos u ^ 3 * (1 + Real.cos u ^ 2) ^ 2
        + (-945 + 1449 * k) / 640 * Real.cos u ^ 5 * (1 + Real.cos u ^ 2) + (693 - 693 * k) / 896 * Real.cos u ^ 7) :
    HasDerivAt (fun u => Real.sin u * G (Real.cos u ^ 2) / √(1 + Real.cos u ^ 2) ^ 5) (pri k (lk (Real.cos u))) u := by
  have w0 : √(1 + Real.cos u ^ 2) ≠ 0 := by positivity
  have hc : HasDerivAt (fun u => Real.cos u ^ 2) (2 * Real.cos u * (-Real.sin u)) u := by
    have := (Real.hasDerivAt_cos u).fun_pow 2; simpa using this
  have hG2 : HasDerivAt (fun u => G (Real.cos u ^ 2)) (G' * (2 * Real.cos u * (-Real.sin u))) u := hG.comp u hc
  have h := ((Real.hasDerivAt_sin u).fun_mul hG2).fun_div ((root_deriv u).fun_pow 5) (pow_ne_zero 5 w0)
  refine h.congr_deriv ?_
  have w2 := Real.sq_sqrt (show 0 ≤ 1 + Real.cos u ^ 2 by positivity)
  have s2 := Real.sin_sq u
  simp only [pri, lk]
  generalize √(1 + Real.cos u ^ 2) = w at *
  generalize G (Real.cos u ^ 2) = g at *
  generalize Real.cos u = C at *
  generalize Real.sin u = S at *
  have R : (-15 + 63 * k) / 128 * (C / w) + (315 - 819 * k) / 384 * (C / w) ^ 3 + (-945 + 1449 * k) / 640 * (C / w) ^ 5 +
      (693 - 693 * k) / 896 * (C / w) ^ 7 = ((C * g - 2 * C * (1 - C ^ 2) * G') * w ^ 2 + 5 * C * (1 - C ^ 2) * g) / w ^ 7 := by
    rw [w2, e, ← w2]; field_simp
  rw [R, ← s2]
  field_simp; push_cast; ring

theorem Qp_deriv (u : ℝ) : HasDerivAt Qp (pri (Real.cos (4 * u)) (lk (Real.cos u))) u := by
  have hG : ∀ X, HasDerivAt Gp (-(3 / 16) + 3 / 2 * X - 9 / 5 * X ^ 2 - 6 / 5 * X ^ 3) X := fun X => by
    have h := ((((hasDerivAt_id X).const_mul (-(3 / 16))).add ((hasDerivAt_pow 2 X).const_mul (3 / 4))).sub
      ((hasDerivAt_pow 3 X).const_mul (3 / 5))).sub ((hasDerivAt_pow 4 X).const_mul (3 / 10 : ℝ))
    refine h.congr_deriv ?_
    push_cast; ring
  refine Q_deriv (hG _) ?_
  rw [cos_four]; unfold Gp; ring

theorem Qm_deriv (u : ℝ) : HasDerivAt Qm (pri (-Real.cos (4 * u)) (lk (Real.cos u))) u := by
  have hG : ∀ X, HasDerivAt Gm (111 / 320 - 243 / 160 * X + 9 / 5 * X ^ 2 + 6 / 5 * X ^ 3) X := fun X => by
    have h := ((((hasDerivAt_id X).const_mul (111 / 320)).add ((hasDerivAt_pow 2 X).const_mul (-(243 / 320)))).add
      ((hasDerivAt_pow 3 X).const_mul (3 / 5))).add ((hasDerivAt_pow 4 X).const_mul (3 / 10 : ℝ))
    have h := h.const_add (9 / 640)
    refine (h.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun X => ?_)
    simp only [Gm, Pi.add_apply, id]; ring
  refine Q_deriv (hG _) ?_
  rw [cos_four]; unfold Gm; ring

/-! ### One quarter -/

/-- `1_{W₀} U·Y`. -/
noncomputable def gg (a b c : E) (p : E) : ℝ := (W0 a b c).indicator (fun p => ⟪UF a b c, YY p⟫_ℝ) p

theorem gg_smul (a b c : E) {r : ℝ} (hr : r ≠ 0) (p : E) : gg a b c (r • p) = gg a b c p := by
  have r2 : 0 < r ^ 2 := by positivity
  have e : r • p ∈ W0 a b c ↔ p ∈ W0 a b c := by
    rw [W0_iff, W0_iff]; simp only [real_inner_smul_left, ← mul_add, mul_pow]
    rw [show r * ⟪p, b⟫_ℝ * (r * ⟪p, c⟫_ℝ) = r ^ 2 * (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) by ring, mul_div_assoc]
    simp only [mul_pos_iff_of_pos_left r2, mul_lt_mul_iff_right₀ r2]
  by_cases h : p ∈ W0 a b c
  · rw [gg, gg, indicator_of_mem h, indicator_of_mem (e.2 h), YY_smul hr]
  · rw [gg, gg, indicator_of_notMem h, indicator_of_notMem fun q => h (e.1 q)]

theorem gg_meas (a b c : E) : Measurable (gg a b c) :=
  (measurable_const.inner measurable_YY).indicator (mW0 a b c)

theorem gg_bound (h : Frame a b c) (p : E) : ‖gg a b c p‖ ≤ 1 := by
  refine (norm_indicator_le_norm_self _ _).trans ?_
  have n : ‖UF a b c‖ = 1 := by
    have := UF_norm h; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg (UF a b c)]
  have := norm_inner_le_norm (𝕜 := ℝ) (UF a b c) (YY p)
  rw [n, one_mul] at this
  exact this.trans (YY_norm_le p)

/-- The conditions in height and azimuth. -/
def Cd (t C S : ℝ) : Prop := 0 < C * S ∧ (1 - t ^ 2) * C ^ 2 < t ^ 2 ∧ (1 - t ^ 2) * S ^ 2 < t ^ 2 ∧ t ^ 2 < (1 - t ^ 2) * ((C + S) ^ 2 / 2)

theorem gg_pnt (h : Frame a b c) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (θ : ℝ) :
    gg a b c (pnt a b c t θ) = if Cd t (Real.cos θ) (Real.sin θ) then (√(9 / 8))⁻¹ * den (Real.cos (4 * θ)) t else 0 := by
  obtain ⟨i1, i2, i3⟩ := pnt_inner h t θ
  have r0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have r := Real.sq_sqrt r0.le
  have m : pnt a b c t θ ∈ W0 a b c ↔ Cd t (Real.cos θ) (Real.sin θ) := by
    rw [W0_iff, i1, i2, i3, ← mul_add, mul_pow, mul_pow, mul_pow, r,
      show √(1 - t ^ 2) * Real.cos θ * (√(1 - t ^ 2) * Real.sin θ) = √(1 - t ^ 2) ^ 2 * (Real.cos θ * Real.sin θ) by ring, r,
      mul_pos_iff_of_pos_left r0, mul_div_assoc]; rfl
  have e : pnt a b c t θ = pt a b c t (√(1 - t ^ 2) * Real.cos θ) (√(1 - t ^ 2) * Real.sin θ) := rfl
  have n1 : t ^ 2 + (√(1 - t ^ 2) * Real.cos θ) ^ 2 + (√(1 - t ^ 2) * Real.sin θ) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, r]; linear_combination (1 - t ^ 2) * Real.sin_sq_add_cos_sq θ
  have n0 : pnt a b c t θ ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at i1; exact ht.1.ne i1
  split_ifs with hc
  · rw [gg, indicator_of_mem (m.2 hc), e, UF_inner h (e ▸ n0), n1, su_polar ht]; ring
  · rw [gg, indicator_of_notMem fun q => hc (m.1 q)]

/-- The integral over the height. -/
noncomputable def hh (a b c : E) (s : ℝ) : ℝ := ∫ t in Ioo (0:ℝ) 1, gg a b c (pnt a b c t s)

theorem hh_congr (h : Frame a b c) {s s' : ℝ} (e : ∀ t, Cd t (Real.cos s) (Real.sin s) ↔ Cd t (Real.cos s') (Real.sin s'))
    (e4 : Real.cos (4 * s) = Real.cos (4 * s')) : hh a b c s = hh a b c s' :=
  setIntegral_congr_fun measurableSet_Ioo fun t ht => by beta_reduce; rw [gg_pnt h ht, gg_pnt h ht, e4]; simp only [e]

theorem hh_zero (h : Frame a b c) {s : ℝ} (e : ∀ t, ¬Cd t (Real.cos s) (Real.sin s)) : hh a b c s = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [gg_pnt h ht, ite_eq_right (e t)]

theorem half_sum (s : ℝ) : (Real.cos s + Real.sin s) ^ 2 / 2 = Real.cos (Real.pi / 4 - s) ^ 2 := by
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, ← mul_add, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring

theorem hh_val (h : Frame a b c) {s : ℝ} (hs : s ∈ Icc (Real.pi / 8) (Real.pi / 4)) :
    hh a b c s = (√(9 / 8))⁻¹ * (pri (Real.cos (4 * s)) (lk (Real.cos (Real.pi / 4 - s))) - pri (Real.cos (4 * s)) (lk (Real.cos s))) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := hs
  have S0 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have C0 : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have D0 : 0 < Real.cos (Real.pi / 4 - s) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have SC : Real.sin s ≤ Real.cos s := by
    rw [← Real.cos_pi_div_two_sub]; exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have CD : Real.cos s ≤ Real.cos (Real.pi / 4 - s) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  obtain ⟨a0, a1⟩ := lk_mem C0
  obtain ⟨b0, b1⟩ := lk_mem D0
  have ab : lk (Real.cos s) ≤ lk (Real.cos (Real.pi / 4 - s)) := by
    by_contra hn
    have k1 := (lk_lt D0.le a0).1 (not_le.1 hn)
    have k2 := mt (lk_lt C0.le a0).2 (lt_irrefl _)
    exact k2 (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ C0.le CD 2) (by nlinarith)) k1)
  have e : EqOn (fun t => gg a b c (pnt a b c t s)) ((Ioo (lk (Real.cos s)) (lk (Real.cos (Real.pi / 4 - s)))).indicator
      fun t => (√(9 / 8))⁻¹ * den (Real.cos (4 * s)) t) (Ioo 0 1) := by
    intro t ht
    beta_reduce
    have r0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have m : Cd t (Real.cos s) (Real.sin s) ↔ t ∈ Ioo (lk (Real.cos s)) (lk (Real.cos (Real.pi / 4 - s))) := by
      rw [mem_Ioo, lk_lt C0.le ht.1, lt_lk D0.le ht.1, Cd, half_sum]
      refine ⟨fun h => ⟨h.2.1, h.2.2.2⟩, fun h => ⟨mul_pos C0 S0, h.1, ?_, h.2⟩⟩
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S0.le SC 2) r0.le) h.1
    rw [gg_pnt h ht]
    by_cases hc : Cd t (Real.cos s) (Real.sin s)
    · rw [ite_eq_left hc, indicator_of_mem (m.1 hc)]
    · rw [ite_eq_right hc, indicator_of_notMem fun q => hc (m.2 q)]
  rw [hh, setIntegral_congr_fun measurableSet_Ioo e, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.2 (Ioo_subset_Ioo a0.le b1.le), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ab,
    intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => pri_deriv _ t) (Continuous.intervalIntegrable ?_ _ _)
  unfold den; fun_prop

/-- **The integral over the azimuth.** -/
theorem hh_integral (h : Frame a b c) : ∫ s in Ioo (-Real.pi) Real.pi, hh a b c s =
    4 * ((√(9 / 8))⁻¹ * (Qm (Real.pi / 8) + Qp (Real.pi / 8) - Qp (Real.pi / 4))) := by
  have hπ := Real.pi_pos
  obtain ⟨i0, -⟩ := mean_real h (gg_meas a b c) (gg_bound h) fun r p hr => gg_smul a b c hr p
  have i0 : IntegrableOn (hh a b c) (Ioo (-Real.pi) Real.pi) := i0
  have ii : ∀ u v, -Real.pi ≤ u → u ≤ v → v ≤ Real.pi → IntervalIntegrable (hh a b c) volume u v := by
    intro u v h1 h2 h3
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h2]; exact i0.mono_set (Ioo_subset_Ioo h1 h3)
  have p1 : ∀ s, hh a b c (s - Real.pi) = hh a b c s := fun s => by
    refine hh_congr h (fun t => ?_) ?_
    · rw [Real.cos_sub_pi, Real.sin_sub_pi]; unfold Cd; rw [neg_mul_neg, neg_sq, neg_sq, ← neg_add, neg_sq]
    · rw [show 4 * (s - Real.pi) = 4 * s - (2 : ℕ) * (2 * Real.pi) by push_cast; ring, Real.cos_sub_nat_mul_two_pi]
  have p2 : ∀ s, hh a b c (Real.pi / 2 - s) = hh a b c s := fun s => by
    refine hh_congr h (fun t => ?_) ?_
    · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; unfold Cd; rw [mul_comm, add_comm]; tauto
    · rw [show 4 * (Real.pi / 2 - s) = 2 * Real.pi - 4 * s by ring, Real.cos_two_pi_sub]
  have z1 : ∀ s ∈ uIcc (Real.pi / 2) Real.pi, hh a b c s = 0 := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    refine hh_zero h fun t ht => ?_
    have c0 : Real.cos s ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])
    have s0 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) hs.2
    exact absurd ht.1 (mul_nonpos_of_nonpos_of_nonneg c0 s0).not_gt
  have z2 : ∀ s ∈ uIcc 0 (Real.pi / 8), hh a b c s = 0 := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    refine hh_zero h fun t ht => ?_
    have h4 := ht.2.2.2
    rw [half_sum] at h4
    have D0 : 0 ≤ Real.cos (Real.pi / 4 - s) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have CD : Real.cos (Real.pi / 4 - s) ≤ Real.cos s :=
      Real.cos_le_cos_of_nonneg_of_le_pi hs.1 (by linarith [hs.1]) (by linarith [hs.2])
    have r0 : 0 ≤ 1 - t ^ 2 := by
      by_contra hn
      have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hn).le (sq_nonneg (Real.cos (Real.pi / 4 - s)))
      nlinarith [sq_nonneg t]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D0 CD 2) r0
    linarith [ht.2.1]
  have e0 : ∫ s in (-Real.pi)..0, hh a b c s = ∫ s in (0)..Real.pi, hh a b c s := by
    have := intervalIntegral.integral_comp_sub_right (a := 0) (b := Real.pi) (hh a b c) Real.pi
    rw [zero_sub, sub_self] at this
    rw [← this]; simp only [p1]
  have e1 : ∫ s in (Real.pi / 4)..(Real.pi / 2), hh a b c s = ∫ s in (0)..(Real.pi / 4), hh a b c s := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 4) (hh a b c) (Real.pi / 2)
    rw [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at this
    rw [← this]; simp only [p2]
  have e2 : ∫ s in (Real.pi / 2)..Real.pi, hh a b c s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) z1]; simp
  have e3 : ∫ s in (0)..(Real.pi / 8), hh a b c s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) z2]; simp
  have e4 : ∫ s in (Real.pi / 8)..(Real.pi / 4), hh a b c s = (√(9 / 8))⁻¹ * (Qm (Real.pi / 8) + Qp (Real.pi / 8) - Qp (Real.pi / 4)) := by
    have d : ∀ s, HasDerivAt (fun s => (√(9 / 8))⁻¹ * (-Qm (Real.pi / 4 - s) - Qp s))
        ((√(9 / 8))⁻¹ * (pri (Real.cos (4 * s)) (lk (Real.cos (Real.pi / 4 - s))) - pri (Real.cos (4 * s)) (lk (Real.cos s)))) s := by
      intro s
      have k := (Qm_deriv (Real.pi / 4 - s)).comp s ((hasDerivAt_id s).const_sub (Real.pi / 4))
      rw [show 4 * (Real.pi / 4 - s) = Real.pi - 4 * s by ring, Real.cos_pi_sub, neg_neg] at k
      refine ((k.neg.sub (Qp_deriv s)).const_mul (√(9 / 8))⁻¹).congr_deriv (by ring) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => rfl)
    have cn : Continuous fun s => (√(9 / 8))⁻¹ * (pri (Real.cos (4 * s)) (lk (Real.cos (Real.pi / 4 - s))) - pri (Real.cos (4 * s)) (lk (Real.cos s))) := by
      have cl : Continuous lk := continuous_id.div (by fun_prop) fun k => by positivity
      have c1 : Continuous fun s => lk (Real.cos (Real.pi / 4 - s)) := cl.comp (by fun_prop)
      have c2 : Continuous fun s => lk (Real.cos s) := cl.comp (by fun_prop)
      unfold pri; fun_prop
    rw [intervalIntegral.integral_congr (g := fun s => (√(9 / 8))⁻¹ * (pri (Real.cos (4 * s)) (lk (Real.cos (Real.pi / 4 - s))) - pri (Real.cos (4 * s)) (lk (Real.cos s))))
      (fun s hs => hh_val h (by rwa [uIcc_of_le (by linarith)] at hs)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (cn.intervalIntegrable _ _)]
    have q0 : Qm (Real.pi / 4 - Real.pi / 4) = 0 := by unfold Qm; simp
    rw [q0, show Real.pi / 4 - Real.pi / 8 = Real.pi / 8 by ring]; ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (-Real.pi) 0 le_rfl (by linarith) hπ.le) (ii 0 Real.pi (by linarith) hπ.le le_rfl), e0,
    ← intervalIntegral.integral_add_adjacent_intervals (ii 0 (Real.pi / 2) (by linarith) (by linarith) (by linarith)) (ii (Real.pi / 2) Real.pi (by linarith) (by linarith) le_rfl), e2,
    ← intervalIntegral.integral_add_adjacent_intervals (ii 0 (Real.pi / 4) (by linarith) (by linarith) (by linarith)) (ii (Real.pi / 4) (Real.pi / 2) (by linarith) (by linarith) (by linarith)), e1,
    ← intervalIntegral.integral_add_adjacent_intervals (ii 0 (Real.pi / 8) (by linarith) (by linarith) (by linarith)) (ii (Real.pi / 8) (Real.pi / 4) (by linarith) (by linarith) (by linarith)), e3, e4]
  ring

/-! ### The constant -/

theorem cc_eq (h : Frame a b c) : ⟪UF a b c, SS a b c⟫_ℝ = cc := by
  have hπ := Real.pi_pos
  obtain ⟨-, m⟩ := mean_real h (gg_meas a b c) (gg_bound h) fun r p hr => gg_smul a b c hr p
  have m : ∫ p, gg a b c p ∂dir = 1 / (2 * Real.pi) * ∫ s in Ioo (-Real.pi) Real.pi, hh a b c s := m
  have e : ⟪UF a b c, VV (W0 a b c)⟫_ℝ = ∫ p, gg a b c p ∂dir := by
    rw [inner_VV]; unfold gg; rw [integral_indicator (mW0 a b c)]
  have q : Qp (Real.pi / 4) = 0 := by
    unfold Qp Gp; rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have n : (√(9 / 8))⁻¹ = 2 * √2 / 3 := by
    have : √(9 / 8) = 3 / (2 * √2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
      have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      field_simp; nlinarith
    rw [this, inv_div]
  have w : √(1 + Real.cos (Real.pi / 8) ^ 2) ≠ 0 := by positivity
  rw [UF_SS h, e, m, hh_integral h, q, n, cc]
  unfold Qp Qm Gp Gm
  field_simp; ring

theorem cc_ge : 42150 / 10 ^ 6 ≤ cc := by
  have hπ := Real.pi_lt_d4
  have h0 := Real.pi_pos
  have r2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have l2 : 1.41421 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u2 : √2 < 1.41422 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have c2 : Real.cos (Real.pi / 8) ^ 2 = (2 + √2) / 4 := by
    rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have sl : 0.38268 < Real.sin (Real.pi / 8) := by
    rw [Real.sin_pi_div_eight, lt_div_iff₀ (by norm_num)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have w : √(1 + Real.cos (Real.pi / 8) ^ 2) < 1.36146 := by
    rw [c2]; exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num; linarith)
  have w5 : √(1 + Real.cos (Real.pi / 8) ^ 2) ^ 5 ≤ 1.36146 ^ 5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) w.le 5
  have n : 91.69 ≤ 9 + 102 * Real.cos (Real.pi / 8) ^ 2 - 6 * Real.cos (Real.pi / 8) ^ 4 := by
    rw [show Real.cos (Real.pi / 8) ^ 4 = (Real.cos (Real.pi / 8) ^ 2) ^ 2 by ring, c2]; nlinarith
  rw [cc, le_div_iff₀ (by positivity)]
  calc 42150 / 10 ^ 6 * (80 * Real.pi * √(1 + Real.cos (Real.pi / 8) ^ 2) ^ 5) ≤ 42150 / 10 ^ 6 * (80 * 3.1416 * 1.36146 ^ 5) := by gcongr
    _ ≤ 1.41421 * 0.38268 * 91.69 := by norm_num
    _ ≤ _ := by gcongr

theorem inequalityThree : InequalityThree :=
  ⟨fun a b c h => by have := SS_eq h; rw [cc_eq h] at this; exact this, cc_ge⟩

end NegativeSixth
