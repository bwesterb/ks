import HighMultiplicity.Main
import ThreeForced.Main

/-!
# A double cap cut by a plane through the centre

`Cut a b z T`: height `|⟪p,a⟫| ≥ z ‖p‖` about `a`, and azimuth quotient `⟪p,b⟫/⟪p,a⟫ ≥ T`.  `cut_le`: its measure is at most
`10⁷ (arctan (s/T) - z arctan (s/(z T))) / π` with `s² = 1 - (1 + T²) z²` (an equality; only this side is needed).
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace VirtualContact

open TriangleRules (E)
open StarBases Polygon Mates
open Independent (ht an)
open HighMultiplicity (mass_iso mass_union_eq)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg)
open PatternRule (dir dir_real)

/-- The double cap `|⟪p,a⟫| ≥ z ‖p‖`, cut at `⟪p,b⟫ / ⟪p,a⟫ ≥ T`. -/
def Cut (a b : E) (z T : ℝ) : Set E := {p | z ^ 2 * ‖p‖ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 ∧ T * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ}

/-- The half-width of the slice of the cut cap at the height `z`. -/
noncomputable def wd (T z : ℝ) : ℝ := Real.arctan (√(1 - (1 + T ^ 2) * z ^ 2) / z / T)

/-- An antiderivative of `wd T`. -/
noncomputable def FF (T z : ℝ) : ℝ := z * wd T z - Real.arctan (√(1 - (1 + T ^ 2) * z ^ 2) / T)

variable {T : ℝ}

lemma hasDerivAt_FF (hT : 0 < T) {z : ℝ} (h0 : 0 < z) (h1 : (1 + T ^ 2) * z ^ 2 < 1) : HasDerivAt (FF T) (wd T z) z := by
  have p : (0:ℝ) < 1 - (1 + T ^ 2) * z ^ 2 := by linarith
  have hs : HasDerivAt (fun z : ℝ => √(1 - (1 + T ^ 2) * z ^ 2)) (-((1 + T ^ 2) * z) / √(1 - (1 + T ^ 2) * z ^ 2)) z := by
    have h : HasDerivAt (fun z : ℝ => 1 - (1 + T ^ 2) * z ^ 2) (-(2 * (1 + T ^ 2) * z)) z := by
      have := ((hasDerivAt_pow 2 z).const_mul (1 + T ^ 2)).const_sub 1
      convert this using 1; push_cast; ring
    convert h.sqrt p.ne' using 1; field_simp
  have hq := ((hs.div (hasDerivAt_id z) h0.ne').div_const T).arctan
  have hF := ((hasDerivAt_id z).mul hq).sub (hs.div_const T).arctan
  have sp := Real.sqrt_pos.2 p
  have sq := Real.sq_sqrt p.le
  refine hF.congr_deriv ?_
  set s := √(1 - (1 + T ^ 2) * z ^ 2) with hs'
  have e2 : (0:ℝ) < 1 - z ^ 2 := by nlinarith [mul_pos (pow_pos hT 2) (pow_pos h0 2)]
  have e3 : z ^ 2 * T ^ 2 + s ^ 2 = 1 - z ^ 2 := by rw [sq]; ring
  have e1 : T ^ 2 + s ^ 2 = (1 + T ^ 2) * (1 - z ^ 2) := by rw [sq]; ring
  have k1 : 1 / (1 + (s / z / T) ^ 2) = z ^ 2 * T ^ 2 / (1 - z ^ 2) := by rw [← e3]; field_simp
  have k2 : 1 / (1 + (s / T) ^ 2) = T ^ 2 / ((1 + T ^ 2) * (1 - z ^ 2)) := by rw [← e1]; field_simp
  have k3 : -((1 + T ^ 2) * z) / s * z - s = -1 / s := by field_simp; linarith
  simp only [id, Pi.div_apply]
  rw [k1, k2, mul_one, k3]
  unfold wd
  rw [← hs']
  have : (0:ℝ) < 1 + T ^ 2 := by positivity
  field_simp
  ring

lemma continuousOn_wd {l r : ℝ} (h0 : 0 < l) : ContinuousOn (wd T) (Icc l r) := by
  unfold wd
  refine Real.continuous_arctan.comp_continuousOn (ContinuousOn.div_const (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) _)
  intro z hz; exact (h0.trans_le hz.1).ne'

lemma integral_wd (hT : 0 < T) {l r : ℝ} (h0 : 0 < l) (h1 : l ≤ r) (h2 : (1 + T ^ 2) * r ^ 2 = 1) :
    ∫ z in l..r, wd T z = - FF T l := by
  have c := continuousOn_wd (T := T) (r := r) h0
  have cF : ContinuousOn (FF T) (Icc l r) := by
    unfold FF
    exact (continuousOn_id.mul c).sub (Real.continuous_arctan.comp_continuousOn (by fun_prop))
  have i : IntervalIntegrable (wd T) volume l r := ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le h1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1 cF (fun z hz => hasDerivAt_FF hT
      (h0.trans hz.1) ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hz.2 (h0.trans hz.1).le two_ne_zero) (by positivity)).trans_eq h2)) i]
  have : FF T r = 0 := by unfold FF wd; rw [h2]; simp
  rw [this, zero_sub]

lemma measurable_Cut (a b : E) (z T : ℝ) : MeasurableSet (Cut a b z T) := by
  unfold Cut; rw [ofPred_and]
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))

/-- **The measure of a cut double cap.** -/
theorem cut_le {a b c : E} (h : Frame a b c) (hT : 0 < T) {z s : ℝ} (z0 : 0 < z) (s0 : 0 ≤ s) (e : s ^ 2 + (1 + T ^ 2) * z ^ 2 = 1) :
    mass (Cut a b z T) ≤ 10 ^ 7 / Real.pi * (Real.arctan (s / T) - z * Real.arctan (s / z / T)) := by
  have hπ := Real.pi_pos
  set r := (√(1 + T ^ 2))⁻¹ with hr
  have q0 : 0 < 1 + T ^ 2 := by positivity
  have r0 : 0 < r := by positivity
  have r2 : (1 + T ^ 2) * r ^ 2 = 1 := by rw [hr, inv_pow, Real.sq_sqrt q0.le]; field_simp
  have zr : z ≤ r := by
    refine le_of_sq_le_sq ?_ r0.le
    have : (1 + T ^ 2) * z ^ 2 ≤ (1 + T ^ 2) * r ^ 2 := by rw [r2]; nlinarith
    exact le_of_mul_le_mul_left this q0
  -- the half with `⟪p,a⟫ > 0`
  set A : Set E := {p | 0 < ⟪p, a⟫_ℝ ∧ p ∈ Cut a b z T} with hA
  have b1 : sh A ≤ 1 / (4 * Real.pi) * ∫ y in z..r, 2 * wd T y := by
    refine Islands.sh_slices h (P := {q | (z ≤ q.1 ∧ q.1 ≤ r) ∧ -wd T q.1 ≤ q.2 ∧ q.2 ≤ wd T q.1}) ?_ zr
      (continuousOn_const.mul (continuousOn_wd z0)) (fun y hy => ?_) (fun q hq => hq.1) (fun y hy => ?_) fun p hp => ?_
    · have : Measurable (wd T) := by unfold wd; fun_prop
      have m2 : Measurable fun q : ℝ × ℝ => wd T q.1 := this.comp measurable_fst
      rw [ofPred_and, ofPred_and, ofPred_and]
      exact ((measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))).inter
        ((measurableSet_le m2.neg (by fun_prop)).inter (measurableSet_le (by fun_prop) m2))
    · have : 0 ≤ wd T y := Real.arctan_nonneg.2 (div_nonneg (div_nonneg (Real.sqrt_nonneg _) (z0.le.trans hy.1)) hT.le)
      linarith
    · refine (measure_mono (t := Icc (-wd T y) (wd T y)) fun x hx => hx.2).trans ?_
      rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · obtain ⟨a0, h1, h2⟩ := hp
      refine ⟨a0, ?_⟩
      have p0 : p ≠ 0 := by rintro rfl; simp at a0
      have np := norm_pos_iff.2 p0
      obtain ⟨e1, e2⟩ := Independent.polar_an h p0
      have ea : ⟪p, a⟫_ℝ = ‖p‖ * ht a p := by unfold Independent.ht; field_simp
      have t0 : 0 < ht a p := div_pos a0 np
      set t := ht a p
      set η := an b c p with hη
      have t1 : z ≤ t := by
        rw [ea] at h1
        refine le_of_sq_le_sq ?_ t0.le
        have : ‖p‖ ^ 2 * z ^ 2 ≤ ‖p‖ ^ 2 * t ^ 2 := by linarith
        exact le_of_mul_le_mul_left this (by positivity)
      have k : T * t ≤ √(1 - t ^ 2) * Real.cos η := by
        rw [ea, e1] at h2
        have : ‖p‖ ^ 2 * t * (T * t) ≤ ‖p‖ ^ 2 * t * (√(1 - t ^ 2) * Real.cos η) := by linarith
        exact le_of_mul_le_mul_left this (by positivity)
      have Tt : 0 < T * t := by positivity
      have ρ0 : 0 < √(1 - t ^ 2) := by
        rcases (Real.sqrt_nonneg (1 - t ^ 2)).lt_or_eq with h | h
        · exact h
        · rw [← h] at k; simp at k; linarith
      have cη : 0 < Real.cos η := by
        by_contra hn; have := mul_nonpos_of_nonneg_of_nonpos ρ0.le (not_lt.1 hn); linarith
      have ρ2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (Real.sqrt_pos.1 ρ0).le
      have k2 : (T * t) ^ 2 ≤ (1 - t ^ 2) * Real.cos η ^ 2 := by
        rw [← ρ2, ← mul_pow]; exact pow_le_pow_left₀ Tt.le k 2
      have c1 : Real.cos η ^ 2 ≤ 1 := Real.cos_sq_le_one η
      have tr : (1 + T ^ 2) * t ^ 2 ≤ 1 := by
        have : 0 < 1 - t ^ 2 := Real.sqrt_pos.1 ρ0
        nlinarith
      have tr' : t ≤ r := by
        refine le_of_sq_le_sq ?_ r0.le
        have : (1 + T ^ 2) * t ^ 2 ≤ (1 + T ^ 2) * r ^ 2 := by rw [r2]; exact tr
        exact le_of_mul_le_mul_left this q0
      -- the azimuth
      have η1 : |η| < Real.pi / 2 := by
        have l1 : |η| ≤ Real.pi := Complex.abs_arg_le_pi _
        by_contra hn
        have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hn) (by linarith)
        rw [Real.cos_abs] at this; linarith
      have tn : Real.tan |η| ≤ √(1 - (1 + T ^ 2) * t ^ 2) / t / T := by
        have ca : 0 < Real.cos |η| := by rw [Real.cos_abs]; exact cη
        have s1 : 0 ≤ Real.sin |η| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
        rw [Real.tan_eq_sin_div_cos, div_div, div_le_div_iff₀ ca (by positivity)]
        refine le_of_sq_le_sq ?_ (by positivity)
        have s2 := Real.sin_sq_add_cos_sq |η|
        rw [Real.cos_abs] at s2 ⊢
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        have : Real.sin |η| ^ 2 = 1 - Real.cos η ^ 2 := by linarith
        rw [this]; nlinarith
      have ab : |η| ≤ wd T t := by
        rw [← Real.arctan_tan (x := |η|) (by linarith [abs_nonneg η]) η1]
        exact Real.arctan_strictMono.monotone tn
      exact ⟨⟨t1, tr'⟩, (abs_le.1 ab).1, (abs_le.1 ab).2⟩
  have b2 : ∫ y in z..r, 2 * wd T y = 2 * (Real.arctan (s / T) - z * Real.arctan (s / z / T)) := by
    rw [intervalIntegral.integral_const_mul, integral_wd hT z0 zr r2]
    have : √(1 - (1 + T ^ 2) * z ^ 2) = s := by
      rw [show 1 - (1 + T ^ 2) * z ^ 2 = s ^ 2 by linarith, Real.sqrt_sq s0]
    unfold FF wd; rw [this]; ring
  rw [b2] at b1
  -- both halves
  have sub : Cut a b z T ⊆ (A ∪ {p | -p ∈ A}) ∪ {p | ⟪p, a⟫_ℝ = 0} := by
    intro p hp
    rcases lt_trichotomy (⟪p, a⟫_ℝ) 0 with h0 | h0 | h0
    · refine Or.inl (Or.inr ⟨by rw [inner_neg_left]; linarith, ?_, ?_⟩)
      · rw [norm_neg, inner_neg_left, neg_sq]; exact hp.1
      · rw [inner_neg_left, inner_neg_left, neg_sq, neg_mul_neg]; exact hp.2
    · exact Or.inr h0
    · exact Or.inl (Or.inl ⟨h0, hp⟩)
  have an0 : a ≠ 0 := by rintro rfl; simpa using h.na
  have m1 := (sh_mono sub).trans ((sh_union_le _ _).trans (add_le_add_left (sh_union_le _ _) _))
  rw [sh_neg, sh_plane an0] at m1
  unfold mass; rw [dir_real]
  calc (10:ℝ) ^ 7 * sh (Cut a b z T) ≤ 10 ^ 7 * (1 / (4 * Real.pi) * (2 * (Real.arctan (s / T) - z * Real.arctan (s / z / T))) * 2) := by
        gcongr; linarith
    _ = _ := by field_simp; ring

end VirtualContact
