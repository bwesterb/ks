import LensEstimate.Project
import CapCircles.Cover
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The overlap of two caps

`overlap_ge`: for two unit vectors with the angle `2h ≤ 90°` between them the caps with the sine `r` of the radius overlap in at least the
share `r² cos h Φ(cot ρ tan h) / π` of all directions, `Φ t = 2 ∫_t^1 √(1 - v²) dv` (0 for `t ≥ 1`).
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open TriangleRules

namespace LensEstimate
open Polygon (Frame)
open PatternRule (dir)

/-- `Φ(t) = 2 ∫_t^1 √(1 - v²) dv`; 0 for `t ≥ 1`, because the square root of a negative number is 0. -/
noncomputable def Phi (t : ℝ) : ℝ := 2 * ∫ v in t..1, √(1 - v ^ 2)

/-- The directions at an angle less than `ρ` from the line of the unit vector `d`, `r = sin ρ`. -/
def capR (r : ℝ) (d : E) : Set E := {p | (1 - r ^ 2) * ‖p‖ ^ 2 < ⟪p, d⟫_ℝ ^ 2}

lemma measurable_capR (r : ℝ) (d : E) : MeasurableSet (capR r d) := measurableSet_lt (by fun_prop) (by fun_prop)

lemma capR_smul {r : ℝ} {d : E} (s : ℝ) (p : E) (hs : s ≠ 0) : s • p ∈ capR r d ↔ p ∈ capR r d := by
  have h : 0 < s ^ 2 := by positivity
  show (1 - r ^ 2) * ‖s • p‖ ^ 2 < ⟪s • p, d⟫_ℝ ^ 2 ↔ (1 - r ^ 2) * ‖p‖ ^ 2 < ⟪p, d⟫_ℝ ^ 2
  rw [norm_smul, real_inner_smul_left, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    show (1 - r ^ 2) * (s ^ 2 * ‖p‖ ^ 2) = s ^ 2 * ((1 - r ^ 2) * ‖p‖ ^ 2) by ring]
  exact mul_lt_mul_iff_right₀ h

lemma up_inner {a b c : E} (h : Frame a b c) (q : ℝ × ℝ) : ⟪up a b c q, a⟫_ℝ = √(1 - q.1 ^ 2 - q.2 ^ 2) ∧ ⟪up a b c q, b⟫_ℝ = q.1 ∧
    ⟪up a b c q, c⟫_ℝ = q.2 := by
  have aa := Polygon.inner_self_one h.na
  have bb := Polygon.inner_self_one h.nb
  have cc := Polygon.inner_self_one h.nc
  have ba := (real_inner_comm a b).trans h.ab
  have ca := (real_inner_comm a c).trans h.ac
  have cb := (real_inner_comm b c).trans h.bc
  unfold up
  simp only [inner_add_left, real_inner_smul_left, aa, bb, cc, ba, ca, cb, h.ab, h.ac, h.bc]
  refine ⟨by ring, by ring, by ring⟩

lemma up_norm {a b c : E} (h : Frame a b c) {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1) : ‖up a b c q‖ ^ 2 = 1 := by
  obtain ⟨e1, e2, e3⟩ := up_inner h q
  have := h.norm_sq (up a b c q)
  rw [e1, e2, e3, Real.sq_sqrt (by linarith)] at this
  linarith

/-! ### The region in the tangent plane -/

/-- The projection of the lens. -/
def region (r k C S : ℝ) : Set (ℝ × ℝ) := {q | (|q.1| + k * S) ^ 2 + q.2 ^ 2 * C ^ 2 < r ^ 2 * C ^ 2}

lemma measurable_region (r k C S : ℝ) : MeasurableSet (region r k C S) := measurableSet_lt (by fun_prop) (by fun_prop)

/-- Its area. -/
theorem area_region {r k C S : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) (k0 : 0 ≤ k) (C0 : 0 < C) (C1 : C ≤ 1) (S0 : 0 ≤ S) :
    ENNReal.ofReal (2 * r ^ 2 * C * Phi (k / r * (S / C))) ≤ volume (region r k C S) := by
  let f : ℝ → ℝ := fun x => 2 * √(r ^ 2 - ((x + k * S) / C) ^ 2)
  have cf : Continuous f := by fun_prop
  have slice : ∀ x, volume (Prod.mk x ⁻¹' region r k C S) = ENNReal.ofReal (f |x|) := by
    intro x
    have : Prod.mk x ⁻¹' region r k C S = Ioo (-√(r ^ 2 - ((|x| + k * S) / C) ^ 2)) √(r ^ 2 - ((|x| + k * S) / C) ^ 2) := by
      ext y
      rw [mem_Ioo, ← Real.sq_lt]
      show (|x| + k * S) ^ 2 + y ^ 2 * C ^ 2 < r ^ 2 * C ^ 2 ↔ _
      rw [div_pow, lt_sub_iff_add_lt, ← sub_pos, ← sub_pos (b := y ^ 2 + _)]
      have : r ^ 2 - (y ^ 2 + (|x| + k * S) ^ 2 / C ^ 2) = (r ^ 2 * C ^ 2 - ((|x| + k * S) ^ 2 + y ^ 2 * C ^ 2)) / C ^ 2 := by
        field_simp; ring
      rw [this]
      exact (div_pos_iff_of_pos_right (by positivity)).symm
    rw [this, Real.volume_Ioo]; congr 1; simp only [f]; ring
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_region r k C S)]
  simp only [slice]
  have cg : Continuous fun x : ℝ => f |x| := cf.comp continuous_abs
  have half : ∫ x in (-1:ℝ)..1, f |x| = 2 * ∫ x in (0:ℝ)..1, f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable (-1) 0) (cg.intervalIntegrable 0 1)]
    have e1 : ∫ x in (0:ℝ)..1, f |x| = ∫ x in (0:ℝ)..1, f x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      show f |x| = f x
      rw [abs_of_nonneg hx.1]
    have e2 : ∫ x in (-1:ℝ)..0, f |x| = ∫ x in (0:ℝ)..1, f |x| := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) fun x : ℝ => f |x|
      simp only [abs_neg, neg_zero] at this
      exact this.symm
    rw [e2, e1]; ring
  have val : ∫ x in (0:ℝ)..1, f x = r ^ 2 * C * Phi (k / r * (S / C)) := by
    have e1 : ∀ x, f x = 2 * r * √(1 - (x / (r * C) + k * S / (r * C)) ^ 2) := by
      intro x
      have : r ^ 2 - ((x + k * S) / C) ^ 2 = r ^ 2 * (1 - (x / (r * C) + k * S / (r * C)) ^ 2) := by field_simp
      simp only [f]
      rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq r0.le]; ring
    simp only [e1]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div_add (fun v => √(1 - v ^ 2)) (by positivity : r * C ≠ 0) (k * S / (r * C)), smul_eq_mul, zero_div, zero_add]
    have cs : Continuous fun v : ℝ => √(1 - v ^ 2) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (cs.intervalIntegrable _ 1) (cs.intervalIntegrable 1 _)]
    have big : (1:ℝ) ≤ 1 / (r * C) + k * S / (r * C) := by
      have : (1:ℝ) ≤ 1 / (r * C) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      have : 0 ≤ k * S / (r * C) := by positivity
      linarith
    have z : ∫ v in (1:ℝ)..(1 / (r * C) + k * S / (r * C)), √(1 - v ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun v hv => ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le big] at hv
      exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [hv.1])
    rw [z, add_zero, Phi, show k / r * (S / C) = k * S / (r * C) by field_simp]; ring
  have f0 : ∀ x : ℝ, 0 ≤ f |x| := fun x => by positivity
  calc ENNReal.ofReal (2 * r ^ 2 * C * Phi (k / r * (S / C))) = ENNReal.ofReal (∫ x in (-1:ℝ)..1, f |x|) := by
        rw [half, val]; congr 1; ring
    _ = ∫⁻ x in Ioc (-1:ℝ) 1, ENNReal.ofReal (f |x|) := by
        rw [intervalIntegral.integral_of_le (by norm_num), ofReal_integral_eq_lintegral_ofReal (cg.intervalIntegrable (-1) 1).1 (.of_forall f0)]
    _ ≤ ∫⁻ x, ENNReal.ofReal (f |x|) := setLIntegral_le_lintegral _ _

/-! ### The lens -/

/-- The point halfway between two unit vectors, and the frame along them. -/
theorem midframe {d d' : E} (hd : ‖d‖ = 1) (hd' : ‖d'‖ = 1) (h0 : 0 ≤ ⟪d, d'⟫_ℝ) : ∃ a b c : E, Frame a b c ∧
    d = √((1 + ⟪d, d'⟫_ℝ) / 2) • a + √((1 - ⟪d, d'⟫_ℝ) / 2) • b ∧ d' = √((1 + ⟪d, d'⟫_ℝ) / 2) • a - √((1 - ⟪d, d'⟫_ℝ) / 2) • b := by
  set i := ⟪d, d'⟫_ℝ with hi
  have i1 : i ≤ 1 := by have := real_inner_le_norm d d'; rwa [hd, hd', one_mul] at this
  have dd := Polygon.inner_self_one hd
  have dd' := Polygon.inner_self_one hd'
  have i' : ⟪d', d⟫_ℝ = i := (real_inner_comm d d').trans hi.symm
  have Cp : 0 < √((1 + i) / 2) := Real.sqrt_pos.2 (by linarith)
  have C2 := Real.sq_sqrt (by linarith : 0 ≤ (1 + i) / 2)
  have S2 := Real.sq_sqrt (by linarith : 0 ≤ (1 - i) / 2)
  set C := √((1 + i) / 2)
  set S := √((1 - i) / 2)
  rcases (Real.sqrt_nonneg ((1 - i) / 2)).eq_or_lt with hS | hS
  · have hS : S = 0 := hS.symm
    have i1 : i = 1 := by rw [hS] at S2; linarith
    have C1 : C = 1 := by
      have : C ^ 2 = 1 := by rw [C2, i1]; norm_num
      nlinarith
    have e : d = d' := by
      refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_)
      rw [inner_sub_left, inner_sub_right, inner_sub_right, dd, dd', i', ← hi, i1]; ring
    obtain ⟨o, ho⟩ := CapCircles.exists_frame (p := d) (by rintro rfl; simp at hd)
    rw [hd, inv_one, one_smul] at ho
    refine ⟨d, o 1, o 2, ⟨hd, o.norm_eq_one 1, o.norm_eq_one 2, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [← ho]; exact o.inner_eq_zero (by decide)
    · rw [← ho]; exact o.inner_eq_zero (by decide)
    · exact o.inner_eq_zero (by decide)
    · rw [C1, hS]; simp
    · rw [C1, hS, ← e]; simp
  · have hS : 0 < S := hS
    let a := (2 * C)⁻¹ • (d + d')
    let b := (2 * S)⁻¹ • (d - d')
    have na : ‖a‖ = 1 := by
      have : ⟪a, a⟫_ℝ = 1 := by
        simp only [a, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, dd, dd', i', ← hi]
        field_simp; linarith
      rw [real_inner_self_eq_norm_sq] at this
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [this]; norm_num)
    have nb : ‖b‖ = 1 := by
      have : ⟪b, b⟫_ℝ = 1 := by
        simp only [b, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, dd, dd', i', ← hi]
        field_simp; linarith
      rw [real_inner_self_eq_norm_sq] at this
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [this]; norm_num)
    have ab : ⟪a, b⟫_ℝ = 0 := by
      simp only [a, b, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right, dd, dd', i', ← hi]
      ring
    obtain ⟨c, hc⟩ := Polygon.exists_third na nb ab
    refine ⟨a, b, c, ⟨na, nb, hc.na, ab, (real_inner_comm _ _).trans hc.ab, (real_inner_comm _ _).trans hc.ac⟩, ?_, ?_⟩
    · simp only [a, b, smul_smul]
      rw [show C * (2 * C)⁻¹ = 1 / 2 by field_simp, show S * (2 * S)⁻¹ = 1 / 2 by field_simp]
      module
    · simp only [a, b, smul_smul]
      rw [show C * (2 * C)⁻¹ = 1 / 2 by field_simp, show S * (2 * S)⁻¹ = 1 / 2 by field_simp]
      module

/-- **The overlap of two caps** of the same radius `ρ`, `r = sin ρ`. -/
theorem overlap_ge {d d' : E} (hd : ‖d‖ = 1) (hd' : ‖d'‖ = 1) (h0 : 0 ≤ ⟪d, d'⟫_ℝ) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) :
    r ^ 2 * √((1 + ⟪d, d'⟫_ℝ) / 2) * Phi (√(1 - r ^ 2) / r * (√((1 - ⟪d, d'⟫_ℝ) / 2) / √((1 + ⟪d, d'⟫_ℝ) / 2))) / Real.pi ≤
      dir.real (capR r d ∩ capR r d') := by
  obtain ⟨a, b, c, hF, e1, e2⟩ := midframe hd hd' h0
  have i1 : ⟪d, d'⟫_ℝ ≤ 1 := by have := real_inner_le_norm d d'; rwa [hd, hd', one_mul] at this
  have Cp : 0 < √((1 + ⟪d, d'⟫_ℝ) / 2) := Real.sqrt_pos.2 (by linarith)
  have C2 := Real.sq_sqrt (by linarith : 0 ≤ (1 + ⟪d, d'⟫_ℝ) / 2)
  have S2 := Real.sq_sqrt (by linarith : 0 ≤ (1 - ⟪d, d'⟫_ℝ) / 2)
  have S0 := Real.sqrt_nonneg ((1 - ⟪d, d'⟫_ℝ) / 2)
  have k0 := Real.sqrt_nonneg (1 - r ^ 2)
  have k2 := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - r ^ 2)
  generalize √((1 + ⟪d, d'⟫_ℝ) / 2) = C at *
  generalize √((1 - ⟪d, d'⟫_ℝ) / 2) = S at *
  have CS : S ^ 2 = 1 - C ^ 2 := by linarith
  generalize √(1 - r ^ 2) = k at *
  have C1 : C ≤ 1 := by nlinarith
  have ar := area_region r0 r1 k0 Cp C1 S0
  have pr := proj_area hF ((measurable_capR r d).inter (measurable_capR r d'))
    (fun s p hs => and_congr (capR_smul s p hs) (capR_smul s p hs)) (measurable_region r k C S) (by
    rintro ⟨X, Y⟩ hq
    have hq : (|X| + k * S) ^ 2 + Y ^ 2 * C ^ 2 < r ^ 2 * C ^ 2 := hq
    have kS : 0 ≤ k * S := mul_nonneg k0 S0
    have xs := sq_abs X
    have x0 := abs_nonneg X
    have q1 : X ^ 2 + Y ^ 2 < 1 := by
      have c1 : X ^ 2 + Y ^ 2 * C ^ 2 < r ^ 2 * C ^ 2 := by nlinarith [mul_nonneg x0 kS]
      have c2 : (X ^ 2 + Y ^ 2) * C ^ 2 ≤ X ^ 2 + Y ^ 2 * C ^ 2 := by nlinarith [mul_nonneg (sq_nonneg X) (by nlinarith : 0 ≤ 1 - C ^ 2)]
      have c3 : (X ^ 2 + Y ^ 2) * C ^ 2 < 1 * C ^ 2 := by nlinarith [mul_nonneg (sq_nonneg C) (by nlinarith : 0 ≤ 1 - r ^ 2)]
      exact lt_of_mul_lt_mul_right c3 (sq_nonneg C)
    obtain ⟨u1, u2, u3⟩ := up_inner hF (X, Y)
    have un := up_norm hF (q := (X, Y)) q1.le
    have Z0 := Real.sqrt_nonneg (1 - X ^ 2 - Y ^ 2)
    have Z2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - X ^ 2 - Y ^ 2)
    simp only at u1 u2 u3
    generalize √(1 - X ^ 2 - Y ^ 2) = Z at *
    -- `k + |X| S < Z C`
    have key : k + |X| * S < Z * C := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      have : (Z * C) ^ 2 - (k + |X| * S) ^ 2 = r ^ 2 * C ^ 2 - ((|X| + k * S) ^ 2 + Y ^ 2 * C ^ 2) := by
        linear_combination C ^ 2 * Z2 + (k ^ 2 - |X| ^ 2) * CS - C ^ 2 * k2 + C ^ 2 * xs
      linarith
    have in1 : ⟪up a b c (X, Y), d⟫_ℝ = Z * C + X * S := by
      rw [e1, inner_add_right, real_inner_smul_right, real_inner_smul_right, u1, u2]; ring
    have in2 : ⟪up a b c (X, Y), d'⟫_ℝ = Z * C - X * S := by
      rw [e2, inner_sub_right, real_inner_smul_right, real_inner_smul_right, u1, u2]; ring
    have b1 := mul_le_mul_of_nonneg_right (neg_abs_le X) S0
    have b2 := mul_le_mul_of_nonneg_right (le_abs_self X) S0
    refine ⟨q1, ?_, ?_⟩
    · show (1 - r ^ 2) * ‖up a b c (X, Y)‖ ^ 2 < ⟪up a b c (X, Y), d⟫_ℝ ^ 2
      rw [un, in1, ← k2, mul_one]
      exact pow_lt_pow_left₀ (by linarith) k0 two_ne_zero
    · show (1 - r ^ 2) * ‖up a b c (X, Y)‖ ^ 2 < ⟪up a b c (X, Y), d'⟫_ℝ ^ 2
      rw [un, in2, ← k2, mul_one]
      exact pow_lt_pow_left₀ (by linarith) k0 two_ne_zero)
  have hπ := Real.pi_pos
  have t := ar.trans pr
  rw [← ofReal_measureReal (measure_ne_top dir _), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at t
  rw [div_le_iff₀ hπ]
  linarith

end LensEstimate
