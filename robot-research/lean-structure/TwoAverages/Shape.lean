import TwoAverages.Height
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # The integral of `kk`: explicit value, convexity, and the bounds for the second experiment -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace TwoAverages

open Real SharedWinner
open TriangleRules (E)
open Polygon Mates PatternRule

/-- `K y = ∫_y^(π/2) kk`; the function `h` of the text is `h(d) = 2 K(d/2)/π`. -/
noncomputable def K (y : ℝ) : ℝ := ∫ s in y..(π / 2), kk s

lemma ii (x y : ℝ) : IntervalIntegrable kk volume x y := continuous_kk.intervalIntegrable _ _

lemma K_sub (x y : ℝ) : ∫ s in x..y, kk s = K x - K y := by
  unfold K; rw [← intervalIntegral.integral_add_adjacent_intervals (ii x y) (ii y (π / 2))]; ring

lemma K_nonneg {y : ℝ} (h : y ≤ π / 2) : 0 ≤ K y := intervalIntegral.integral_nonneg h fun u _ => kk_nonneg u

lemma hasDerivAt_K (y : ℝ) : HasDerivAt K (-kk y) y :=
  intervalIntegral.integral_hasDerivAt_left (ii _ _) (continuous_kk.stronglyMeasurableAtFilter _ _) continuous_kk.continuousAt

lemma continuous_K : Continuous K := continuous_iff_continuousAt.2 fun y => (hasDerivAt_K y).continuousAt

lemma kk_anti {s t : ℝ} (h : |s| ≤ |t|) (ht : |t| ≤ π / 2) : kk t ≤ kk s := by
  refine kk_mono ?_
  rw [← cos_abs s, ← cos_abs t]
  exact pow_le_pow_left₀ (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg t, pi_pos]) ht)
    (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) (by linarith [pi_pos]) h) 2

lemma kk_far {s : ℝ} (h1 : π / 4 ≤ s) (h2 : s ≤ π / 2) : kk s = 0 := by
  refine kk_zero ?_
  have h := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos]) h1
  have := pow_le_pow_left₀ (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h2) h 2
  rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num)] at this
  linarith

lemma K_far {y : ℝ} (h1 : π / 4 ≤ y) (h2 : y ≤ π / 2) : K y = 0 := by
  unfold K
  refine intervalIntegral.integral_zero_ae (.of_forall fun s hs => ?_)
  rw [uIoc_of_le h2] at hs
  exact kk_far (h1.trans hs.1.le) hs.2

/-! ### Convexity -/

lemma K_convex : ConvexOn ℝ (Icc 0 (π / 2)) K := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) continuous_K.continuousOn
    (fun y _ => (hasDerivAt_K y).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Icc]
  intro x hx y hy h
  rw [(hasDerivAt_K x).deriv, (hasDerivAt_K y).deriv]
  exact neg_le_neg (kk_anti (by rw [abs_of_pos hx.1, abs_of_pos hy.1]; exact h) (by rw [abs_of_pos hy.1]; exact hy.2.le))

lemma K_mid {x y : ℝ} (hx : x ∈ Icc 0 (π / 2)) (hy : y ∈ Icc 0 (π / 2)) : 2 * K ((x + y) / 2) ≤ K x + K y := by
  have := K_convex.2 hx hy (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show 1 / 2 * x + 1 / 2 * y = (x + y) / 2 by ring] at this
  linarith

/-- `kk` has the Lipschitz constant `2/√3 < 1.155`. -/
lemma kk_lip {x y : ℝ} (h : x ≤ y) : kk x - kk y ≤ 1.155 * (y - x) := by
  have e : ∀ u, cos u ^ 2 = 1 / 2 + cos (2 * u) / 2 := fun u => by rw [cos_two_mul]; ring
  have d : |cos x ^ 2 - cos y ^ 2| ≤ y - x := by
    rw [e, e, show 1 / 2 + cos (2 * x) / 2 - (1 / 2 + cos (2 * y) / 2) = (cos (2 * x) - cos (2 * y)) / 2 by ring, abs_div,
      abs_two, div_le_iff₀ two_pos]
    refine (abs_cos_sub_cos_le _ _).trans_eq ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
  have d2 : |max (cos x ^ 2) (1 / 2) - max (cos y ^ 2) (1 / 2)| ≤ y - x := (abs_max_sub_max_le_abs _ _ _).trans d
  unfold kk
  have m1 : (1:ℝ) / 2 ≤ max (cos x ^ 2) (1 / 2) := le_max_right _ _
  have m2 : (1:ℝ) / 2 ≤ max (cos y ^ 2) (1 / 2) := le_max_right _ _
  generalize max (cos x ^ 2) (1 / 2) = M at *
  generalize max (cos y ^ 2) (1 / 2) = N at *
  have low : ∀ M : ℝ, 1 / 2 ≤ M → z1 ≤ √(1 - 1 / (3 * M)) := fun M hM => by rw [← root_third]; gcongr
  have pM : (0:ℝ) < M := by linarith
  have pN : (0:ℝ) < N := by linarith
  have sq : ∀ M : ℝ, 1 / 2 ≤ M → √(1 - 1 / (3 * M)) ^ 2 = 1 - 1 / (3 * M) := fun M hM => sq_sqrt (by
    have : 1 / (3 * M) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith)
  have a1 := low M m1; have a2 := low N m2
  have q1 := sq M m1; have q2 := sq N m2
  have z := z1_sq
  have z0 := z1_pos
  generalize √(1 - 1 / (3 * M)) = R at *
  generalize √(1 - 1 / (3 * N)) = Q at *
  have diff : R ^ 2 - Q ^ 2 ≤ 4 / 3 * (y - x) := by
    have : R ^ 2 - Q ^ 2 = (M - N) / (3 * M * N) := by rw [q1, q2]; field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    have h1 := le_of_abs_le d2
    have : 1 / 4 ≤ M * N := by nlinarith
    nlinarith
  have z2 : (0.5773:ℝ) ≤ z1 := by nlinarith
  by_contra hc
  push Not at hc
  have : 0 ≤ y - x := by linarith
  have h1 : (R - Q) * (R + Q) ≤ 4 / 3 * (y - x) := by nlinarith
  nlinarith

/-- `K` lies above its chords, up to the error. -/
lemma K_interp {x h w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    (1 - w) * K x + w * K (x + h) - 1.155 / 8 * h ^ 2 ≤ K (x + w * h) := by
  have c : ConvexOn ℝ univ fun x => 1.155 / 2 * x ^ 2 - K x := by
    have d : ∀ x, HasDerivAt (fun x => 1.155 / 2 * x ^ 2 - K x) (1.155 * x + kk x) x := fun x => by
      refine (((hasDerivAt_pow 2 x).const_mul (1.155 / 2)).sub (hasDerivAt_K x)).congr_deriv ?_
      push_cast; ring
    refine Monotone.convexOn_univ_of_deriv (fun x => (d x).differentiableAt) fun x y h => ?_
    rw [(d x).deriv, (d y).deriv]
    linarith [kk_lip h]
  have := c.2 (mem_univ x) (mem_univ (x + h)) (sub_nonneg.2 w1) w0 (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1 - w) * x + w * (x + h) = x + w * h by ring] at this
  have q : w * (1 - w) * h ^ 2 ≤ 1 / 4 * h ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (w - 1 / 2)]) (sq_nonneg h)
  nlinarith

/-! ### The explicit value -/

/-- `θ = arcsin (√(3/2) sin y)`. -/
noncomputable def θf (y : ℝ) : ℝ := arcsin (√(3 / 2) * sin y)
/-- `ψ = arctan (tan θ / √3)`. -/
noncomputable def ψf (y : ℝ) : ℝ := arctan (z1 * (√(3 / 2) * sin y / √(1 - (√(3 / 2) * sin y) ^ 2)))

lemma sin_sq_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 4) : 0 ≤ sin y ∧ sin y ^ 2 ≤ 1 / 2 := by
  have p := pi_pos
  have s0 := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  refine ⟨s0, ?_⟩
  have := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
  rw [sin_pi_div_four] at this
  have := pow_le_pow_left₀ s0 this 2
  rwa [div_pow, sq_sqrt (by norm_num), show (2:ℝ) / 2 ^ 2 = 1 / 2 by norm_num] at this

lemma deriv_val {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 4) :
    HasDerivAt (fun y => θf y - z1 * ψf y - z1 * y) (kk y) y := by
  obtain ⟨s0, s1⟩ := sin_sq_le h0 h1
  have q2 : √(3 / 2 : ℝ) ^ 2 = 3 / 2 := sq_sqrt (by norm_num)
  have q0 : 0 < √(3 / 2 : ℝ) := by positivity
  have cs := sin_sq_add_cos_sq y
  have c0 : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have z := z1_sq
  have z0 := z1_pos
  set S := sin y
  set C := cos y
  set q := √(3 / 2 : ℝ)
  have X2 : (q * S) ^ 2 = 3 / 2 * S ^ 2 := by rw [mul_pow, q2]
  have pos : 0 < 1 - (q * S) ^ 2 := by rw [X2]; linarith
  have R2 := sq_sqrt pos.le
  have R0 := sqrt_pos.2 pos
  have dx : HasDerivAt (fun y => q * sin y) (q * C) y := (hasDerivAt_sin y).const_mul q
  have n1 : q * S ≠ -1 := fun e => by rw [e] at pos; norm_num at pos
  have n2 : q * S ≠ 1 := fun e => by rw [e] at pos; norm_num at pos
  have d1 : HasDerivAt θf (1 / √(1 - (q * S) ^ 2) * (q * C)) y := (hasDerivAt_arcsin n1 n2).comp y dx
  have dR : HasDerivAt (fun y => √(1 - (q * sin y) ^ 2)) (-(q * S * (q * C)) / √(1 - (q * S) ^ 2)) y := by
    have d : HasDerivAt (fun y => 1 - (q * sin y) ^ 2) (-(2 * (q * S) * (q * C))) y := by
      refine ((dx.pow 2).const_sub 1).congr_deriv ?_
      push_cast; rw [pow_one]
    refine (d.sqrt pos.ne').congr_deriv ?_
    change -(2 * (q * S) * (q * C)) / (2 * √(1 - (q * S) ^ 2)) = _
    field_simp
  have d2 := ((dx.div dR R0.ne').const_mul z1).arctan
  have d3 := ((d1.sub (d2.const_mul z1)).sub ((hasDerivAt_id y).const_mul z1))
  refine d3.congr_deriv ?_
  have C2 : 1 / 2 ≤ C ^ 2 := by linarith
  have val : kk y = √(1 - (q * S) ^ 2) / (q * C) - z1 := by
    unfold kk
    rw [max_eq_left C2]
    congr 1
    have : 0 ≤ √(1 - (q * S) ^ 2) / (q * C) := by positivity
    rw [← sqrt_sq this]
    congr 1
    rw [div_pow, R2, mul_pow, mul_pow, q2]
    have : S ^ 2 = 1 - C ^ 2 := by linarith
    rw [this]
    change 1 - 1 / (3 * C ^ 2) = _
    field_simp; ring
  rw [val]
  set R := √(1 - (q * S) ^ 2)
  have e1 : 1 + (z1 * (q * S / R)) ^ 2 = C ^ 2 / R ^ 2 := by
    rw [mul_pow, div_pow, z, X2]
    have : R ^ 2 = 1 - 3 / 2 * S ^ 2 := by rw [R2, X2]
    field_simp
    rw [this]; linear_combination (-2) * cs
  simp only [Pi.div_apply]
  change 1 / R * (q * C) - z1 * (1 / (1 + (z1 * (q * S / R)) ^ 2) * (z1 * ((q * C * R - q * S * (-(q * S * (q * C)) / R)) / R ^ 2))) - z1 * 1 = R / (q * C) - z1
  rw [e1]
  have e2 : q * C * R - q * S * (-(q * S * (q * C)) / R) = q * C / R := by
    rw [eq_div_iff R0.ne', show (q * C * R - q * S * (-(q * S * (q * C)) / R)) * R =
      q * C * (R ^ 2 + (q * S) ^ 2) by field_simp; ring, R2]; ring
  rw [e2]
  have : R ^ 2 = 3 / 2 * C ^ 2 - 1 / 2 := by rw [R2, X2]; linear_combination (-3 / 2) * cs
  have e3 : 1 / R * (q * C) - z1 * (1 / (C ^ 2 / R ^ 2) * (z1 * (q * C / R / R ^ 2))) = q * C / R - q / (3 * C * R) := by
    rw [show z1 * (1 / (C ^ 2 / R ^ 2) * (z1 * (q * C / R / R ^ 2))) = z1 ^ 2 * (q / (C * R)) by field_simp, z]
    field_simp
  rw [e3, mul_one]
  congr 1
  rw [div_sub_div _ _ R0.ne' (by positivity), div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (3 * C ^ 3 * R - C * R) * q2 - 3 * C * R * this

lemma ends : θf (π / 4) = π / 3 ∧ ψf (π / 4) = π / 4 := by
  have q2 : √(3 / 2 : ℝ) ^ 2 = 3 / 2 := sq_sqrt (by norm_num)
  have e : √(3 / 2) * sin (π / 4) = √3 / 2 := by
    rw [sin_pi_div_four, ← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, div_pow, div_pow, q2, sq_sqrt (by norm_num),
      sq_sqrt (by norm_num)]; norm_num
  have e2 : √(1 - (√3 / 2) ^ 2) = 1 / 2 := by
    rw [div_pow, sq_sqrt (by norm_num), show (1 - 3 / 2 ^ 2 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  constructor
  · unfold θf; rw [e, ← sin_pi_div_three, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  · unfold ψf; rw [e, e2, ← arctan_one]
    congr 1
    unfold z1; field_simp

/-- **The value of `K`.** -/
theorem K_eq {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 4) :
    K y = π / 3 - z1 * (π / 2) + z1 * y - θf y + z1 * ψf y := by
  have h := K_sub y (π / 4)
  rw [K_far le_rfl (by linarith [pi_pos]), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => by
    rw [uIcc_of_le h1] at hs; exact deriv_val (h0.trans hs.1) hs.2) (ii _ _), ends.1, ends.2] at h
  linarith

lemma K_zero : K 0 = π / 2 * h0 := by
  rw [K_eq le_rfl (by linarith [pi_pos])]
  have : z1 = √3 / 3 := by
    unfold z1; rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by norm_num), one_mul, ← sq, sq_sqrt (by norm_num)]
  simp only [θf, ψf, sin_zero, mul_zero, zero_div, arcsin_zero, arctan_zero, h0, this]
  ring

/-! ### The integrals of the second experiment -/

/-- Shift of the period. -/
lemma period {L : ℝ → ℝ} (pL : ∀ u, L (u + π) = L u) (x : ℝ) : ∫ u in (0:ℝ)..π, L u = ∫ u in x..(x + π), L u := by
  have per : Function.Periodic L π := pL
  have := per.intervalIntegral_add_eq 0 x
  rwa [zero_add] at this

/-- **Two orthogonal rays are both candidates with probability `h₀`.** -/
theorem pair_h0 {a b c : E} (h : Frame a b c) (t : ℝ) : dir.real {p | Cand p a ∧ Cand p (at' b c t)} = h0 := by
  have hπ := pi_pos
  refine mul_left_cancel₀ hπ.ne' ((pair_real h t).trans ?_)
  rw [intervalIntegral.integral_comp_sub_left (fun u => kk u), sub_zero]
  have e := (period kk_per (t - π)).symm
  rw [sub_add_cancel] at e
  rw [e, period kk_per (-(π / 2)), show -(π / 2) + π = π / 2 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (ii (-(π / 2)) 0) (ii 0 (π / 2))]
  have : ∫ u in (-(π / 2))..0, kk u = K 0 := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π / 2) (fun u => kk u)
    simp only [kk_neg, neg_zero] at this
    exact this.symm
  rw [this]
  change K 0 + K 0 = _
  rw [K_zero]; ring

/-- One side of a mate at 0, with a mark at `u`. -/
lemma half {L : ℝ → ℝ} (cL : Continuous L) {u m : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ π / 2) (m0 : -(π / 4) ≤ m) (m1 : m ≤ u / 2)
    (m2 : u - m ≤ π / 2) (H : ∀ s, -(π / 4) ≤ s → s ≤ π / 4 → min (kk s) (kk (s - u)) ≤ L s) :
    2 * K (u / 2) - K (u - m) ≤ ∫ s in m..(π / 4), L s := by
  have hπ := pi_pos
  have i := fun x y => cL.intervalIntegrable (μ := volume) x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (i m (u / 2)) (i (u / 2) (π / 4))]
  have a : ∫ s in m..(u / 2), kk (u - s) ≤ ∫ s in m..(u / 2), L s := by
    refine intervalIntegral.integral_mono_on m1 ((continuous_kk.comp (by fun_prop)).intervalIntegrable _ _) (i _ _) fun s hs => ?_
    refine le_trans (le_min ?_ ?_) (H s (m0.trans hs.1) (by linarith [hs.2]))
    · have : |u - s| = u - s := abs_of_nonneg (by linarith [hs.2])
      refine kk_anti ?_ ?_ <;> rw [this]
      · rw [abs_le]; constructor <;> linarith [hs.2]
      · linarith [hs.1]
    · rw [← kk_neg (u - s), neg_sub]
  have b : ∫ s in (u / 2)..(π / 4), kk s ≤ ∫ s in (u / 2)..(π / 4), L s := by
    refine intervalIntegral.integral_mono_on (by linarith) (ii _ _) (i _ _) fun s hs => ?_
    refine le_trans (le_min le_rfl ?_) (H s (by linarith [hs.1]) hs.2)
    have : |s| = s := abs_of_nonneg (by linarith [hs.1])
    refine kk_anti ?_ ?_ <;> rw [this]
    · rw [abs_le]; constructor <;> linarith [hs.1]
    · linarith [hs.2]
  rw [intervalIntegral.integral_comp_sub_left (fun s => kk s), K_sub, show u - u / 2 = u / 2 by ring] at a
  rw [K_sub, K_far le_rfl (by linarith)] at b
  linarith

/-- A mate at 0 with marks at `u` and `-v`. -/
lemma mate_two {L : ℝ → ℝ} (cL : Continuous L) {u v : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ π / 2) (v0 : 0 ≤ v) (v1 : v ≤ π / 2)
    (H : ∀ s, -(π / 4) ≤ s → s ≤ π / 4 → min (kk s) (kk (s - u)) ≤ L s)
    (H' : ∀ s, -(π / 4) ≤ s → s ≤ π / 4 → min (kk s) (kk (s + v)) ≤ L s) :
    2 * K (u / 2) + 2 * K (v / 2) - 2 * K ((u + v) / 2) ≤ ∫ s in (-(π / 4))..(π / 4), L s := by
  have hπ := pi_pos
  have i := fun x y => cL.intervalIntegrable (μ := volume) x y
  have a := half cL (m := (u - v) / 2) u0 u1 (by linarith) (by linarith) (by linarith) H
  have b := half (L := fun s => L (-s)) (cL.comp continuous_neg) (m := (v - u) / 2) v0 v1 (by linarith) (by linarith) (by linarith)
    fun s s0 s1 => by
      have := H' (-s) (by linarith) (by linarith)
      rwa [kk_neg, show -s + v = -(s - v) by ring, kk_neg] at this
  rw [intervalIntegral.integral_comp_neg (fun s => L s), show -((v - u) / 2) = (u - v) / 2 by ring] at b
  rw [← intervalIntegral.integral_add_adjacent_intervals (i (-(π / 4)) ((u - v) / 2)) (i ((u - v) / 2) (π / 4))]
  rw [show u - (u - v) / 2 = (u + v) / 2 by ring] at a
  rw [show v - (v - u) / 2 = (u + v) / 2 by ring] at b
  linarith

/-- A mate at 0 with a mark at `t`. -/
lemma mate_one {L : ℝ → ℝ} (cL : Continuous L) (L0 : ∀ s, 0 ≤ L s) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ π / 2)
    (H : ∀ s, -(π / 4) ≤ s → s ≤ π / 4 → min (kk s) (kk (s - t)) ≤ L s) :
    2 * K (t / 2) ≤ ∫ s in (-(π / 4))..(π / 4), L s := by
  have hπ := pi_pos
  have i := fun x y => cL.intervalIntegrable (μ := volume) x y
  have a := half cL (m := t - π / 4) t0 t1 (by linarith) (by linarith) (by linarith) H
  rw [show t - (t - π / 4) = π / 4 by ring, K_far le_rfl (by linarith)] at a
  rw [← intervalIntegral.integral_add_adjacent_intervals (i (-(π / 4)) (t - π / 4)) (i (t - π / 4) (π / 4))]
  have := intervalIntegral.integral_nonneg (μ := volume) (a := -(π / 4)) (b := t - π / 4) (by linarith) fun s _ => L0 s
  linarith

/-- The function to integrate. -/
noncomputable def LL (Θ : Finset ℝ) (ne : Θ.Nonempty) (u : ℝ) : ℝ :=
  min (max (kk (0 - u)) (kk (π / 2 - u))) (sup' Θ ne u)

section
variable (Θ : Finset ℝ) (ne : Θ.Nonempty)

lemma continuous_LL : Continuous (LL Θ ne) := by
  have cs : Continuous (sup' Θ ne) :=
    Continuous.finset_sup'_apply _ fun t _ => continuous_kk.comp (by fun_prop)
  exact ((continuous_kk.comp (by fun_prop)).max (continuous_kk.comp (by fun_prop))).min cs

lemma LL_nonneg (u : ℝ) : 0 ≤ LL Θ ne u := by
  obtain ⟨t, ht⟩ := id ne
  exact le_min (le_max_of_le_left (kk_nonneg _)) ((kk_nonneg _).trans (Finset.le_sup' (fun t => kk (t - u)) ht))

lemma LL_split : ∫ u in (0:ℝ)..π, LL Θ ne u =
    (∫ s in (-(π / 4))..(π / 4), LL Θ ne s) + ∫ s in (-(π / 4))..(π / 4), LL Θ ne (s + π / 2) := by
  have ps : ∀ t u, kk (t - (u + π)) = kk (t - u) := fun t u => by
    rw [← kk_per (t - (u + π))]; congr 1; ring
  have i := fun x y => (continuous_LL Θ ne).intervalIntegrable (μ := volume) x y
  rw [period (fun u => by simp only [LL, sup', ps]) (-(π / 4)), show -(π / 4) + π = π / 4 + π / 2 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (i (-(π / 4)) (π / 4)) (i (π / 4) (π / 4 + π / 2)),
    intervalIntegral.integral_comp_add_right (fun s => LL Θ ne s)]
  congr 2; ring

variable {Θ}

lemma LL_ge {t : ℝ} (ht : t ∈ Θ) (s : ℝ) : min (kk s) (kk (t - s)) ≤ LL Θ ne s ∧
    min (kk s) (kk (t - (s + π / 2))) ≤ LL Θ ne (s + π / 2) := by
  constructor
  · refine min_le_min (le_max_of_le_left ?_) (Finset.le_sup' (fun t => kk (t - s)) ht)
    rw [zero_sub, kk_neg]
  · refine min_le_min (le_max_of_le_right ?_) (Finset.le_sup' (fun t => kk (t - (s + π / 2))) ht)
    rw [show π / 2 - (s + π / 2) = -s by ring, kk_neg]

/-- One mark. -/
theorem LL_one {t : ℝ} (ht : t ∈ Θ) (t0 : 0 ≤ t) (t1 : t ≤ π / 2) :
    2 * K (t / 2) + 2 * K ((π / 2 - t) / 2) ≤ ∫ u in (0:ℝ)..π, LL Θ ne u := by
  rw [LL_split]
  have c := continuous_LL Θ ne
  refine add_le_add (mate_one c (LL_nonneg Θ ne) t0 t1 fun s _ _ => ?_) ?_
  · have := (LL_ge ne ht s).1
    rwa [← kk_neg (t - s), neg_sub] at this
  · have := intervalIntegral.integral_comp_neg (a := -(π / 4)) (b := π / 4) (fun s => LL Θ ne (s + π / 2))
    rw [neg_neg] at this
    rw [← this]
    refine mate_one (L := fun s => LL Θ ne (-s + π / 2)) (c.comp (by fun_prop)) (fun s => LL_nonneg Θ ne _) (by linarith) (by linarith)
      fun s _ _ => ?_
    have := (LL_ge ne ht (-s)).2
    rwa [kk_neg, show t - (-s + π / 2) = s - (π / 2 - t) by ring] at this

/-- Marks in both quarters: `u, u'` the distances from the two mates in the first quarter, `v'`, `v` in the second. -/
theorem LL_two {u u' v v' : ℝ} (hu : u ∈ Icc 0 (π / 2)) (hu' : u' ∈ Icc 0 (π / 2)) (hv : v ∈ Icc 0 (π / 2))
    (hv' : v' ∈ Icc 0 (π / 2)) (m1 : u ∈ Θ) (m2 : π / 2 - u' ∈ Θ) (m3 : π / 2 + v' ∈ Θ) (m4 : π - v ∈ Θ) :
    (2 * K (u / 2) + 2 * K (v / 2) - 2 * K ((u + v) / 2)) + (2 * K (v' / 2) + 2 * K (u' / 2) - 2 * K ((v' + u') / 2)) ≤
      ∫ u in (0:ℝ)..π, LL Θ ne u := by
  rw [LL_split]
  have c := continuous_LL Θ ne
  refine add_le_add (mate_two c hu.1 hu.2 hv.1 hv.2 (fun s _ _ => ?_) fun s _ _ => ?_)
    (mate_two (c.comp (by fun_prop : Continuous fun s : ℝ => s + π / 2)) hv'.1 hv'.2 hu'.1 hu'.2 (fun s _ _ => ?_) fun s _ _ => ?_)
  · have := (LL_ge ne m1 s).1
    rwa [← kk_neg (u - s), neg_sub] at this
  · have := (LL_ge ne m4 s).1
    rwa [show π - v - s = -(s + v) + π by ring, kk_per, kk_neg] at this
  · have := (LL_ge ne m3 s).2
    rwa [show π / 2 + v' - (s + π / 2) = -(s - v') by ring, kk_neg] at this
  · have := (LL_ge ne m2 s).2
    rwa [show π / 2 - u' - (s + π / 2) = -(s + u') by ring, kk_neg] at this

end

end TwoAverages
