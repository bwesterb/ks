import TenRequired.Contact
import SharedWinner.Height

/-! # The gap function and the quarter inequality at the knots -/

namespace TenRequired

open Real WeightedWinners

set_option maxRecDepth 100000

/-- The share of the directions near a ray `x`, stronger than all rays of a gap of length `u` in its circle:
`(2/π) ∫_0^(u/2) cos s / √(1 + cos² s) ds`. -/
noncomputable def gapf (u : ℝ) : ℝ := 2 / π * ∫ s in (0:ℝ)..(u / 2), wave 1 s

lemma wave_primitive (s : ℝ) : ∫ t in (0:ℝ)..s, wave 1 t = arcsin (sin s / √2) := by
  have h2 : (0:ℝ) < √2 := by positivity
  have q2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have d : ∀ t, HasDerivAt (fun t => arcsin (sin t / √2)) (wave 1 t) t := by
    intro t
    have b : (sin t / √2) ^ 2 ≤ 1 / 2 := by
      rw [div_pow, q2]; linarith [sin_sq_le_one t]
    have n1 : sin t / √2 ≠ -1 := fun e => by rw [e] at b; norm_num at b
    have n2 : sin t / √2 ≠ 1 := fun e => by rw [e] at b; norm_num at b
    refine ((hasDerivAt_arcsin n1 n2).comp t ((hasDerivAt_sin t).div_const √2)).congr_deriv ?_
    have e : √(1 + (1 * cos t) ^ 2) = √2 * √(1 - (sin t / √2) ^ 2) := by
      rw [← sqrt_mul (by norm_num)]
      congr 1
      rw [div_pow, q2]; linarith [sin_sq_add_cos_sq t]
    have p : 0 < √(1 - (sin t / √2) ^ 2) := sqrt_pos.2 (by linarith)
    unfold wave
    rw [e]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) ((continuous_wave 1).intervalIntegrable _ _)]
  simp

lemma gapf_half : gapf (π / 2) = 1 / 3 := by
  have e : sin (π / 2 / 2) / √2 = 1 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring, sin_pi_div_four]; field_simp
  unfold gapf
  rw [wave_primitive, e, ← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  field_simp; norm_num

lemma gapf_interp (a h w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    gapf (a + w * h) ≤ (1 - w) * gapf a + w * gapf (a + h) + 1 / (2 * π) / 8 * h ^ 2 := by
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := fun x => (hasDerivAt_id x).div_const 2
  have := interp (f := gapf) (f' := fun x => 1 / π * wave 1 (x / 2)) (f'' := fun x => 1 / (2 * π) * wave' 1 (x / 2))
    (C := 1 / (2 * π)) (fun x => ?_) (fun x => ?_) (fun x => ?_) a h w w0 w1
  · linarith [(abs_le.1 this).2]
  · have h1 := intervalIntegral.integral_hasDerivAt_right ((continuous_wave 1).intervalIntegrable 0 (x / 2))
      ((continuous_wave 1).stronglyMeasurableAtFilter _ _) (continuous_wave 1).continuousAt
    refine ((h1.comp x (hl x)).const_mul (2 / π)).congr_deriv ?_
    ring
  · refine (((hasDerivAt_wave 1 (x / 2)).comp x (hl x)).const_mul (1 / π)).congr_deriv ?_
    field_simp
  · rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    unfold wave'
    have r1 : 1 ≤ √(1 + (1 * cos (x / 2)) ^ 2) := one_le_sqrt.2 (by nlinarith [sq_nonneg (1 * cos (x / 2))])
    rw [abs_div, abs_neg, one_mul, abs_of_pos (by positivity : 0 < √(1 + (1 * cos (x / 2)) ^ 2) ^ 3)]
    exact (div_le_one (by positivity)).2 ((abs_sin_le_one _).trans (one_le_pow₀ r1))

/-! ### The table of the gap function -/

def oddL : ℕ := 6845630929362225

/-- The arctangent series by Horner's rule, from the last term: `L N^(2m) ∑_(i ≤ m) (-1)^i r^(2i) / (2(20-m+i)+1)`
with `r = R / N`, `N = 10¹²`. -/
def horner (R : ℤ) : ℕ → ℤ
  | 0 => (oddL / 41 : ℕ)
  | m + 1 => ((oddL / (2 * (19 - m) + 1) * 10 ^ (24 * (m + 1)) : ℕ) : ℤ) - R * R * horner R m

lemma horner_eq (R : ℤ) : ∀ m ≤ 20, (horner R m : ℝ) = oddL * 10 ^ (24 * m) *
    ∑ i ∈ Finset.range (m + 1), (-1) ^ i * (((R:ℝ) / 10 ^ 12) ^ 2) ^ i / (2 * (20 - m + i : ℕ) + 1)
  | 0, _ => by
      have : ((oddL / 41 : ℕ) : ℝ) * 41 = oddL := by exact_mod_cast (show oddL / 41 * 41 = oddL by decide +kernel)
      rw [horner, Int.cast_natCast, ← this]; simp; ring
  | m + 1, hm => by
      have ih := horner_eq R m (by omega)
      have dv : ∀ n < 21, (2 * n + 1) * (oddL / (2 * n + 1)) = oddL := by decide +kernel
      have dn : ((2 * (19 - m : ℕ) + 1 : ℕ) : ℝ) * ((oddL / (2 * (19 - m) + 1) : ℕ) : ℝ) = oddL := by
        exact_mod_cast dv (19 - m) (by omega)
      rw [horner, Finset.sum_range_succ']
      have e : ∀ i, 20 - (m + 1) + (i + 1) = 20 - m + i := fun i => by omega
      simp only [e]
      have e2 : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ (i + 1) * (((R:ℝ) / 10 ^ 12) ^ 2) ^ (i + 1) / (2 * (20 - m + i : ℕ) + 1)
          = -((R:ℝ) / 10 ^ 12) ^ 2 * ∑ i ∈ Finset.range (m + 1), (-1) ^ i * (((R:ℝ) / 10 ^ 12) ^ 2) ^ i / (2 * (20 - m + i : ℕ) + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e2, Int.cast_sub, Int.cast_mul, Int.cast_mul, ih, Int.cast_natCast, Nat.cast_mul,
        show 20 - (m + 1) + 0 = 19 - m by omega]
      have n0 : ((2 * (19 - m : ℕ) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have e3 : (oddL : ℝ) * (1 / (2 * ((19 - m : ℕ) : ℝ) + 1)) = ((oddL / (2 * (19 - m) + 1) : ℕ) : ℝ) := by
        rw [← dn]; push_cast at n0 ⊢; field_simp
      rw [mul_add ((oddL : ℝ) * 10 ^ (24 * (m + 1))), show (oddL : ℝ) * 10 ^ (24 * (m + 1)) * ((-1) ^ 0 * (((R:ℝ) / 10 ^ 12) ^ 2) ^ 0 / (2 * ((19 - m : ℕ) : ℝ) + 1))
        = (oddL * (1 / (2 * ((19 - m : ℕ) : ℝ) + 1))) * 10 ^ (24 * (m + 1)) by ring, e3]
      push_cast
      ring

def scale : ℕ := 10 ^ 492 * oddL

lemma scale_pos : (0:ℝ) < (scale : ℝ) := Nat.cast_pos.2 (Nat.mul_pos (Nat.pow_pos (by norm_num)) (by norm_num [oddL]))

lemma horner_atan (R : ℤ) : (R * horner R 20 : ℝ) = (scale : ℝ) * SharedWinner.atanSum 21 ((R:ℝ) / 10 ^ 12) := by
  rw [horner_eq R 20 le_rfl, SharedWinner.atanSum]
  have : ∑ i ∈ Finset.range 21, (-1) ^ i * ((R:ℝ) / 10 ^ 12) ^ (2 * i + 1) / (2 * (i:ℝ) + 1) =
      (R:ℝ) / 10 ^ 12 * ∑ i ∈ Finset.range (20 + 1), (-1) ^ i * (((R:ℝ) / 10 ^ 12) ^ 2) ^ i / (2 * (20 - 20 + i : ℕ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 20 - 20 + i = i by omega, ← pow_mul]; ring
  rw [this, show (scale : ℝ) = 10 ^ (24 * 20) * 10 ^ 12 * oddL by
    unfold scale; rw [Nat.cast_mul, Nat.cast_pow, ← pow_add]; norm_num only]
  generalize (10:ℝ) ^ (24 * 20) = a
  ring

/-- The check of one value: `c` the cosine, `R` the tangent, `F` the value. -/
def fOne (c R F : ℤ) : Bool :=
  decide (0 ≤ R) && decide ((10 ^ 15 - c) * 10 ^ 24 ≤ R * R * (3 * 10 ^ 15 + c)) &&
    decide (2 * 10 ^ 10 * 10 ^ 18 * (R * horner R 20) ≤ 3141592653589793238 * F * (scale : ℤ))

theorem f_checked : ∀ j < 241, fOne ((cosL.getD j 0 : ℕ) : ℤ) (rI.getD j 0) (FI.getD j 0) = true := by decide +kernel

noncomputable def Fv (j : ℕ) : ℝ := (FI.getD j 0 : ℤ) / 10 ^ 10

lemma cosL_low {j : ℕ} (hj : j ≤ 240) : (cosL.getD j 0 : ℝ) ≤ 10 ^ 15 * cos (j * hD) := by
  have hl : j < ((10 ^ 15, 10 ^ 15, 0, 0) :: cosT : List (ℕ × ℕ × ℕ × ℕ)).length := by
    rw [List.length_cons, len_cosT]; omega
  have h := (cos_ok j hl).cl
  have e : cosL = ((10 ^ 15, 10 ^ 15, 0, 0) :: cosT : List (ℕ × ℕ × ℕ × ℕ)).map fun e => e.1 := rfl
  rw [e, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]
  exact_mod_cast h

theorem gapf_le {j : ℕ} (hj : j ≤ 240) : gapf (j * hD) ≤ Fv j := by
  have h := f_checked j (by omega)
  have hc := cosL_low hj
  simp only [fOne, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  unfold Fv
  generalize rI.getD j 0 = R at *
  generalize FI.getD j 0 = F at *
  have c0 : (0:ℝ) ≤ ((cosL.getD j 0 : ℕ) : ℤ) := by positivity
  replace hc : (((cosL.getD j 0 : ℕ) : ℤ) : ℝ) ≤ 10 ^ 15 * cos (j * hD) := by rw [Int.cast_natCast]; exact hc
  generalize ((cosL.getD j 0 : ℕ) : ℤ) = c at *
  have hat := horner_atan R
  have L0 : (0:ℝ) < (scale : ℝ) := scale_pos
  generalize horner R 20 = H at *
  generalize scale = Λ at *
  have h0 : (0:ℝ) ≤ R := by exact_mod_cast h0
  have h1 : ((10:ℝ) ^ 15 - c) * 10 ^ 24 ≤ R ^ 2 * (3 * 10 ^ 15 + c) := by rw [sq (R:ℝ)]; exact_mod_cast h1
  have h2 : (2:ℝ) * 10 ^ 10 * 10 ^ 18 * (R * H) ≤ 3141592653589793238 * F * (Λ : ℝ) := by exact_mod_cast h2
  rw [hat] at h2
  have h3 : (2:ℝ) * 10 ^ 10 * 10 ^ 18 * SharedWinner.atanSum 21 ((R:ℝ) / 10 ^ 12) ≤ 3141592653589793238 * F := by
    refine le_of_mul_le_mul_right ?_ L0
    refine le_trans (le_of_eq ?_) h2
    ring
  set s := (j:ℝ) * hD / 2 with hs
  have ec : cos (j * hD) = 1 - 2 * sin s ^ 2 := by
    rw [show (j:ℝ) * hD = 2 * s by rw [hs]; ring, cos_two_mul]; linarith [sin_sq_add_cos_sq s]
  have q2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have s0 : 0 ≤ sin s := by
    have hD0 := hD_pos
    have hj' : (j:ℝ) ≤ 240 := by exact_mod_cast hj
    refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have := mul_le_mul_of_nonneg_right hj' hD0.le
    rw [mid] at this; linarith [pi_pos]
  have y2 : (sin s / √2) ^ 2 = sin s ^ 2 / 2 := by rw [div_pow, q2]
  have y1 := sin_sq_le_one s
  have at1 : arcsin (sin s / √2) ≤ arctan ((R:ℝ) / 10 ^ 12) := by
    rw [arcsin_eq_arctan ⟨by have : 0 ≤ sin s / √2 := by positivity
                             linarith, by nlinarith [show 0 ≤ sin s / √2 by positivity]⟩]
    refine arctan_strictMono.monotone ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, sq_sqrt (by rw [y2]; linarith), y2, div_le_iff₀ (by linarith), div_pow]
    rw [ec] at hc
    have : (sin s ^ 2 / 2) * 10 ^ 24 ≤ R ^ 2 * (1 - sin s ^ 2 / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (R:ℝ))]
    have e : (R:ℝ) ^ 2 / (10 ^ 12) ^ 2 * (1 - sin s ^ 2 / 2) = R ^ 2 * (1 - sin s ^ 2 / 2) / 10 ^ 24 := by ring
    rw [e, le_div_iff₀ (by norm_num)]; exact this
  have at2 := (SharedWinner.atan_series (div_nonneg h0 (by norm_num : (0:ℝ) ≤ 10 ^ 12)) 10).2
  unfold gapf
  rw [wave_primitive, ← hs, div_mul_eq_mul_div, div_le_div_iff₀ pi_pos (by norm_num)]
  have hp : (3141592653589793238 / 10 ^ 18 : ℝ) ≤ π := by have := pi_gt_d20; norm_num at this ⊢; linarith
  have F0 : (0:ℝ) ≤ F := by
    have : 0 ≤ arctan ((R:ℝ) / 10 ^ 12) := arctan_nonneg.2 (by positivity)
    norm_num at at2 h3
    linarith
  have := mul_le_mul_of_nonneg_left hp F0
  norm_num at at2 h3 this ⊢
  linarith

/-! ### The penalty at the knots -/

noncomputable def pv (j : ℕ) : ℝ := (pI.getD j 0 : ℤ) / 10 ^ 10

def pOne (c p : ℤ) : Bool := decide (p ≤ 0) || decide
  (p * (32 * 10 ^ 25) + 10 ^ 24 ≤ 2443 * ((2 * (10 ^ 15 + c) - 2 * 10 ^ 15) * (3 * 10 ^ 15 - 2 * (10 ^ 15 + c))))

theorem p_checked : ∀ j < 241, pOne (cosI (2 * j)) (pI.getD j 0) = true := by decide +kernel

lemma pv_le {j : ℕ} (hj : j ≤ 240) : pv j ≤ bump (cos (j * hD) ^ 2) := by
  have h := p_checked j (by omega)
  have s := sq_cos j
  unfold pv
  change |cos (j * hD) ^ 2 - (10 ^ 15 + ((cosI (2 * j) : ℤ) : ℝ)) / (2 * 10 ^ 15)| ≤ 1 / 10 ^ 12 at s
  have z0 := sq_nonneg (cos (j * hD)); have z1 := cos_sq_le_one (j * hD)
  generalize cos (j * hD) ^ 2 = z at *
  generalize cosI (2 * j) = c at *
  generalize pI.getD j 0 = p at *
  simp only [pOne, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by norm_num)).trans (bump_nonneg z)
  · refine le_trans ?_ (le_max_right _ _)
    have h : (p:ℝ) * (32 * 10 ^ 25) + 10 ^ 24 ≤
      2443 * ((2 * (10 ^ 15 + (c:ℝ)) - 2 * 10 ^ 15) * (3 * 10 ^ 15 - 2 * (10 ^ 15 + (c:ℝ)))) := by exact_mod_cast h
    set y : ℝ := (10 ^ 15 + (c : ℝ)) / (2 * 10 ^ 15) with hy
    have e : (10:ℝ) ^ 15 + c = y * (2 * 10 ^ 15) := by rw [hy]; field_simp
    rw [e] at h
    obtain ⟨s1, s2⟩ := abs_le.1 s
    have d : (y - 1 / 2) * (3 / 4 - y) - (z - 1 / 2) * (3 / 4 - z) ≤ 3 / 10 ^ 12 := by
      have : (y - 1 / 2) * (3 / 4 - y) - (z - 1 / 2) * (3 / 4 - z) = (z - y) * (z + y - 5 / 4) := by ring
      rw [this]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have : |z + y - 5 / 4| ≤ 3 := by norm_num at s1 s2; rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul s this (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    unfold acc
    norm_num at d h ⊢
    nlinarith

lemma pin_one (x : ℝ) : pin 1 x = acc * ((cos x ^ 2 - 1 / 2) * (3 / 4 - cos x ^ 2)) := by unfold pin; rw [one_mul]

/-- `bump` lies above its chords, up to the error. -/
lemma bump_low_interp {d : ℕ} (hd : d < 240) (w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    (1 - w) * bump (cos (d * hD) ^ 2) + w * bump (cos ((d + 1 : ℕ) * hD) ^ 2) - 5 / 2 * acc / 8 * hD ^ 2 ≤
      bump (cos (d * hD + w * hD) ^ 2) := by
  have p := hD_pos
  have a0 : 0 < acc := by norm_num [acc]
  have E0 : 0 ≤ 5 / 2 * acc / 8 * hD ^ 2 := by positivity
  have c30 : cos (80 * hD) ^ 2 = 3 / 4 := by
    rw [show 80 * hD = π / 6 by unfold hD; ring, cos_pi_div_six, div_pow, sq_sqrt (by norm_num)]; norm_num
  have c45 : cos (120 * hD) ^ 2 = 1 / 2 := by
    rw [show 120 * hD = π / 4 by unfold hD; ring, cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
  have mono : ∀ {a b : ℕ}, a ≤ b → b ≤ 240 → cos (b * hD) ^ 2 ≤ cos (a * hD) ^ 2 := by
    intro a b hab hb
    have hb' : (b:ℝ) * hD ≤ π / 2 := by
      rw [← mid]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) p.le
    have hab' : (a:ℝ) * hD ≤ b * hD := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) p.le
    exact pow_le_pow_left₀ (cos_nonneg_of_neg_pi_div_two_le_of_le (by have : 0 ≤ (b:ℝ) * hD := by positivity
                                                                      linarith [pi_pos]) hb')
      (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) hab') 2
  by_cases h1 : d < 80
  · have a := mono (show d ≤ 80 by omega) (by norm_num)
    have b := mono (show d + 1 ≤ 80 by omega) (by norm_num)
    rw [show ((80 : ℕ) : ℝ) = 80 by norm_num, c30] at a b
    rw [bump_high a, bump_high b]
    have := bump_nonneg (cos (d * hD + w * hD) ^ 2); linarith
  · by_cases h2 : 120 ≤ d
    · have a := mono h2 (by omega)
      have b := mono (show 120 ≤ d + 1 by omega) (by omega)
      rw [show ((120 : ℕ) : ℝ) = 120 by norm_num, c45] at a b
      rw [bump_low a, bump_low b]
      have := bump_nonneg (cos (d * hD + w * hD) ^ 2); linarith
    · have eq : ∀ k : ℕ, 80 ≤ k → k ≤ 120 → bump (cos (k * hD) ^ 2) = pin 1 (k * hD) := by
        intro k k1 k2
        have a := mono k1 (by omega)
        have b := mono k2 (by norm_num)
        rw [show ((80 : ℕ) : ℝ) = 80 by norm_num, c30] at a
        rw [show ((120 : ℕ) : ℝ) = 120 by norm_num, c45] at b
        rw [pin_one]
        exact max_eq_right (mul_nonneg a0.le (mul_nonneg (by linarith) (by linarith)))
      rw [eq d (by omega) (by omega), eq (d + 1) (by omega) (by omega)]
      have h := (abs_le.1 (pin_interp zero_le_one le_rfl (d * hD) hD w w0 w1)).1
      rw [show (d:ℝ) * hD + hD = ((d + 1 : ℕ) : ℝ) * hD by push_cast; ring] at h
      have g : pin 1 (d * hD + w * hD) ≤ bump (cos (d * hD + w * hD) ^ 2) := by rw [pin_one]; exact le_max_right _ _
      linarith

/-- The error of one gap. -/
noncomputable def eps : ℝ := (1 / (2 * π) + 5 / 2 * acc) / 8 * hD ^ 2

lemma eps_split : eps = 1 / (2 * π) / 8 * hD ^ 2 + 5 / 2 * acc / 8 * hD ^ 2 := by unfold eps; ring

lemma gap_cell {d : ℕ} (hd : d < 240) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    gapf (d * hD + w * hD) ≤ (1 - w) * Fv d + w * Fv (d + 1) + eps := by
  have h := gapf_interp (d * hD) hD w w0 w1
  rw [show (d:ℝ) * hD + hD = ((d + 1 : ℕ) : ℝ) * hD by push_cast; ring] at h
  have a := mul_le_mul_of_nonneg_left (gapf_le hd.le) (sub_nonneg.2 w1)
  have b := mul_le_mul_of_nonneg_left (gapf_le (show d + 1 ≤ 240 by omega)) w0
  have a0 : 0 < acc := by norm_num [acc]
  have : 0 ≤ 5 / 2 * acc / 8 * hD ^ 2 := by positivity
  rw [eps_split]; linarith

lemma psi_cell {d : ℕ} (hd : d < 240) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    gapf (d * hD + w * hD) - bump (cos (d * hD + w * hD) ^ 2) ≤
      (1 - w) * (Fv d - pv d) + w * (Fv (d + 1) - pv (d + 1)) + eps := by
  have h := gapf_interp (d * hD) hD w w0 w1
  rw [show (d:ℝ) * hD + hD = ((d + 1 : ℕ) : ℝ) * hD by push_cast; ring] at h
  have a := mul_le_mul_of_nonneg_left (gapf_le hd.le) (sub_nonneg.2 w1)
  have b := mul_le_mul_of_nonneg_left (gapf_le (show d + 1 ≤ 240 by omega)) w0
  have a' := mul_le_mul_of_nonneg_left (pv_le hd.le) (sub_nonneg.2 w1)
  have b' := mul_le_mul_of_nonneg_left (pv_le (show d + 1 ≤ 240 by omega)) w0
  have c := bump_low_interp hd w w0 w1
  rw [eps_split]; linarith

/-! ### The prefix bounds -/

noncomputable def qv (j : ℕ) : ℝ := (qI.getD j 0 : ℤ) / 10 ^ 10

def startsOK : List ℤ → List ℤ → Bool
  | g :: gs, q :: qs => gapsOK (q + g) FI pI (q :: qs) && startsOK gs qs
  | _, [] => true
  | [], _ :: _ => false

def gFull : List ℤ := (List.range 241).map fun i => gI.getD (min i (240 - i)) 0

theorem starts_ok : startsOK gFull qI = true := by decide +kernel

lemma gapsOK_get (s : ℤ) : ∀ (fs ps qs : List ℤ), gapsOK s fs ps qs = true → ∀ d < qs.length,
    s + (fs.getD d 0 - ps.getD d 0) ≤ qs.getD d 0
  | _, _, [], _, d, hd => by simp at hd
  | [], _, _ :: _, h, _, _ => by simp [gapsOK] at h
  | _ :: _, [], _ :: _, h, _, _ => by simp [gapsOK] at h
  | f :: fs, p :: ps, q :: qs, h, d, hd => by
      simp only [gapsOK, Bool.and_eq_true, decide_eq_true_eq] at h
      cases d with
      | zero => simpa using h.1
      | succ d => simpa using gapsOK_get s fs ps qs h.2 d (by simpa using hd)

lemma startsOK_get : ∀ (gs qs : List ℤ), startsOK gs qs = true → ∀ i d, i + d < qs.length →
    qs.getD i 0 + gs.getD i 0 + (FI.getD d 0 - pI.getD d 0) ≤ qs.getD (i + d) 0
  | _, [], _, i, d, h => by simp at h
  | [], _ :: _, h, _, _, _ => by simp [startsOK] at h
  | g :: gs, q :: qs, h, i, d, hd => by
      simp only [startsOK, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using gapsOK_get (q + g) FI pI (q :: qs) h.1 d (by simpa using hd)
      | succ i =>
        have := startsOK_get gs qs h.2 i d (by simp only [List.length_cons] at hd; omega)
        rw [show i + 1 + d = i + d + 1 by omega]
        simpa using this

lemma len_q : qI.length = 241 := by decide +kernel

lemma vertex {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 240) : qv i + gv i + (Fv (j - i) - pv (j - i)) ≤ qv j := by
  have h := startsOK_get gFull qI starts_ok i (j - i) (by rw [len_q]; omega)
  rw [show i + (j - i) = j by omega] at h
  have e : gFull.getD i 0 = gI.getD (min i (240 - i)) 0 := by
    unfold gFull
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  rw [e] at h
  have h : ((qI.getD i 0 : ℤ) : ℝ) + ((gI.getD (min i (240 - i)) 0 : ℤ) : ℝ) +
      (((FI.getD (j - i) 0 : ℤ) : ℝ) - ((pI.getD (j - i) 0 : ℤ) : ℝ)) ≤ ((qI.getD j 0 : ℤ) : ℝ) := by exact_mod_cast h
  unfold qv gv Fv pv
  linarith

lemma vertex_last {i : ℕ} (hi : i ≤ 240) : qv i + gv i + Fv (240 - i) ≤ qv 240 := by
  have h : ∀ i < 241, qI.getD i 0 + gI.getD (min i (240 - i)) 0 + FI.getD (240 - i) 0 ≤ qI.getD 240 0 := by decide +kernel
  have h := h i (by omega)
  have h : ((qI.getD i 0 : ℤ) : ℝ) + ((gI.getD (min i (240 - i)) 0 : ℤ) : ℝ) +
      ((FI.getD (240 - i) 0 : ℤ) : ℝ) ≤ ((qI.getD 240 0 : ℤ) : ℝ) := by exact_mod_cast h
  unfold qv gv Fv
  linarith

lemma vertex_first {j : ℕ} (hj : j ≤ 240) : Fv j ≤ qv j := by
  have h : ∀ i < 241, FI.getD i 0 ≤ qI.getD i 0 := by decide +kernel
  have h : ((FI.getD j 0 : ℤ) : ℝ) ≤ ((qI.getD j 0 : ℤ) : ℝ) := by exact_mod_cast h j (by omega)
  unfold qv Fv
  linarith

/-- The prefix bound as a function of the angle. -/
noncomputable def Qf (t : ℝ) : ℝ := pl qv (t / hD)

lemma coords {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : ∃ (i : ℕ) (w : ℝ), i < 240 ∧ 0 ≤ w ∧ w ≤ 1 ∧ t = i * hD + w * hD ∧
    Gf t = (1 - w) * gv i + w * gv (i + 1) ∧ Qf t = (1 - w) * qv i + w * qv (i + 1) := by
  have p := hD_pos
  obtain ⟨i, w, hi, w0, w1, e⟩ := cell (n := 240) (by norm_num) (div_nonneg h0 p.le)
    ((div_le_iff₀ p).2 (by push_cast; rw [mid]; exact h1))
  exact ⟨i, w, hi, w0, w1, by rw [← add_mul, ← e, div_mul_cancel₀ _ p.ne'], by unfold Gf; rw [e, pl_eq _ _ w0 w1],
    by unfold Qf; rw [e, pl_eq _ _ w0 w1]⟩

/-- **One step** from the mark `a` to the mark `b`. -/
theorem step {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ π / 2) :
    Qf a + Gf a + gapf (b - a) - bump (cos (b - a) ^ 2) ≤ Qf b + eps := by
  have p := hD_pos
  obtain ⟨i, α, hi, α0, α1, ea, ga, qa⟩ := coords h0 (hab.le.trans h1)
  obtain ⟨j, β, hj, β0, β1, eb, -, qb⟩ := coords (h0.trans hab.le) h1
  rw [ga, qa, qb]
  have lt : (i:ℝ) + α < j + β := by
    rw [ea, eb] at hab; exact lt_of_mul_lt_mul_right (by linarith) p.le
  rcases le_or_gt α β with h | h
  · have hij : i ≤ j := by
      by_contra hc
      have : (j:ℝ) + 1 ≤ i := by exact_mod_cast not_le.1 hc
      linarith
    have e : b - a = ((j - i : ℕ) : ℝ) * hD + (β - α) * hD := by rw [ea, eb, Nat.cast_sub hij]; ring
    rw [e]
    have c := psi_cell (d := j - i) (by omega) (sub_nonneg.2 h) (by linarith)
    have v1 := mul_le_mul_of_nonneg_left (vertex hij hj.le) (sub_nonneg.2 β1)
    have v2 := mul_le_mul_of_nonneg_left (vertex (show i ≤ j + 1 by omega) (by omega)) (sub_nonneg.2 h)
    have v3 := mul_le_mul_of_nonneg_left (vertex (show i + 1 ≤ j + 1 by omega) (by omega)) α0
    rw [show j + 1 - i = j - i + 1 by omega] at v2
    rw [show j + 1 - (i + 1) = j - i by omega] at v3
    linarith
  · have hij : i + 1 ≤ j := by
      by_contra hc
      have : (j:ℝ) ≤ i := by exact_mod_cast (show j ≤ i by omega)
      linarith
    have e : b - a = ((j - (i + 1) : ℕ) : ℝ) * hD + (1 + β - α) * hD := by
      rw [ea, eb, Nat.cast_sub hij]; push_cast; ring
    rw [e]
    have c := psi_cell (d := j - (i + 1)) (by omega) (show 0 ≤ 1 + β - α by linarith) (by linarith)
    rw [show j - (i + 1) + 1 = j - i by omega] at c
    have v1 := mul_le_mul_of_nonneg_left (vertex (show i ≤ j by omega) hj.le) (sub_nonneg.2 α1)
    have v2 := mul_le_mul_of_nonneg_left (vertex hij hj.le) (sub_nonneg.2 h.le)
    have v3 := mul_le_mul_of_nonneg_left (vertex (show i + 1 ≤ j + 1 by omega) (by omega)) β0
    rw [show j + 1 - (i + 1) = j - i by omega] at v3
    linarith

/-- The last step, to the mate. -/
theorem step_last {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ π / 2) : Qf a + Gf a + gapf (π / 2 - a) ≤ qv 240 + eps := by
  obtain ⟨i, α, hi, α0, α1, ea, ga, qa⟩ := coords h0 h1
  have e : π / 2 - a = ((239 - i : ℕ) : ℝ) * hD + (1 - α) * hD := by
    rw [← mid, ea, Nat.cast_sub (by omega)]; push_cast; ring
  rw [e, ga, qa]
  have c := gap_cell (d := 239 - i) (by omega) (sub_nonneg.2 α1) (by linarith)
  rw [show 239 - i + 1 = 240 - i by omega] at c
  have v1 := mul_le_mul_of_nonneg_left (vertex_last (show i ≤ 240 by omega)) (sub_nonneg.2 α1)
  have v2 := mul_le_mul_of_nonneg_left (vertex_last (show i + 1 ≤ 240 by omega)) α0
  rw [show 240 - (i + 1) = 239 - i by omega] at v2
  linarith

/-- The first step, from the mate. -/
theorem step_first {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ π / 2) : gapf b ≤ Qf b + eps := by
  obtain ⟨i, α, hi, α0, α1, ea, ga, qa⟩ := coords h0 h1
  rw [qa, ea]
  have c := gap_cell hi α0 α1
  have v1 := mul_le_mul_of_nonneg_left (vertex_first (show i ≤ 240 by omega)) (sub_nonneg.2 α1)
  have v2 := mul_le_mul_of_nonneg_left (vertex_first (show i + 1 ≤ 240 by omega)) α0
  linarith

/-- Without marks. -/
theorem no_mark : 1 / 3 ≤ qv 240 := by
  have h : (3333333334 : ℤ) ≤ qI.getD 240 0 := by decide +kernel
  have h : (3333333334 : ℝ) ≤ ((qI.getD 240 0 : ℤ) : ℝ) := by exact_mod_cast h
  unfold qv; rw [le_div_iff₀ (by norm_num)]; linarith

end TenRequired
