import WeightedWinners.Statement
import SharedWinner.Average

/-!
# The height at which a ray is beaten, as a function of the azimuth

`wave r s = r cos s / √(1 + r² cos² s)`: a horizontal ray at azimuth distance `s`, with its strength
multiplied by `r`, beats the vertical ray exactly at the heights below `|wave r s|`.  Its second
derivative is at most `1.12` for `0 ≤ r ≤ 1.04`, so linear interpolation on a mesh `h` has error at most
`0.14 h²`.
-/

namespace WeightedWinners

open Real

/-- A function with second derivative at most `C`: linear interpolation. -/
lemma interp {f f' f'' : ℝ → ℝ} {C : ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (hC : ∀ x, |f'' x| ≤ C) (a h w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |f (a + w * h) - ((1 - w) * f a + w * f (a + h))| ≤ C / 8 * h ^ 2 := by
  have conv : ∀ σ : ℝ, σ ^ 2 = 1 → ConvexOn ℝ Set.univ fun x => C / 2 * x ^ 2 + σ * f x := by
    intro σ hσ
    have d1 : ∀ x, HasDerivAt (fun x => C / 2 * x ^ 2 + σ * f x) (C * x + σ * f' x) x := fun x => by
      refine (((hasDerivAt_pow 2 x).const_mul (C / 2)).add ((h1 x).const_mul σ)).congr_deriv ?_
      push_cast; ring
    have d2 : ∀ x, HasDerivAt (fun x => C * x + σ * f' x) (C + σ * f'' x) x := fun x => by
      refine (((hasDerivAt_id x).const_mul C).add ((h2 x).const_mul σ)).congr_deriv ?_
      ring
    have e1 : deriv (fun x => C / 2 * x ^ 2 + σ * f x) = fun x => C * x + σ * f' x :=
      funext fun x => (d1 x).deriv
    refine convexOn_univ_of_deriv2_nonneg (fun x => (d1 x).differentiableAt) ?_ fun x => ?_
    · rw [e1]; exact fun x => (d2 x).differentiableAt
    · show 0 ≤ deriv (deriv _) x
      rw [e1, (d2 x).deriv]
      have := abs_le.1 (hC x)
      rcases (show σ = 1 ∨ σ = -1 by rw [← sq_eq_sq_iff_eq_or_eq_neg]; simpa using hσ) with rfl | rfl <;> linarith
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have key : ∀ σ : ℝ, σ ^ 2 = 1 → σ * (f (a + w * h) - ((1 - w) * f a + w * f (a + h))) ≤ C / 8 * h ^ 2 := by
    intro σ hσ
    have := (conv σ hσ).2 (Set.mem_univ a) (Set.mem_univ (a + h)) (sub_nonneg.2 w1) w0 (by ring)
    simp only [smul_eq_mul] at this
    rw [show (1 - w) * a + w * (a + h) = a + w * h by ring] at this
    have q : C / 2 * (w * (1 - w)) * h ^ 2 ≤ C / 8 * h ^ 2 := by
      have : w * (1 - w) ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
      nlinarith [mul_nonneg C0 (sq_nonneg h), mul_le_mul_of_nonneg_left this (mul_nonneg C0 (sq_nonneg h))]
    nlinarith
  rw [abs_le]
  have a1 := key 1 (by norm_num)
  have a2 := key (-1) (by norm_num)
  constructor <;> linarith

noncomputable def wave (r s : ℝ) : ℝ := r * cos s / √(1 + (r * cos s) ^ 2)

lemma root_pos (y : ℝ) : 0 < √(1 + y ^ 2) := sqrt_pos.2 (by positivity)

lemma hasDerivAt_root (r s : ℝ) : HasDerivAt (fun s => √(1 + (r * cos s) ^ 2))
    (-(r * cos s) * (r * sin s) / √(1 + (r * cos s) ^ 2)) s := by
  have h1 : HasDerivAt (fun s => 1 + (r * cos s) ^ 2) (2 * (r * cos s) * (-(r * sin s))) s := by
    refine ((((hasDerivAt_cos s).const_mul r).pow 2).const_add 1).congr_deriv ?_
    push_cast; ring
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  have := root_pos (r * cos s)
  field_simp

noncomputable def wave' (r s : ℝ) : ℝ := -(r * sin s) / √(1 + (r * cos s) ^ 2) ^ 3

noncomputable def wave'' (r s : ℝ) : ℝ :=
  -(r * cos s * (1 + 3 * r ^ 2 - 2 * (r * cos s) ^ 2)) / √(1 + (r * cos s) ^ 2) ^ 5

lemma hasDerivAt_wave (r s : ℝ) : HasDerivAt (wave r) (wave' r s) s := by
  have p := root_pos (r * cos s)
  have q : √(1 + (r * cos s) ^ 2) ^ 2 = 1 + (r * cos s) ^ 2 := sq_sqrt (by positivity)
  refine (((hasDerivAt_cos s).const_mul r).div (hasDerivAt_root r s) p.ne').congr_deriv ?_
  unfold wave'
  set R := √(1 + (r * cos s) ^ 2)
  field_simp
  linear_combination (-(r * sin s)) * q

lemma hasDerivAt_wave' (r s : ℝ) : HasDerivAt (wave' r) (wave'' r s) s := by
  have p := root_pos (r * cos s)
  have q : √(1 + (r * cos s) ^ 2) ^ 2 = 1 + (r * cos s) ^ 2 := sq_sqrt (by positivity)
  refine ((((hasDerivAt_sin s).const_mul r).neg).div ((hasDerivAt_root r s).pow 3)
    (pow_pos p 3).ne').congr_deriv ?_
  unfold wave''
  have t := sin_sq_add_cos_sq s
  simp only [Pi.neg_apply, Pi.pow_apply]
  set R := √(1 + (r * cos s) ^ 2)
  have : sin s ^ 2 = 1 - cos s ^ 2 := by linarith
  field_simp
  push_cast
  ring_nf
  rw [this]
  have q4 : R ^ 4 = (1 + r ^ 2 * cos s ^ 2) ^ 2 := by
    rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, q]; ring
  simp only [q4]
  linear_combination (r * cos s * (1 + r ^ 2 * cos s ^ 2)) * q

lemma wave''_le {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1.04) (s : ℝ) : |wave'' r s| ≤ 1.12 := by
  have p := root_pos (r * cos s)
  have q : √(1 + (r * cos s) ^ 2) ^ 2 = 1 + (r * cos s) ^ 2 := sq_sqrt (by positivity)
  unfold wave''
  set R := √(1 + (r * cos s) ^ 2)
  set y := r * cos s with hy
  have hy2 : y ^ 2 ≤ r ^ 2 := by
    rw [hy, mul_pow]; nlinarith [cos_sq_le_one s, sq_nonneg r]
  have r2 : r ^ 2 ≤ 1.0816 := by nlinarith
  rw [abs_div, abs_of_pos (pow_pos p 5), div_le_iff₀ (pow_pos p 5), abs_neg]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have e : (1.12 * R ^ 5) ^ 2 = 1.2544 * (1 + y ^ 2) ^ 5 := by rw [← q]; ring
  rw [e]
  have w0 := sq_nonneg y
  have a2 : (y * (1 + 3 * r ^ 2 - 2 * y ^ 2)) ^ 2 = y ^ 2 * (1 + 3 * r ^ 2 - 2 * y ^ 2) ^ 2 := by ring
  rw [a2]
  generalize y ^ 2 = w at *
  have a0 : 0 ≤ 1 + 3 * r ^ 2 - 2 * w := by nlinarith [sq_nonneg r]
  have a1 : 1 + 3 * r ^ 2 - 2 * w ≤ 4.2448 - 2 * w := by linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 a1 2) w0).trans ?_
  nlinarith [sq_nonneg (w - 0.2), pow_nonneg w0 3, pow_nonneg w0 4, pow_nonneg w0 5]

lemma wave_interp {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1.04) (a h w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |wave r (a + w * h) - ((1 - w) * wave r a + w * wave r (a + h))| ≤ 0.14 * h ^ 2 := by
  refine (interp (hasDerivAt_wave r) (hasDerivAt_wave' r) (wave''_le r0 r1) a h w w0 w1).trans_eq ?_
  norm_num

end WeightedWinners
