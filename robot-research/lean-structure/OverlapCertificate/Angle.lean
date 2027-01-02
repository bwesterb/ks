import OverlapCertificate.Check
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lower bounds of the distance of two centres
-/

open Finset Real
namespace OverlapCertificate

theorem arctan_series (m : ℕ) {w : ℝ} (w0 : 0 ≤ w) : ∑ j ∈ range m, (w ^ (4 * j + 1) / ((4 * j + 1 : ℕ) : ℝ) - w ^ (4 * j + 3) / ((4 * j + 3 : ℕ) : ℝ)) ≤ arctan w := by
  have geo : ∀ t : ℝ, (∑ j ∈ range m, (t ^ (4 * j) - t ^ (4 * j + 2))) * (1 + t ^ 2) = 1 - t ^ (4 * m) := fun t => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, add_mul, ih]; ring
  have d : ∀ t : ℝ, HasDerivAt (fun t => arctan t - ∑ j ∈ range m, (t ^ (4 * j + 1) / ((4 * j + 1 : ℕ) : ℝ) - t ^ (4 * j + 3) / ((4 * j + 3 : ℕ) : ℝ))) (1 / (1 + t ^ 2) - ∑ j ∈ range m, (t ^ (4 * j) - t ^ (4 * j + 2))) t := fun t => by
    refine (hasDerivAt_arctan t).sub (HasDerivAt.fun_sum fun j _ => ?_)
    have a := (hasDerivAt_pow (4 * j + 1) t).div_const ((4 * j + 1 : ℕ) : ℝ)
    have b := (hasDerivAt_pow (4 * j + 3) t).div_const ((4 * j + 3 : ℕ) : ℝ)
    rw [mul_div_cancel_left₀ _ (by positivity)] at a b
    exact a.sub b
  have mono : Monotone fun t : ℝ => arctan t - ∑ j ∈ range m, (t ^ (4 * j + 1) / ((4 * j + 1 : ℕ) : ℝ) - t ^ (4 * j + 3) / ((4 * j + 3 : ℕ) : ℝ)) := by
    refine monotone_of_deriv_nonneg (fun t => (d t).differentiableAt) fun t => ?_
    rw [(d t).deriv]
    have p : 0 < 1 + t ^ 2 := by positivity
    have q : (0 : ℝ) ≤ t ^ (4 * m) := by rw [show 4 * m = 2 * (2 * m) by ring, pow_mul]; positivity
    rw [sub_nonneg, le_div_iff₀ p, geo]; linarith
  have := mono w0
  simp only [arctan_zero] at this
  have z : ∑ j ∈ range m, ((0 : ℝ) ^ (4 * j + 1) / ((4 * j + 1 : ℕ) : ℝ) - 0 ^ (4 * j + 3) / ((4 * j + 3 : ℕ) : ℝ)) = 0 := sum_eq_zero fun j _ => by simp
  rw [z] at this; linarith

/-- The logarithm of the sine lies below its tangent (near the point of contact). -/
theorem growth {c s : ℝ} (c0 : 0 ≤ c) (s1 : |s| ≤ 1) (cs : c * |s| ≤ 1) : cos s + c * sin s ≤ exp (c * s) := by
  have e := add_one_le_exp (c * s)
  rcases le_total 0 s with k | k
  · have := mul_le_mul_of_nonneg_left (sin_le k) c0
    linarith [cos_le_one s]
  · obtain ⟨v, rfl⟩ : ∃ v, s = -v := ⟨-s, by ring⟩
    have v0 : 0 ≤ v := by linarith
    rw [abs_neg, abs_of_nonneg v0] at s1 cs
    rcases v0.eq_or_lt with rfl | v0
    · simp
    rw [cos_neg, sin_neg]
    have a : v - v ^ 3 / 6 < sin v := sin_gt_sub_cube v0
    have b : v / 2 - (v / 2) ^ 3 / 6 < sin (v / 2) := sin_gt_sub_cube (by linarith)
    have b' : 3 / 8 * v ≤ sin (v / 2) := by nlinarith [mul_pos v0 v0]
    have h : cos v = 1 - 2 * sin (v / 2) ^ 2 := by
      have := cos_sq_add_sin_sq (v / 2); rw [show v = 2 * (v / 2) by ring, cos_two_mul, show 2 * (v / 2) / 2 = v / 2 by ring]; linarith
    have h2 : (3 / 8 * v) ^ 2 ≤ sin (v / 2) ^ 2 := pow_le_pow_left₀ (by positivity) b' 2
    have h3 : c * (v - v ^ 3 / 6) ≤ c * sin v := mul_le_mul_of_nonneg_left a.le c0
    have h4 : c * v * v ^ 2 ≤ 1 * v ^ 2 := mul_le_mul_of_nonneg_right cs (by positivity)
    simp only [mul_neg] at e ⊢
    nlinarith

/-- **The tangent** of `arcsin (exp x)` at the point `log (sin α)`. -/
theorem arcsin_tangent {α x₀ d : ℝ} (a0 : 0 < α) (a1 : α < π / 2) (hs : sin α ≤ exp x₀) (d1 : |d| ≤ 1) (dt : |d| * tan α ≤ 1) (le : x₀ + d ≤ 0) :
    α + d * tan α ≤ arcsin (exp (x₀ + d)) := by
  have sp := sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have cp : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, a1⟩
  have tp : 0 < tan α := tan_pos_of_pos_of_lt_pi_div_two a0 a1
  have key : ∀ e : ℝ, |e| ≤ |d| → sin (α + e * tan α) ≤ exp (x₀ + e) := fun e he => by
    have g := growth (c := cos α / sin α) (s := e * tan α) (by positivity) (by rw [abs_mul, abs_of_pos tp]; exact (mul_le_mul_of_nonneg_right he tp.le).trans dt) (by
      rw [abs_mul, abs_of_pos tp, tan_eq_sin_div_cos]; refine le_trans (le_of_eq ?_) (he.trans d1); field_simp)
    rw [show cos α / sin α * (e * tan α) = e by rw [tan_eq_sin_div_cos]; field_simp] at g
    rw [sin_add, exp_add]
    have h := mul_le_mul_of_nonneg_left g sp.le
    have h' := mul_le_mul_of_nonneg_right hs (exp_pos e).le
    refine le_trans (le_of_eq ?_) (h.trans h'); field_simp
  have k : α + d * tan α ≤ π / 2 := by
    by_contra n
    have n := not_le.1 n
    have d0 : 0 < d := by
      by_contra q
      have := mul_nonneg (show 0 ≤ -d by linarith) tp.le; linarith
    set e := (π / 2 - α) / tan α with he
    have e0 : 0 ≤ e := div_nonneg (by linarith) tp.le
    have ed : e < d := by rw [he, div_lt_iff₀ tp]; linarith
    have := key e (by rw [abs_of_nonneg e0, abs_of_pos d0]; exact ed.le)
    rw [he, div_mul_cancel₀ _ tp.ne', show α + (π / 2 - α) = π / 2 by ring, sin_pi_div_two, ← he, one_le_exp_iff] at this
    linarith
  by_cases k' : -(π / 2) ≤ α + d * tan α
  · exact (le_arcsin_iff_sin_le ⟨k', k⟩ ⟨by linarith [exp_pos (x₀ + d)], exp_le_one_iff.2 le⟩).2 (key d le_rfl)
  · exact (not_le.1 k').le.trans (neg_pi_div_two_le_arcsin _)

theorem div_cast_le (a : ℕ) {b : ℕ} (b0 : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast b0)]
  exact_mod_cast (Nat.lt_div_mul_add b0 |>.le.trans (by rw [add_mul, one_mul]) : a ≤ (a / b + 1) * b)

theorem exp_low : (968829471418 : ℝ) / 1000000000000 ≤ exp (-(19 / 600)) := by
  have h := exp_bound' (x := 19 / 600) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num)) ?_
  norm_num [sum_range_succ, Nat.factorial]

theorem exp_high : exp (-(19 / 600)) ≤ (968829471420 : ℝ) / 1000000000000 := by
  have h := sum_le_exp_of_nonneg (x := 19 / 600) (by norm_num) 6
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  norm_num [sum_range_succ, Nat.factorial]

theorem angle_of_cos {x δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 2) (h : cos (2 * π * δ) = -exp x) : 2 * δ = 1 / 2 + arcsin (exp x) / π := by
  have p := pi_pos
  have := arccos_cos (x := 2 * π * δ) (by positivity) (by nlinarith)
  rw [h, arccos_neg, arccos_eq_pi_div_two_sub_arcsin] at this
  field_simp; linarith

set_option maxHeartbeats 1000000 in
/-- **The table**: between the grid points the distance is at least the value between the two entries. -/
theorem table {k : ℕ} (hk : k < 120) {τ δ : ℝ} (t0 : -(k + 1 : ℝ) ≤ τ) (t1 : τ ≤ -k) (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 2) (h : cos (2 * π * δ) = -exp (τ * (19 / 300))) :
    (-k - τ) * ((qt (k + 1) : ℝ) / 1000000000000) + (τ + k + 1) * ((qt k : ℝ) / 1000000000000) ≤ 2 * δ := by
  have T := allTo_spec tang_ok k hk
  simp only [tang, Bool.and_eq_true, Nat.ble_eq] at T
  obtain ⟨⟨a1, a2⟩, s1, l1, r1⟩ := T
  set a := wt k with ha
  have lt : a ^ 2 ≤ 1000000000000 ^ 2 := by omega
  have up' : (sumTo (up a) 20 : ℝ) ≤ 1000000000000 * ∑ j ∈ range 20, ((a : ℝ) / 1000000000000) ^ (4 * j + 1) / ((4 * j + 1 : ℕ) : ℝ) := by
    rw [sumTo_eq, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun j _ => Nat.cast_div_le.trans (le_of_eq ?_)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, div_pow]; push_cast; field_simp
  have dn' : 1000000000000 * ∑ j ∈ range 20, ((a : ℝ) / 1000000000000) ^ (4 * j + 3) / ((4 * j + 3 : ℕ) : ℝ) ≤ sumTo (dn a) 20 := by
    rw [sumTo_eq, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := div_cast_le (1000000000000 * a ^ (4 * j + 3)) (b := 1000000000000 ^ (4 * j + 3) * (4 * j + 3)) (by positivity)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (Nat.cast_succ _).symm))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, div_pow]; push_cast; field_simp
  generalize sumTo (up a) 20 = X at *
  generalize sumTo (dn a) 20 = Y at *
  generalize qt (k + 1) = q1 at *
  generalize qt k = q0 at *
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast a1
  have a2 : 38 * (a : ℝ) * 1000000000000 + 600 * (a : ℝ) ^ 2 ≤ 600 * 1000000000000 ^ 2 := by exact_mod_cast a2
  have s1 : 2 * (a : ℝ) * 1000000000000 * 1000000000000 ^ (2 * k + 1) ≤ (1000000000000 ^ 2 + (a : ℝ) ^ 2) * 968829471418 ^ (2 * k + 1) := by exact_mod_cast s1
  have l1 : ((q1 : ℝ) * 3141593 + 2 * Y * 1000000) * 600 * (1000000000000 ^ 2 - (a : ℝ) ^ 2) + 38 * a * 1000000000000 ^ 2 * 1000000 ≤ (1200000000 * X + 500000000000 * 3141593 * 600) * (1000000000000 ^ 2 - (a : ℝ) ^ 2) := by
    have := (Nat.cast_le (α := ℝ)).2 l1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul _ (_ - _), Nat.cast_sub lt] at this
    push_cast at this; refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> norm_num
  have r1 : ((q0 : ℝ) * 3141593 + 2 * Y * 1000000) * 600 * (1000000000000 ^ 2 - (a : ℝ) ^ 2) ≤ (1200000000 * X + 500000000000 * 3141593 * 600) * (1000000000000 ^ 2 - (a : ℝ) ^ 2) + 38 * a * 1000000000000 ^ 2 * 1000000 := by
    have := (Nat.cast_le (α := ℝ)).2 r1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul _ (_ - _), Nat.cast_sub lt] at this
    push_cast at this; refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> norm_num
  set w : ℝ := (a : ℝ) / 1000000000000 with hw
  have aw : (a : ℝ) = 1000000000000 * w := by rw [hw]; ring
  have w0 : 0 < w := by positivity
  clear_value w; clear hw
  rw [aw] at a2 s1 l1 r1
  have w2 : 38 * w + 600 * w ^ 2 ≤ 600 := by nlinarith
  have w1 : w < 1 := by nlinarith
  have den : 0 < 1 - w ^ 2 := by nlinarith
  have ser := arctan_series 20 w0.le
  rw [sum_sub_distrib] at ser
  set α := 2 * arctan w with hα
  have A : 2 * ((X : ℝ) - Y) ≤ 1000000000000 * α := by rw [hα]; linarith
  have α0 : 0 < α := by have := arctan_pos.2 w0; rw [hα]; linarith
  have α1 : α < π / 2 := by have := arctan_strictMono w1; rw [arctan_one] at this; rw [hα]; linarith
  have tα : tan α = 2 * w / (1 - w ^ 2) := by rw [hα, tan_two_mul, tan_arctan]
  have sα : sin α = 2 * w / (1 + w ^ 2) := by
    rw [hα, sin_two_mul, sin_arctan, cos_arctan]
    have : √(1 + w ^ 2) ^ 2 = 1 + w ^ 2 := sq_sqrt (by positivity)
    have p : 0 < √(1 + w ^ 2) := by positivity
    field_simp; rw [this]
  have t2 : 19 / 600 * tan α ≤ 1 := by rw [tα, ← mul_div_assoc, div_le_one den]; linarith
  have tp : 0 < tan α := tan_pos_of_pos_of_lt_pi_div_two α0 α1
  have sin_le : sin α ≤ exp (-((2 * k + 1 : ℕ) : ℝ) * (19 / 600)) := by
    rw [show -((2 * k + 1 : ℕ) : ℝ) * (19 / 600) = ((2 * k + 1 : ℕ) : ℝ) * (-(19 / 600)) by ring, exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) exp_low _)
    rw [sα, div_pow (968829471418 : ℝ), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the line through the two end points
  have at_end : ∀ d : ℝ, |d| ≤ 19 / 600 → -((2 * k + 1 : ℕ) : ℝ) * (19 / 600) + d ≤ 0 → α + d * tan α ≤ arcsin (exp (-((2 * k + 1 : ℕ) : ℝ) * (19 / 600) + d)) := fun d hd le =>
    arcsin_tangent α0 α1 sin_le (hd.trans (by norm_num)) ((mul_le_mul_of_nonneg_right hd tp.le).trans t2) le
  have L := at_end (τ * (19 / 300) + ((2 * k + 1 : ℕ) : ℝ) * (19 / 600)) (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  rw [show -((2 * k + 1 : ℕ) : ℝ) * (19 / 600) + (τ * (19 / 300) + ((2 * k + 1 : ℕ) : ℝ) * (19 / 600)) = τ * (19 / 300) by ring] at L
  rw [angle_of_cos d0 d1 h]
  have P := pi_lt_d6
  have pp := pi_pos
  have tw : tan α * (1 - w ^ 2) = 2 * w := by rw [tα]; field_simp
  -- the two entries
  have e1 : (q1 : ℝ) / 1000000000000 ≤ 1 / 2 + (α - 19 / 600 * tan α) / 3141593 * 1000000 := by
    have : ((q1 : ℝ) * 3141593 + 2 * Y * 1000000) * 600 + 19 * tan α * 1000000000000 * 1000000 ≤ 1200000000 * X + 500000000000 * 3141593 * 600 := by
      refine le_of_mul_le_mul_right ?_ den
      rw [add_mul, show 19 * tan α * 1000000000000 * 1000000 * (1 - w ^ 2) = 19 * 1000000000000 * 1000000 * (tan α * (1 - w ^ 2)) by ring, tw]
      linarith
    rw [div_le_iff₀ (by norm_num)]; linarith
  have e0 : (q0 : ℝ) / 1000000000000 ≤ 1 / 2 + (α + 19 / 600 * tan α) / 3141593 * 1000000 := by
    have : ((q0 : ℝ) * 3141593 + 2 * Y * 1000000) * 600 ≤ 1200000000 * X + 500000000000 * 3141593 * 600 + 19 * tan α * 1000000000000 * 1000000 := by
      refine le_of_mul_le_mul_right ?_ den
      rw [add_mul _ _ (1 - w ^ 2), show 19 * tan α * 1000000000000 * 1000000 * (1 - w ^ 2) = 19 * 1000000000000 * 1000000 * (tan α * (1 - w ^ 2)) by ring, tw]
      linarith
    rw [div_le_iff₀ (by norm_num)]; linarith
  have f1 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ -(k : ℝ) - τ by linarith)
  have f0 := mul_le_mul_of_nonneg_left e0 (show 0 ≤ τ + k + 1 by linarith)
  have M : 0 ≤ arcsin (exp (τ * (19 / 300))) := arcsin_nonneg.2 (exp_pos _).le
  have D : arcsin (exp (τ * (19 / 300))) / 3141593 * 1000000 ≤ arcsin (exp (τ * (19 / 300))) / π := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) pp]; nlinarith
  push_cast at L
  have : (-(k : ℝ) - τ) * (1 / 2 + (α - 19 / 600 * tan α) / 3141593 * 1000000) + (τ + k + 1) * (1 / 2 + (α + 19 / 600 * tan α) / 3141593 * 1000000) = 1 / 2 + (α + (τ * (19 / 300) + (2 * k + 1) * (19 / 600)) * tan α) / 3141593 * 1000000 := by ring
  have : (α + (τ * (19 / 300) + (2 * k + 1) * (19 / 600)) * tan α) / 3141593 * 1000000 ≤ arcsin (exp (τ * (19 / 300))) / 3141593 * 1000000 := by linarith
  linarith

end OverlapCertificate
