import LensEstimate.Lens
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The inequality in one variable for the factor 85 and `sin ρ = 13/80`: `LensNumbers 85 (13/80) 2`

For `1/5 ≤ z` by algebra; for `z < 1/5` on 500 intervals of width `1/2500`, rational arithmetic in the kernel.
-/

open Set

namespace LensEstimate

/-- Lower bound of `70 z² (1-z²)(1-2z²)²` on `[a, b]`. -/
def gLow (a b : ℚ) : ℚ := 70 * a ^ 2 * (1 - b ^ 2) * (1 - 2 * b ^ 2) ^ 2
/-- Upper bound of the argument of `Φ`. -/
def uUp (b : ℚ) : ℚ := 495784 / 100000 * (b * (1 + b ^ 2 / 2 + b ^ 4 / 2))
def dLow (b : ℚ) : ℚ := 1 - 4323 / 169 * b ^ 2

/-- The check on one interval. -/
def okAt (a b : ℚ) : Bool :=
  decide (2 ≤ gLow a b) || (decide (uUp b ≤ 1) && decide (0 ≤ dLow b) && decide ((2 - gLow a b) ^ 2 ≤ (381 / 100 * (1 - uUp b)) ^ 2 * dLow b))

set_option maxRecDepth 10000 in
theorem all_ok : ∀ i < 500, okAt ((i : ℕ) / 2500) (((i : ℕ) + 1) / 2500) = true := by decide +kernel

/-- `1/√(1 - z²) ≤ 1 + z²/2 + z⁴/2` for `z² ≤ 1/25`. -/
lemma root_series {z : ℝ} (h : z ^ 2 ≤ 1 / 25) : 1 ≤ (1 + z ^ 2 / 2 + z ^ 4 / 2) * √(1 - z ^ 2) := by
  have w0 := sq_nonneg z
  rw [show z ^ 4 = (z ^ 2) ^ 2 by ring]
  generalize z ^ 2 = w at *
  have s := Real.sqrt_nonneg (1 - w)
  have s2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - w)
  refine (one_le_sq_iff₀ (by positivity)).1 ?_
  rw [mul_pow, s2]
  have h2 : w ^ 2 ≤ 1 / 25 := (pow_le_pow_left₀ w0 h 2).trans (by norm_num)
  have h3 : w ^ 3 ≤ 1 / 25 := (pow_le_pow_left₀ w0 h 3).trans (by norm_num)
  have k := mul_nonneg (sq_nonneg w) (by linarith : 0 ≤ 1 / 4 - 3 / 4 * w - w ^ 2 / 4 - w ^ 3 / 4)
  linarith

set_option maxHeartbeats 1000000 in
theorem numbers : LensNumbers 85 (13 / 80) 2 := by
  intro z z0 z1
  have hπ := Real.pi_pos
  have t0 : 0 ≤ 85 * (4 * (13 / 80 : ℝ) ^ 2 * √(1 - z ^ 2) / Real.pi * Phi (√(2 / 3) * (√(1 - (13 / 80) ^ 2) / (13 / 80)) * (z / √(1 - z ^ 2)))) := by
    have := Phi_nonneg (√(2 / 3) * (√(1 - (13 / 80) ^ 2) / (13 / 80)) * (z / √(1 - z ^ 2)))
    positivity
  rcases le_or_gt (1 / 5) z with h | h
  · -- `y = (1 - 2z²)²` lies between `1/4` and `(23/25)²`
    have w1 : 1 / 25 ≤ z ^ 2 := by nlinarith
    have w2 : z ^ 2 ≤ 1 / 4 := by nlinarith
    generalize z ^ 2 = w at w1 w2 t0 ⊢
    have y1 : 1 / 4 ≤ (1 - 2 * w) ^ 2 := by nlinarith
    have y2 : (1 - 2 * w) ^ 2 ≤ 529 / 625 := by nlinarith
    have e : 70 * w * (1 - w) * (1 - 2 * w) ^ 2 = 35 / 2 * ((1 - 2 * w) ^ 2 * (1 - (1 - 2 * w) ^ 2)) := by ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 y1) (sub_nonneg.2 y2)]
  -- the interval
  obtain ⟨i, hi, hi'⟩ : ∃ i : ℕ, (i : ℝ) ≤ 2500 * z ∧ 2500 * z < i + 1 := ⟨⌊2500 * z⌋₊, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have i5 : i < 500 := by
    have : (i : ℝ) < 500 := by linarith
    exact_mod_cast this
  have ok := all_ok i i5
  obtain ⟨a, ha⟩ : ∃ a : ℚ, a = (i : ℕ) / 2500 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℚ, b = ((i : ℕ) + 1) / 2500 := ⟨_, rfl⟩
  rw [← ha, ← hb] at ok
  have ha' : (a : ℝ) = i / 2500 := by rw [ha]; push_cast; rfl
  have hb' : (b : ℝ) = (i + 1) / 2500 := by rw [hb]; push_cast; rfl
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have a0 : (0:ℝ) ≤ a := by rw [ha']; positivity
  have az : (a:ℝ) ≤ z := by rw [ha']; linarith
  have zb : z ≤ b := by rw [hb']; linarith
  have b5 : (b:ℝ) ≤ 1 / 5 := by
    have : (i:ℝ) + 1 ≤ 500 := by exact_mod_cast i5
    rw [hb']; linarith
  have b0 : (0:ℝ) ≤ b := z0.trans zb
  have g1 : ((gLow a b : ℚ) : ℝ) ≤ 70 * z ^ 2 * (1 - z ^ 2) * (1 - 2 * z ^ 2) ^ 2 := by
    unfold gLow; push_cast
    have zz : z ^ 2 ≤ (b:ℝ) ^ 2 := by gcongr
    have bb : (b:ℝ) ^ 2 ≤ 1 / 25 := by nlinarith
    have : 0 ≤ 1 - 2 * (b:ℝ) ^ 2 := by linarith
    have : 0 ≤ 1 - (b:ℝ) ^ 2 := by linarith
    have : 0 ≤ 1 - z ^ 2 := by linarith
    gcongr
  unfold okAt at ok
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at ok
  rcases ok with ok | ⟨⟨o1, o2⟩, o3⟩
  · have : (2:ℝ) ≤ ((gLow a b : ℚ) : ℝ) := by exact_mod_cast ok
    linarith
  have o1 : ((uUp b : ℚ) : ℝ) ≤ 1 := by exact_mod_cast o1
  have o2 : (0:ℝ) ≤ ((dLow b : ℚ) : ℝ) := by exact_mod_cast o2
  have o3 : (2 - ((gLow a b : ℚ) : ℝ)) ^ 2 ≤ (381 / 100 * (1 - ((uUp b : ℚ) : ℝ))) ^ 2 * ((dLow b : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 o3
    push_cast at this; exact this
  -- the argument of `Φ`
  have w0 : z ^ 2 ≤ 1 / 25 := by nlinarith
  have Cp : 0 < √(1 - z ^ 2) := Real.sqrt_pos.2 (by linarith)
  have C2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - z ^ 2)
  set C := √(1 - z ^ 2) with hC
  have t2 : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have k2 : √(1 - (13 / 80 : ℝ) ^ 2) ^ 2 = 6231 / 6400 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √(2 / 3 : ℝ) * (√(1 - (13 / 80 : ℝ) ^ 2) / (13 / 80)) := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have κ2 : κ ^ 2 = 4154 / 169 := by rw [hκ, mul_pow, div_pow, t2, k2]; norm_num
  have κ1 : κ ≤ 495784 / 100000 := by nlinarith
  rw [← hκ] at t0 ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = κ * (z / C) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have u1 : u ≤ ((uUp b : ℚ) : ℝ) := by
    have s1 : z / C ≤ z * (1 + z ^ 2 / 2 + z ^ 4 / 2) := by
      rw [div_le_iff₀ Cp, mul_assoc]
      refine le_mul_of_one_le_right z0 ?_
      exact root_series w0
    have s2 : z * (1 + z ^ 2 / 2 + z ^ 4 / 2) ≤ b * (1 + (b:ℝ) ^ 2 / 2 + (b:ℝ) ^ 4 / 2) := by gcongr
    rw [hu]; unfold uUp; push_cast
    exact mul_le_mul κ1 (s1.trans s2) (by positivity) (by norm_num)
  have u2 : u ≤ 1 := u1.trans o1
  have cu : C * √(1 - u ^ 2) = √(1 - 4323 / 169 * z ^ 2) := by
    nth_rw 1 [hC]
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    rw [hu, mul_pow, div_pow, κ2, C2]
    have : 1 - z ^ 2 ≠ 0 := by linarith
    field_simp; ring
  have cu2 : √((dLow b : ℚ) : ℝ) ≤ √(1 - 4323 / 169 * z ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    unfold dLow; push_cast
    have : z ^ 2 ≤ (b:ℝ) ^ 2 := by gcongr
    linarith
  have ph := Phi_ge u0 u2
  rw [← hu]
  have low : 381 / 100 * (1 - ((uUp b : ℚ) : ℝ)) * √((dLow b : ℚ) : ℝ) ≤ 85 * (4 * (13 / 80) ^ 2 * C / Real.pi * Phi u) := by
    have a1 : 381 / 100 ≤ 85 * (4 * (13 / 80 : ℝ) ^ 2) * (4 / 3) / Real.pi := by
      rw [le_div_iff₀ hπ]; have := Real.pi_lt_d4; norm_num at this ⊢; linarith
    calc 381 / 100 * (1 - ((uUp b : ℚ) : ℝ)) * √((dLow b : ℚ) : ℝ)
        ≤ 85 * (4 * (13 / 80 : ℝ) ^ 2) * (4 / 3) / Real.pi * (1 - u) * √(1 - 4323 / 169 * z ^ 2) := by
          have : 0 ≤ 1 - ((uUp b : ℚ) : ℝ) := by linarith
          gcongr
      _ = 85 * (4 * (13 / 80) ^ 2 * C / Real.pi * (4 / 3 * ((1 - u) * √(1 - u ^ 2)))) := by rw [← cu]; ring
      _ ≤ _ := by gcongr
  have fin : 2 - ((gLow a b : ℚ) : ℝ) ≤ 381 / 100 * (1 - ((uUp b : ℚ) : ℝ)) * √((dLow b : ℚ) : ℝ) := by
    refine le_of_sq_le_sq ?_ (by have : 0 ≤ 1 - ((uUp b : ℚ) : ℝ) := by linarith
                                 positivity)
    rw [mul_pow, Real.sq_sqrt o2]; exact o3
  linarith

open MeasureTheory Set
open PatternRule (dir)

/-- **The lens lemma**, (1) of 057z: `(2 - g(R))₊ ≤ 85 Pr[K(A) ∩ K(B)]`, caps with `sin ρ = 13/80`. -/
theorem lens : LensLemma 85 (13 / 80) 2 := fun a b ha hb => by
  have := lens_of_numbers (L := 85) (r := 13 / 80) (G := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) numbers ha hb
  rw [gg_eq] at this; exact this

end LensEstimate
