import Mathlib

/-!
# Lower bounds for the cosine: Taylor sums, for all `t ≥ 0`
-/

open Finset

namespace CapCircles

/-- A function with value 0 at 0 and a derivative that is nonnegative for `t ≥ 0`. -/
theorem nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, 0 ≤ t → 0 ≤ f' t) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s).deriv]
    rw [interior_Ici] at hs
    exact h s (le_of_lt hs)
  simpa [h0] using hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht

/-- Taylor sum of the cosine with `n` terms. -/
noncomputable def cosSum (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ range n, (-1) ^ k * t ^ (2 * k) / (2 * k).factorial
/-- Taylor sum of the sine with `n` terms. -/
noncomputable def sinSum (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1) ^ k * t ^ (2 * k + 1) / (2 * k + 1).factorial

theorem sinSum_deriv (n : ℕ) (t : ℝ) : HasDerivAt (sinSum n) (cosSum n t) t := by
  unfold sinSum cosSum
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (((hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const
    ((2 * k + 1).factorial : ℝ))
  convert h using 1
  have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

theorem cosSum_deriv (n : ℕ) (t : ℝ) : HasDerivAt (cosSum (n + 1)) (-sinSum n t) t := by
  have e : cosSum (n + 1) = fun t => (∑ k ∈ range n,
      (-1 : ℝ) ^ (k + 1) * t ^ (2 * k + 2) / (2 * k + 2).factorial) + 1 := by
    funext t
    unfold cosSum
    rw [sum_range_succ']
    simp [mul_add]
  rw [e]
  unfold sinSum
  rw [← sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun k _ => ?_).add_const 1
  have h := (((hasDerivAt_pow (2 * k + 2) t).const_mul ((-1 : ℝ) ^ (k + 1))).div_const
    ((2 * k + 2).factorial : ℝ))
  convert h using 1
  have : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [show (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1).factorial from Nat.factorial_succ _]
  push_cast
  have : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

theorem taylor (n : ℕ) : (∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (Real.cos t - cosSum (n + 1) t)) ∧
    ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (Real.sin t - sinSum (n + 1) t) := by
  have step : ∀ n : ℕ, (∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (Real.cos t - cosSum (n + 1) t)) →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (Real.sin t - sinSum (n + 1) t) := fun n h =>
    nonneg_of_deriv (by simp [sinSum]) (fun t =>
      ((Real.hasDerivAt_sin t).sub (sinSum_deriv (n + 1) t)).const_mul _) h
  induction n with
  | zero =>
    have h : ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1 : ℝ) ^ (0 + 1) * (Real.cos t - cosSum (0 + 1) t) :=
      fun t _ => by simp [cosSum]; exact Real.cos_le_one t
    exact ⟨h, step 0 h⟩
  | succ n ih =>
    have h : ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1 : ℝ) ^ (n + 1 + 1) * (Real.cos t - cosSum (n + 1 + 1) t) :=
      nonneg_of_deriv (by simp [cosSum, sum_range_succ']) (fun t =>
        ((Real.hasDerivAt_cos t).sub (cosSum_deriv (n + 1) t)).const_mul _) fun t ht => by
          have := ih.2 t ht
          rw [pow_succ]
          linarith
    exact ⟨h, step (n + 1) h⟩

/-- The lower bound used by the checker. -/
theorem cos_ge (t : ℝ) (ht : 0 ≤ t) : 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320
    - t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200 ≤ Real.cos t := by
  have h := (taylor 7).1 t ht
  simp only [cosSum, sum_range_succ, range_zero, sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

end CapCircles
