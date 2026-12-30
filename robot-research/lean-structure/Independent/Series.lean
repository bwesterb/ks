import Mathlib

/-! # Partial sums of the arctangent series: a lower bound for even, an upper bound for odd length -/

namespace Independent

/-- `t - t³/3 + t⁵/5 - …`, `n` terms. -/
noncomputable def atn (n : ℕ) (t : ℝ) : ℝ := ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (2 * i + 1) / (2 * i + 1)

lemma atn_deriv (n : ℕ) (t : ℝ) : HasDerivAt (atn n) (∑ i ∈ Finset.range n, (-(t ^ 2)) ^ i) t := by
  unfold atn
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := ((hasDerivAt_pow (2 * i + 1) t).const_mul ((-1 : ℝ) ^ i)).div_const (2 * (i:ℝ) + 1)
  convert h using 1
  have : (2 * (i:ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, neg_pow, ← pow_mul]; push_cast; field_simp

lemma sub_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => Real.arctan t - atn n t) ((-(t ^ 2)) ^ n / (1 + t ^ 2)) t := by
  have h := (Real.hasDerivAt_arctan t).sub (atn_deriv n t)
  convert h using 1
  have p : (0:ℝ) < 1 + t ^ 2 := by positivity
  have g := geom_sum_mul (-(t ^ 2)) n
  field_simp
  linear_combination -g

lemma atn_le {n : ℕ} (hn : Even n) {t : ℝ} (ht : 0 ≤ t) : atn n t ≤ Real.arctan t := by
  have m : Monotone fun t => Real.arctan t - atn n t :=
    monotone_of_hasDerivAt_nonneg (sub_deriv n) fun t => div_nonneg (hn.pow_nonneg _) (by positivity)
  have := m ht
  simp only [Real.arctan_zero, atn] at this ⊢
  simpa using this

lemma le_atn {n : ℕ} (hn : Odd n) {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ atn n t := by
  have m : Antitone fun t => Real.arctan t - atn n t :=
    antitone_of_hasDerivAt_nonpos (sub_deriv n) fun t =>
      div_nonpos_of_nonpos_of_nonneg (hn.pow_nonpos (by simp; positivity)) (by positivity)
  have := m ht
  simp only [Real.arctan_zero, atn] at this ⊢
  simpa using this

end Independent
