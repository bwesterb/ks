import Mathlib

/-!
# Legendre polynomials from the recurrence

`lp n`, `(n+2) P_{n+2} = (2n+3) x P_{n+1} - (n+1) P_n`.  Proved: value at 1, degree, parity, orthogonality to lower polynomials for `mean f = ½ ∫_{-1}^1 f`, the mean of the square, uniqueness
(`eq_smul_lp`), and the bound `P_l(x)² ≤ D_n(x)` for `l ≥ n` (math-model 039g, section 2).
-/

open Polynomial intervalIntegral

namespace AveragedFrames

/-- The Legendre polynomial. -/
noncomputable def lp : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C (1 / ((n : ℝ) + 2)) * (C (2 * (n : ℝ) + 3) * (X * lp (n + 1)) - C ((n : ℝ) + 1) * lp n)

/-- `P_n(x)`. -/
noncomputable def L (n : ℕ) (x : ℝ) : ℝ := (lp n).eval x

@[simp] lemma L_zero (x : ℝ) : L 0 x = 1 := by simp [L, lp]
@[simp] lemma L_one (x : ℝ) : L 1 x = x := by simp [L, lp]

lemma L_rec (n : ℕ) (x : ℝ) : ((n : ℝ) + 2) * L (n + 2) x = (2 * n + 3) * (x * L (n + 1) x) - (n + 1) * L n x := by
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [L, lp, eval_mul, eval_C, eval_sub, eval_X]; field_simp

lemma L_at_one (n : ℕ) : L n 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    have := L_rec n 1
    rw [h0, h1] at this
    have h : (n : ℝ) + 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ h ?_
    rw [this]; ring

lemma L_neg (n : ℕ) (x : ℝ) : L n (-x) = (-1) ^ n * L n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    have a := L_rec n x
    have b := L_rec n (-x)
    rw [h0, h1] at b
    have h : (n : ℝ) + 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ h ?_
    rw [b, mul_left_comm ((n : ℝ) + 2) ((-1) ^ (n + 2)), a, pow_succ, pow_succ]; ring

lemma L_even (m : ℕ) (x : ℝ) : L (2 * m) (-x) = L (2 * m) x := by rw [L_neg]; simp [pow_mul]

lemma deg_le (n : ℕ) : (lp n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lp]
  | one => simp [lp]
  | more n h0 h1 =>
    unfold lp
    refine natDegree_C_mul_le _ _ |>.trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      have := natDegree_X_le (R := ℝ); omega
    · exact (natDegree_C_mul_le _ _).trans (by omega)

lemma lead_pos (n : ℕ) : 0 < (lp n).coeff n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lp]
  | one => simp [lp]
  | more n h0 h1 =>
    have z : (lp n).coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by have := deg_le n; omega)
    unfold lp
    rw [coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul, z]
    have : 0 < (2 * (n : ℝ) + 3) * (lp (n + 1)).coeff (n + 1) := by positivity
    rw [mul_zero, sub_zero]; positivity

/-! ### The mean over `[-1, 1]` -/

/-- `½ ∫_{-1}^1 f`. -/
noncomputable def mean (f : ℝ[X]) : ℝ := (∫ t in (-1 : ℝ)..1, f.eval t) / 2

lemma ii (f : ℝ[X]) (a b : ℝ) : IntervalIntegrable (fun t => f.eval t) MeasureTheory.volume a b := f.continuous.intervalIntegrable _ _

lemma mean_add (f g : ℝ[X]) : mean (f + g) = mean f + mean g := by
  unfold mean; simp only [eval_add]; rw [integral_add (ii f _ _) (ii g _ _)]; ring

lemma mean_C_mul (c : ℝ) (f : ℝ[X]) : mean (C c * f) = c * mean f := by
  unfold mean; simp only [eval_mul, eval_C]; rw [integral_const_mul]; ring

lemma mean_sub (f g : ℝ[X]) : mean (f - g) = mean f - mean g := by
  unfold mean; simp only [eval_sub]; rw [integral_sub (ii f _ _) (ii g _ _)]; ring

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) : mean (∑ i ∈ s, f i) = ∑ i ∈ s, mean (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mean]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mean_add, ih]

lemma mean_one : mean 1 = 1 := by unfold mean; norm_num

lemma mean_pow (k : ℕ) : mean (X ^ k) = if Even k then 1 / ((k : ℝ) + 1) else 0 := by
  unfold mean
  simp only [eval_pow, eval_X, integral_pow, one_pow]
  split_ifs with h
  · rw [(Even.add_one h).neg_one_pow]; field_simp; ring
  · rw [((Nat.not_even_iff_odd.1 h).add_one).neg_one_pow]; simp

/-- The moments of `P_n`. -/
noncomputable def mo (n k : ℕ) : ℝ := mean (lp n * X ^ k)

lemma mo_rec (n k : ℕ) : ((n : ℝ) + 2) * mo (n + 2) k = (2 * n + 3) * mo (n + 1) (k + 1) - (n + 1) * mo n k := by
  have e : lp (n + 2) * X ^ k = C (1 / ((n : ℝ) + 2)) * (C (2 * (n : ℝ) + 3) * (lp (n + 1) * X ^ (k + 1)) - C ((n : ℝ) + 1) * (lp n * X ^ k)) := by
    rw [lp, pow_succ]; ring
  have h : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold mo
  rw [e, mean_C_mul, mean_sub, mean_C_mul, mean_C_mul]; field_simp

lemma mo_zero_one (k : ℕ) : mo 1 k = mo 0 (k + 1) := by unfold mo; simp only [lp]; rw [pow_succ]; ring_nf

lemma mo_step (n : ℕ) : mo (n + 1) 0 = 0 ∧ ∀ k : ℕ, mo (n + 1) (k + 1) = ((k : ℝ) + 1) / (k + n + 3) * mo n k := by
  have m0 : ∀ k, mo 0 k = if Even k then 1 / ((k : ℝ) + 1) else 0 := fun k => by unfold mo; rw [lp, one_mul, mean_pow]
  have b0 : mo 1 0 = 0 ∧ ∀ k : ℕ, mo 1 (k + 1) = ((k : ℝ) + 1) / (k + 3) * mo 0 k := by
    refine ⟨by rw [mo_zero_one, m0]; simp, fun k => ?_⟩
    rw [mo_zero_one, m0, m0, show k + 1 + 1 = k + 2 by ring]
    by_cases h : Even k
    · rw [if_pos (by simpa [Nat.even_add] using h), if_pos h]
      push_cast; field_simp; ring
    · rw [if_neg (by simpa [Nat.even_add] using h), if_neg h]; simp
  induction n using Nat.twoStepInduction with
  | zero => simpa using b0
  | one =>
    have r := fun k => mo_rec 0 k
    have r0 := r 0
    simp only [Nat.cast_zero, zero_add, mul_zero] at r
    refine ⟨?_, fun k => ?_⟩
    · have := r 0; rw [b0.2 0] at this; simp only [Nat.cast_zero] at this; norm_num at this ⊢; linarith
    · have a := r (k + 1)
      rw [b0.2 (k + 1), ← mo_zero_one] at a
      push_cast at a
      have p1 : (k : ℝ) + 1 + 3 ≠ 0 := by positivity
      have p2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp at a ⊢
      push_cast
      linear_combination (1 / 2) * a
  | more n h1 h2 =>
    -- here the claim for `n + 2` from the claims for `n` and `n + 1`
    refine ⟨?_, fun k => ?_⟩
    · have a := mo_rec (n + 1) 0
      rw [h2.2 0, h1.1] at a
      have q : ((n + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      refine (mul_eq_zero.1 (a.trans ?_)).resolve_left q
      ring
    · have a := mo_rec (n + 1) (k + 1)
      have b := mo_rec n k
      rw [h2.2 (k + 1), h1.2 k] at a
      rw [h1.2 k] at b
      have q : ((n + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      refine mul_left_cancel₀ q ?_
      rw [a]
      push_cast
      have p1 : (k : ℝ) + 1 + (n + 1) + 3 ≠ 0 := by positivity
      have p2 : (k : ℝ) + n + 3 ≠ 0 := by positivity
      have p3 : (k : ℝ) + (n + 1 + 1) + 3 ≠ 0 := by positivity
      have p4 : (n : ℝ) + 2 ≠ 0 := by positivity
      have e : mo (n + 2) k = ((2 * n + 3) * ((k + 1) / (k + n + 3) * mo n k) - (n + 1) * mo n k) / (n + 2) := by
        rw [eq_div_iff p4]; linarith
      rw [show n + 1 + 1 = n + 2 by ring, e]
      field_simp; ring

lemma mo_eq_zero {n k : ℕ} (h : k < n) : mo n k = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => exact (mo_step n).1
    | succ k => rw [(mo_step n).2, ih (by omega), mul_zero]

/-- **`P_n` is orthogonal to every polynomial of lower degree.** -/
lemma mean_lp_mul {n : ℕ} {f : ℝ[X]} (h : f.natDegree < n) : mean (lp n * f) = 0 := by
  have e : lp n * f = ∑ k ∈ Finset.range (f.natDegree + 1), C (f.coeff k) * (lp n * X ^ k) := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, mean_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [mean_C_mul, show mean (lp n * X ^ k) = mo n k from rfl, mo_eq_zero (by have := Finset.mem_range.1 hk; omega), mul_zero]

/-- **The mean of the square.** -/
lemma mean_sq (n : ℕ) : mean (lp n * lp n) = 1 / (2 * n + 1) := by
  induction n with
  | zero => simp [lp, mean_one]
  | succ n ih =>
    have p : (n : ℝ) + 2 ≠ 0 := by positivity
    have a : (2 * (n : ℝ) + 3) * mean (X * lp (n + 1) * lp n) = (n + 1) * mean (lp n * lp n) := by
      have h := mean_lp_mul (n := n + 2) (f := lp n) (by have := deg_le n; omega)
      have e : lp (n + 2) * lp n = C (1 / ((n : ℝ) + 2)) * (C (2 * (n : ℝ) + 3) * (X * lp (n + 1) * lp n) - C ((n : ℝ) + 1) * (lp n * lp n)) := by
        rw [lp]; ring
      rw [e, mean_C_mul, mean_sub, mean_C_mul, mean_C_mul] at h
      have := (mul_eq_zero.1 h).resolve_left (by positivity)
      linarith
    have b : ((n : ℝ) + 1) * mean (lp (n + 1) * lp (n + 1)) = (2 * n + 1) * mean (X * lp (n + 1) * lp n) := by
      cases n with
      | zero => simp [lp]
      | succ n =>
        have h := mean_lp_mul (n := n + 2) (f := lp n) (by have := deg_le n; omega)
        have e : lp (n + 2) * lp (n + 2) = C (1 / ((n : ℝ) + 2)) * (C (2 * (n : ℝ) + 3) * (X * lp (n + 2) * lp (n + 1)) - C ((n : ℝ) + 1) * (lp (n + 2) * lp n)) := by
          conv_lhs => rw [show lp (n + 2) * lp (n + 2) = lp (n + 2) * (C (1 / ((n : ℝ) + 2)) * (C (2 * (n : ℝ) + 3) * (X * lp (n + 1)) - C ((n : ℝ) + 1) * lp n)) from rfl]
          ring
        rw [show n + 1 + 1 = n + 2 from rfl, e, mean_C_mul, mean_sub, mean_C_mul, mean_C_mul, h]
        have p : (n : ℝ) + 2 ≠ 0 := by positivity
        push_cast; field_simp; ring
    rw [ih] at a
    have p1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have p2 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have p3 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    refine mul_left_cancel₀ p1 ?_
    rw [b]
    have : mean (X * lp (n + 1) * lp n) = (n + 1) * (1 / (2 * n + 1)) / (2 * n + 3) := by rw [eq_div_iff p2]; linarith
    rw [this]; push_cast; field_simp; ring

lemma eq_zero_of_mean_sq {f : ℝ[X]} (h : mean (f * f) = 0) : f = 0 := by
  by_contra hf
  have c : ContinuousOn (fun t => (f * f).eval t) (Set.Icc (-1) 1) := (f * f).continuous.continuousOn
  have fin : (f.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨t, ht, hr⟩ := (Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).exists_notMem_finite fin
  have ne : f.eval t ≠ 0 := fun h0 => hr (by simp [hf, h0])
  have := integral_pos (a := (-1 : ℝ)) (b := 1) (by norm_num) c (fun x _ => by rw [eval_mul]; exact mul_self_nonneg _)
    ⟨t, Set.Ioo_subset_Icc_self ht, by rw [eval_mul]; exact mul_self_pos.2 ne⟩
  unfold mean at h
  linarith

/-- **Uniqueness**: a polynomial of degree at most `n` that is orthogonal to all powers below `n` is a multiple of `P_n`. -/
theorem eq_smul_lp {n : ℕ} {f : ℝ[X]} (hd : f.natDegree ≤ n) (h : ∀ k < n, mean (f * X ^ k) = 0) : f = C (f.eval 1) * lp n := by
  have l0 := (lead_pos n).ne'
  obtain ⟨c, hc⟩ : ∃ c, c = f.coeff n / (lp n).coeff n := ⟨_, rfl⟩
  let g := f - C c * lp n
  have gd : g.natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hd ((natDegree_C_mul_le _ _).trans (deg_le n)))
  have gn : g.coeff n = 0 := by simp only [g, coeff_sub, coeff_C_mul]; rw [hc, div_mul_cancel₀ _ l0, sub_self]
  have g0 : g = 0 := by
    refine eq_zero_of_mean_sq ?_
    have e : g * g = ∑ k ∈ Finset.range (n + 1), C (g.coeff k) * (g * X ^ k) := by
      conv_lhs => rw [show g * g = g * ∑ k ∈ Finset.range (n + 1), C (g.coeff k) * X ^ k by rw [← g.as_sum_range_C_mul_X_pow' (by omega)], Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, mean_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [mean_C_mul]
    rcases (Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hk)) with hk | rfl
    · have : g * X ^ k = f * X ^ k - C c * (lp n * X ^ k) := by simp only [g]; ring
      rw [this, mean_sub, mean_C_mul, h k hk, show mean (lp n * X ^ k) = mo n k from rfl, mo_eq_zero hk]; simp
    · rw [gn, zero_mul]
  have e : f = C c * lp n := sub_eq_zero.1 g0
  have : f.eval 1 = c := by
    rw [e, eval_mul, eval_C, show (lp n).eval 1 = 1 from L_at_one n, mul_one]
  rw [this]; exact e

/-! ### Large degrees -/

/-- `D_n(x)` of 039g, section 2. -/
noncomputable def Dn (n : ℕ) (x : ℝ) : ℝ := L n x ^ 2 + (L (n + 1) x - x * L n x) ^ 2 / (1 - x ^ 2)

lemma Dn_succ (n : ℕ) {x : ℝ} (hx : x ^ 2 < 1) : Dn (n + 1) x ≤ Dn n x := by
  have p : 0 < 1 - x ^ 2 := by linarith
  have r := L_rec n x
  have q : (n : ℝ) + 2 ≠ 0 := by positivity
  have e : L (n + 2) x - x * L (n + 1) x = (n + 1) / (n + 2) * (x * L (n + 1) x - L n x) := by
    field_simp; linarith
  have c0 : 0 ≤ ((n : ℝ) + 1) / (n + 2) := by positivity
  have c1 : ((n : ℝ) + 1) / (n + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h : (L (n + 2) x - x * L (n + 1) x) ^ 2 ≤ (x * L (n + 1) x - L n x) ^ 2 := by
    rw [e, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ c0 c1)
  unfold Dn
  have h2 := div_le_div_of_nonneg_right h p.le
  have e2 : L (n + 1) x ^ 2 + (x * L (n + 1) x - L n x) ^ 2 / (1 - x ^ 2) = L n x ^ 2 + (L (n + 1) x - x * L n x) ^ 2 / (1 - x ^ 2) := by
    field_simp; ring
  linarith

/-- **`|P_l(x)| ≤ b` for all `l ≥ n`** if `D_n(x) ≤ b²`. -/
theorem abs_L_le {n l : ℕ} (hl : n ≤ l) {x b : ℝ} (hx : x ^ 2 < 1) (b0 : 0 ≤ b) (h : Dn n x ≤ b ^ 2) : |L l x| ≤ b := by
  have a : Dn l x ≤ Dn n x := antitone_nat_of_succ_le (f := fun n => Dn n x) (fun n => Dn_succ n hx) hl
  have : L l x ^ 2 ≤ Dn l x := by
    unfold Dn; have : 0 ≤ (L (l + 1) x - x * L l x) ^ 2 / (1 - x ^ 2) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  exact abs_le_of_sq_le_sq (this.trans (a.trans h)) b0

end AveragedFrames
