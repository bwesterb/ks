import Mathlib

/-! Real zeros of a sum of squares as limits of minima of penalised polynomials. -/

open Filter Topology

namespace SmallDegreeZeros

variable {K : Type*} [Field K] [Algebra K ℝ] {N : ℕ}

theorem hasDerivAt_aeval (p : MvPolynomial (Fin N) K) (x : Fin N → ℝ) (i : Fin N) (s : ℝ) :
    HasDerivAt (fun s => MvPolynomial.aeval (Function.update x i s) p)
      (MvPolynomial.aeval (Function.update x i s) (MvPolynomial.pderiv i p)) s := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s (algebraMap K ℝ a)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => MvPolynomial.aeval (Function.update x i s)
        (MvPolynomial.X j : MvPolynomial (Fin N) K))
        (MvPolynomial.aeval (Function.update x i s)
          (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin N) K))) s := by
      by_cases h : j = i
      · subst h; simpa using hasDerivAt_id' s
      · simpa [Function.update_of_ne h, MvPolynomial.pderiv_X_of_ne h] using
          hasDerivAt_const s (x j)
    have h2 := hp.mul hj
    simp only [map_mul, MvPolynomial.pderiv_mul, map_add]
    exact h2

theorem continuous_aeval (p : MvPolynomial (Fin N) K) :
    Continuous fun x : Fin N → ℝ => MvPolynomial.aeval x p := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  fun_prop

/-- A penalised minimum near `c`. -/
theorem exists_critical (f : MvPolynomial (Fin N) K) (hf : ∀ x : Fin N → ℝ, 0 ≤ MvPolynomial.aeval x f)
    {d : ℕ} (hd : 1 ≤ d) (c a : Fin N → ℝ) (ha : MvPolynomial.aeval a f = 0) {r : ℝ} (hr : 0 < r)
    (hac : ∑ i, (a i - c i) ^ (2 * d) < r ^ (2 * d)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ x : Fin N → ℝ, (∀ i, |x i - c i| ≤ r) ∧ t * MvPolynomial.aeval x f ≤ r ^ (2 * d) ∧
      ∀ i, 2 * d * (x i - c i) ^ (2 * d - 1) + t * MvPolynomial.aeval x (MvPolynomial.pderiv i f)
        = 0 := by
  classical
  have ev : Even (2 * d) := even_two_mul d
  have nn : ∀ s : ℝ, 0 ≤ s ^ (2 * d) := fun s => ev.pow_nonneg s
  let g : (Fin N → ℝ) → ℝ := fun x => ∑ i, (x i - c i) ^ (2 * d) + t * MvPolynomial.aeval x f
  have hg : Continuous g := by
    have := continuous_aeval f
    fun_prop
  have small : ∀ x : Fin N → ℝ, ∑ i, (x i - c i) ^ (2 * d) < r ^ (2 * d) → ∀ i, |x i - c i| < r := by
    intro x hx i
    have h1 := Finset.single_le_sum (f := fun i => (x i - c i) ^ (2 * d)) (fun i _ => nn _)
      (Finset.mem_univ i)
    have h2 : |x i - c i| ^ (2 * d) < r ^ (2 * d) := by
      rw [ev.pow_abs]; exact lt_of_le_of_lt h1 hx
    exact lt_of_pow_lt_pow_left₀ _ hr.le h2
  have mem : ∀ x : Fin N → ℝ, x ∈ Metric.closedBall c r ↔ ∀ i, |x i - c i| ≤ r := by
    intro x
    rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]; simp [Real.dist_eq]
  have hacmem : a ∈ Metric.closedBall c r := (mem a).2 fun i => (small a hac i).le
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall c r).exists_isMinOn ⟨a, hacmem⟩ hg.continuousOn
  have h0 : g x < r ^ (2 * d) := lt_of_le_of_lt (hmin hacmem) (by simpa [g, ha] using hac)
  have hS : 0 ≤ ∑ i, (x i - c i) ^ (2 * d) := Finset.sum_nonneg fun i _ => nn _
  have hT : 0 ≤ t * MvPolynomial.aeval x f := mul_nonneg ht (hf x)
  have hlt := small x (by simp only [g] at h0; linarith)
  refine ⟨x, fun i => (hlt i).le, by simp only [g] at h0; linarith, fun i => ?_⟩
  have hloc : IsLocalMin (fun s => g (Function.update x i s)) (x i) := by
    have h1 : ∀ᶠ s in 𝓝 (x i), |s - c i| < r :=
      (by fun_prop : Continuous fun s : ℝ => |s - c i|).continuousAt.eventually_lt
        continuousAt_const (hlt i)
    filter_upwards [h1] with s hs
    rw [Function.update_eq_self]
    refine hmin ((mem _).2 fun j => ?_)
    by_cases h : j = i
    · subst h; simpa using hs.le
    · simpa [Function.update_of_ne h] using (hlt j).le
  have hder : HasDerivAt (fun s => g (Function.update x i s))
      (2 * d * (x i - c i) ^ (2 * d - 1) + t * MvPolynomial.aeval x (MvPolynomial.pderiv i f))
      (x i) := by
    have h1 := (hasDerivAt_aeval f x i (x i)).const_mul t
    rw [Function.update_eq_self] at h1
    have h2 : HasDerivAt (fun s => ∑ j, (Function.update x i s j - c j) ^ (2 * d))
        (∑ j, if j = i then 2 * d * (x i - c i) ^ (2 * d - 1) else 0) (x i) := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      by_cases h : j = i
      · subst h
        simpa using ((hasDerivAt_id' (x j)).sub_const (c j)).fun_pow (2 * d)
      · simpa [h, Function.update_of_ne h] using hasDerivAt_const (x i) _
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    exact h2.add h1
  exact hloc.hasDerivAt_eq_zero hder

end SmallDegreeZeros
