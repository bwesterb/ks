import Mathlib

/-! The leading coefficient in `t`, and joint degrees. -/

open Filter Topology Polynomial

namespace SmallDegreeZeros

variable {K : Type*} [Field K] [Algebra K ℝ] {N : ℕ}

theorem tendsto_div_pow (q : K[X]) {n : ℕ} (hq : q.natDegree ≤ n) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun k => aeval (t k) q / t k ^ n) atTop (𝓝 (algebraMap K ℝ (q.coeff n))) := by
  have h1 : ∀ᶠ k in atTop, ∑ i ∈ Finset.range (n + 1),
      algebraMap K ℝ (q.coeff i) * (t k)⁻¹ ^ (n - i) = aeval (t k) q / t k ^ n := by
    filter_upwards [ht.eventually_gt_atTop 0] with k hk
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Algebra.smul_def, inv_pow, mul_div_assoc]
    congr 1
    rw [eq_div_iff (pow_ne_zero _ hk.ne'), inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hk.ne'), ← pow_add,
      Nat.sub_add_cancel hi']
  refine Tendsto.congr' h1 ?_
  have h2 : ∀ i ∈ Finset.range (n + 1), Tendsto
      (fun k => algebraMap K ℝ (q.coeff i) * (t k)⁻¹ ^ (n - i)) atTop
      (𝓝 (if i = n then algebraMap K ℝ (q.coeff n) else 0)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    by_cases h : i = n
    · subst h; simp
    · have h3 := ((tendsto_inv_atTop_zero.comp ht).pow (n - i)).const_mul
        (algebraMap K ℝ (q.coeff i))
      rw [zero_pow (by omega), mul_zero] at h3
      simpa [h] using h3
  simpa using tendsto_finsetSum _ h2

/-- **The leading coefficient in `t`.** -/
theorem limit_root {P : K[X][X]} (hP : P ≠ 0) {t z : ℕ → ℝ} {β : ℝ} (ht : Tendsto t atTop atTop)
    (hz : Tendsto z atTop (𝓝 β))
    (h : ∀ k, Polynomial.eval₂ (aeval (t k) : K[X] →ₐ[K] ℝ).toRingHom (z k) P = 0) :
    ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ P.natDegree ∧ aeval β p = 0 := by
  classical
  obtain ⟨j, hj, hjn⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun j => (P.coeff j).natDegree
  set n := P.support.sup fun j => (P.coeff j).natDegree with hn
  have hle : ∀ j, (P.coeff j).natDegree ≤ n := by
    intro j
    by_cases h0 : P.coeff j = 0
    · simp [h0]
    · exact Finset.le_sup (f := fun j => (P.coeff j).natDegree) (Polynomial.mem_support_iff.2 h0)
  let p : K[X] := ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i ((P.coeff i).coeff n)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro h0
    have h1 : p.coeff j = (P.coeff j).coeff n := by
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' , if_pos]
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp _ hj))
    rw [h0, hjn] at h1
    exact Polynomial.mem_support_iff.1 hj (Polynomial.leadingCoeff_eq_zero.1 (by simpa using h1.symm))
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  · have h1 : ∀ k, ∑ i ∈ Finset.range (P.natDegree + 1),
        aeval (t k) (P.coeff i) / t k ^ n * z k ^ i = 0 := by
      intro k
      have h2 := h k
      rw [Polynomial.eval₂_eq_sum_range] at h2
      have h3 := congrArg (· / t k ^ n) h2
      simp only [Finset.sum_div, zero_div] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by
        rw [div_mul_eq_mul_div]; rfl
    have h2 : Tendsto (fun k => ∑ i ∈ Finset.range (P.natDegree + 1),
        aeval (t k) (P.coeff i) / t k ^ n * z k ^ i) atTop
        (𝓝 (∑ i ∈ Finset.range (P.natDegree + 1), algebraMap K ℝ ((P.coeff i).coeff n) * β ^ i)) :=
      tendsto_finsetSum _ fun i _ => (tendsto_div_pow _ (hle i) ht).mul (hz.pow i)
    simp only [h1] at h2
    simp only [p, map_sum, Polynomial.aeval_monomial]
    exact tendsto_nhds_unique h2 tendsto_const_nhds

/-- **Joint degree**: if every polynomial expression in the coordinates of `b` is a root of a
polynomial of degree at most `M`, then the coordinates together have degree at most `M`. -/
theorem joint_degree [CharZero K] {M : ℕ} (b : Fin N → ℝ)
    (h : ∀ L : MvPolynomial (Fin N) K, ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ M ∧
      aeval (MvPolynomial.aeval b L) p = 0) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range b)) ∧
      Module.finrank K (IntermediateField.adjoin K (Set.range b)) ≤ M := by
  have alg : ∀ y ∈ Set.range b, IsAlgebraic K y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, -, h0⟩ := h (MvPolynomial.X i)
    exact ⟨p, hp, by simpa using h0⟩
  have fd : FiniteDimensional K (IntermediateField.adjoin K (Set.range b)) :=
    IntermediateField.finiteDimensional_adjoin fun y hy => (alg y hy).isIntegral
  refine ⟨fd, ?_⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K (IntermediateField.adjoin K (Set.range b))
  have h1 : (α : ℝ) ∈ (IntermediateField.adjoin K (Set.range b)).toSubalgebra := α.2
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic alg,
    Algebra.adjoin_range_eq_range_aeval] at h1
  obtain ⟨L, hL⟩ := h1
  obtain ⟨p, hp, hdeg, h0⟩ := h L
  have h2 : aeval α p = 0 := by
    have : aeval (α : ℝ) p = 0 := by rw [← h0]; congr 2; exact hL.symm
    exact Subtype.ext (by simpa using this)
  rw [← IntermediateField.finrank_top', ← hα, IntermediateField.adjoin.finrank
    (Algebra.IsIntegral.isIntegral α)]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K α h2) hp).trans hdeg

end SmallDegreeZeros
