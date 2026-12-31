import RamseyTest.Main
import RealEmbeddings.Embed
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-! # Controls for 078 -/

open scoped InnerProductSpace
open TriangleRules

namespace RamseyTest

/-- **The conditions of section 5 can be met**: a smallest Kochen-Specker system with a unit vector on each ray, at most 31 rays. -/
theorem covered_exists : ∃ (V : Type) (_ : Fintype V) (x : V → E), IsSmallestKS x ∧ Fintype.card V ≤ 31 ∧ Covered x := by
  have h31 : HasKS 31 := ⟨Fin 31, inferInstance, _, by simp, Exchange.Examples.ck_isKS⟩
  classical
  obtain ⟨V, i, y, hc, hy⟩ := Nat.find_spec ⟨31, h31⟩
  have hs : IsSmallestKS y := ⟨hy, fun m hm => Nat.find_min ⟨31, h31⟩ (hc ▸ hm)⟩
  have n0 : ∀ v, ‖y v‖⁻¹ ≠ 0 := fun v => inv_ne_zero (norm_ne_zero_iff.2 (hy.ne_zero v))
  have g : RealEmbeddings.SameGraph y fun v => ‖y v‖⁻¹ • y v := by
    refine ⟨fun v => smul_ne_zero (n0 v) (hy.ne_zero v), fun v w n r e => hy.not_parallel v w n (‖y w‖ * (r * ‖y v‖⁻¹)) ?_, fun v w => ?_⟩
    · rw [mul_smul, mul_smul, ← e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hy.ne_zero w)), one_smul]
    · rw [real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right (n0 v), or_iff_right (n0 w)]
  have hx : IsSmallestKS fun v => ‖y v‖⁻¹ • y v := ⟨g.isKS hy, hs.least⟩
  exact ⟨V, i, _, hx, by rw [hc]; exact Nat.find_le h31, covered_of_smallest hx fun v => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hy.ne_zero v))]⟩

/-- **A set covered by the colouring lemma**: `0, 1, 2, c, 2c` on a line with `c` transcendental; explicit weights. -/
theorem covered_by_lemma {c : ℝ} (hc : Transcendental ℚ c) : ∃ (D : Derivation ℚ ℝ ℝ) (w : Fin 5 → ℝ), Weights D (fun i : Fin 5 => (!₂[(![0, 1, 2, c, 2 * c] : Fin 5 → ℝ) i] : EuclideanSpace ℝ (Fin 1))) w := by
  obtain ⟨D, hD⟩ := exists_derivation hc
  have d1 : D 1 = 0 := D.map_one_eq_zero
  have d2 : D 2 = 0 := by have := D.map_algebraMap 2; simpa using this
  have dc : D (2 * c) = 2 := by rw [D_mul, hD, d2]; ring
  refine ⟨D, ![1 / 2 - c ^ 2 / 2, c ^ 2, -(c ^ 2 / 2), -1, 1 / 2], ?_, fun k => ?_, fun k => ?_, fun k l => ?_, fun k l => ?_, ?_⟩
  · simp [Fin.sum_univ_five]; ring
  · fin_cases k; simp [Fin.sum_univ_five]
  · fin_cases k; simp [Fin.sum_univ_five, hD, d1, d2, dc]
  · fin_cases k; fin_cases l; simp [Fin.sum_univ_five]; ring
  · fin_cases k; fin_cases l; simp
  · simp [Fin.sum_univ_five, speed, hD, d1, d2, dc]; norm_num

/-- Such a number exists (Liouville), so the lemma is not empty. -/
theorem not_ramsey_line : ∃ c : ℝ, Transcendental ℚ c ∧ ¬Ramsey (fun i : Fin 5 => (!₂[(![0, 1, 2, c, 2 * c] : Fin 5 → ℝ) i] : EuclideanSpace ℝ (Fin 1))) := by
  have t : Transcendental ℚ (liouvilleNumber (2 : ℕ)) := fun h =>
    transcendental_liouvilleNumber (m := 2) le_rfl ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 h)
  obtain ⟨D, w, h⟩ := covered_by_lemma t
  exact ⟨_, t, not_ramsey h⟩

/-- **Sets that are not covered by the lemma**: with algebraic coordinates no derivation has weights. -/
theorem algebraic_not_covered {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → EuclideanSpace ℝ κ} (h : ∀ i k, IsAlgebraic ℚ (x i k)) (D : Derivation ℚ ℝ ℝ) (w : ι → ℝ) : ¬Weights D x w := fun k => by
  have z : ∀ r : ℝ, IsAlgebraic ℚ r → D r = 0 := fun r hr => by
    have e := D.map_aeval (minpoly ℚ r) r
    rw [minpoly.aeval, map_zero, smul_eq_mul] at e
    exact (mul_eq_zero.1 e.symm).resolve_left ((minpoly.irreducible hr.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ r))
  have := k.one
  simp [speed, z _ (h _ _)] at this

/-- **A set that is Euclidean Ramsey**, proved without the outside theorem: two points at distance one (`r + 1` points at mutual distance one, pigeonhole). -/
theorem pair_ramsey : Ramsey (fun i : Fin 2 => (!₂[(![0, 1] : Fin 2 → ℝ) i] : EuclideanSpace ℝ (Fin 1))) := by
  intro r hr
  refine ⟨r + 1, by omega, fun c => ?_⟩
  let p : Fin (r + 1) → EuclideanSpace ℝ (Fin (r + 1)) := fun i => EuclideanSpace.single i (√2)⁻¹
  obtain ⟨i, j, ij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (p i)) (by simp)
  have d : dist (p i) (p j) = 1 := by
    have h : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [dist_eq_norm]
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [p, EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg ij, if_neg ij.symm, if_true]
    simp only [conj_trivial, mul_zero, sub_zero, zero_sub]
    linarith
  refine ⟨![p i, p j], fun a b => ?_, c (p i), fun a => ?_⟩
  · have o : dist (WithLp.toLp 2 ![(0 : ℝ)] : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![(1 : ℝ)]) = 1 := by simp [EuclideanSpace.dist_eq]
    fin_cases a <;> fin_cases b
    exacts [by simp, d.trans o.symm, (dist_comm _ _).trans (d.trans (o.symm.trans (dist_comm _ _))), by simp]
  · fin_cases a
    exacts [rfl, e.symm]

/-- So the lemma cannot give weights for it. -/
theorem pair_not_covered (D : Derivation ℚ ℝ ℝ) (w : Fin 2 → ℝ) : ¬Weights D (fun i : Fin 2 => (!₂[(![0, 1] : Fin 2 → ℝ) i] : EuclideanSpace ℝ (Fin 1))) w := fun h => not_ramsey h pair_ramsey

end RamseyTest
