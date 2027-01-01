import MissedAngles.Two
import RealEmbeddings.Single

/-! # A field obstruction at equality (088, section 3) -/

open FourAngles Polynomial

namespace MissedAngles

/-- The minimal polynomial of `27 μ`. -/
noncomputable def cub : ℚ[X] := X ^ 3 + C 63 * X ^ 2 + C 27 * X + C (-19683)

theorem cub_degree : cub.natDegree = 3 := by unfold cub; compute_degree!
theorem cub_monic : cub.Monic := by unfold cub; monicity!

theorem cub_aeval {R : Type*} [Field R] [Algebra ℚ R] (z : R) : aeval z cub = z ^ 3 + 63 * z ^ 2 + 27 * z - 19683 := by
  unfold cub
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_neg, map_ofNat]
  ring

/-- **Irreducible**: no root modulo 5. -/
theorem cub_irreducible : Irreducible cub := by
  rw [cub_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [cub_degree]; norm_num) (by rw [cub_degree])]
  by_contra h
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero h
  have e : q ^ 3 + 63 * q ^ 2 + 27 * q - 19683 = 0 := by rw [← cub_aeval, aeval_def, eval₂_eq_eval_map]; simpa using (mem_roots'.1 hq).2
  have int : IsIntegral ℤ q := ⟨X ^ 3 + C 63 * X ^ 2 + C 27 * X + C (-19683), by monicity!, by simp; linarith⟩
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 int
  simp only [algebraMap_int_eq, eq_intCast] at e
  have e' : n ^ 3 + 63 * n ^ 2 + 27 * n - 19683 = 0 := by exact_mod_cast e
  have m : ((n ^ 3 + 63 * n ^ 2 + 27 * n - 19683 : ℤ) : ZMod 5) = 0 := by rw [e']; rfl
  push_cast at m
  revert m
  generalize (n : ZMod 5) = a
  revert a; decide

/-- The second root that is used: below `-54`. -/
theorem low_root : ∃ z : ℝ, z < -54 ∧ aeval z cub = 0 := by
  obtain ⟨z, hz, h⟩ := intermediate_value_Icc (show (-81 : ℝ) ≤ -54 by norm_num) (f := fun z : ℝ => z ^ 3 + 63 * z ^ 2 + 27 * z - 19683) (by fun_prop)
    (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  refine ⟨z, lt_of_le_of_ne hz.2 ?_, by rw [cub_aeval]; exact h⟩
  rintro rfl; norm_num at h

/-- Embeddings in the complex numbers extend across algebraic extensions. -/
theorem lift_hom {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] (τ : F →+* ℂ) : ∃ s : K →+* ℂ, s.comp (algebraMap F K) = τ := by
  letI := τ.toAlgebra
  exact ⟨(IsAlgClosed.lift : K →ₐ[F] ℂ), AlgHom.comp_algebraMap _⟩

/-- **Section 3 of 088.**  Two rays with coordinates in a number field `K` of real numbers and with overlap `μ`: then `μ` is in `K`, six divides the degree of `K`,
and `K` is not totally real. -/
theorem field_obstruction {m : ℝ} (hm : IsMu m) (K : Subfield ℝ) [NumberField K] (P Q : Fin 3 → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : ((P 0 * Q 0 + P 1 * Q 1 + P 2 * Q 2 : K) : ℝ) ^ 2 = m ^ 2 * ((P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 : K) * (Q 0 ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 : K))) :
    m ∈ K ∧ 6 ∣ Module.finrank ℚ K ∧ ∃ σ : K →+* ℂ, ∃ a, (σ a).im ≠ 0 := by
  have pos : ∀ (σ : K →+* ℝ) (P : Fin 3 → K), P ≠ 0 → 0 < σ (P 0) ^ 2 + σ (P 1) ^ 2 + σ (P 2) ^ 2 := by
    intro σ P hP
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hP
    have : σ (P i) ≠ 0 := (map_ne_zero σ).2 hi
    have := sq_pos_of_ne_zero this
    fin_cases i
    all_goals
      simp only [] at this
      have := sq_nonneg (σ (P 0)); have := sq_nonneg (σ (P 1)); have := sq_nonneg (σ (P 2))
      first | (change 0 < σ (P 0) ^ 2 at *; linarith) | (change 0 < σ (P 1) ^ 2 at *; linarith) | (change 0 < σ (P 2) ^ 2 at *; linarith) | positivity
  have p1 : 0 < ((P 0 : K) : ℝ) ^ 2 + ((P 1 : K) : ℝ) ^ 2 + ((P 2 : K) : ℝ) ^ 2 := pos K.subtype P hP
  have q1 : 0 < ((Q 0 : K) : ℝ) ^ 2 + ((Q 1 : K) : ℝ) ^ 2 + ((Q 2 : K) : ℝ) ^ 2 := pos K.subtype Q hQ
  -- `m²`, hence `m`, is in `K`
  have sqK : m ^ 2 ∈ K := by
    have : m ^ 2 = (((P 0 * Q 0 + P 1 * Q 1 + P 2 * Q 2) ^ 2 / ((P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2) * (Q 0 ^ 2 + Q 1 ^ 2 + Q 2 ^ 2)) : K) : ℝ) := by
      push_cast at h ⊢
      rw [eq_div_iff (mul_pos p1 q1).ne']; exact h.symm
    rw [this]; exact SetLike.coe_mem _
  have mK : m ∈ K := by
    have : m = (27 - 63 * m ^ 2) / (27 * m ^ 2 + 1) := by rw [eq_div_iff (by positivity)]; linarith [hm.2]
    rw [this]
    exact K.div_mem (K.sub_mem (ofNat_mem K 27) (K.mul_mem (ofNat_mem K 63) sqK)) (K.add_mem (K.mul_mem (ofNat_mem K 27) sqK) K.one_mem)
  -- every real embedding keeps `m` at most one in absolute value
  let w : K := 27 * ⟨m, mK⟩
  have bd : ∀ σ : K →+* ℝ, -27 ≤ σ w := by
    intro σ
    have hK : (P 0 * Q 0 + P 1 * Q 1 + P 2 * Q 2) ^ 2 = (⟨m, mK⟩ : K) ^ 2 * ((P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2) * (Q 0 ^ 2 + Q 1 ^ 2 + Q 2 ^ 2)) := by
      apply Subtype.ext; push_cast at h ⊢; exact h
    have hs := congrArg σ hK
    simp only [map_mul, map_add, map_pow] at hs
    have p2 := pos σ P hP; have q2 := pos σ Q hQ
    have e : σ w = 27 * σ ⟨m, mK⟩ := by simp only [w, map_mul, map_ofNat]
    rw [e]
    generalize σ ⟨m, mK⟩ = t at *
    have cs : t ^ 2 * ((σ (P 0) ^ 2 + σ (P 1) ^ 2 + σ (P 2) ^ 2) * (σ (Q 0) ^ 2 + σ (Q 1) ^ 2 + σ (Q 2) ^ 2)) ≤
        1 * ((σ (P 0) ^ 2 + σ (P 1) ^ 2 + σ (P 2) ^ 2) * (σ (Q 0) ^ 2 + σ (Q 1) ^ 2 + σ (Q 2) ^ 2)) := by
      rw [← hs]
      nlinarith [sq_nonneg (σ (P 0) * σ (Q 1) - σ (P 1) * σ (Q 0)), sq_nonneg (σ (P 0) * σ (Q 2) - σ (P 2) * σ (Q 0)), sq_nonneg (σ (P 1) * σ (Q 2) - σ (P 2) * σ (Q 1))]
    have := le_of_mul_le_mul_right cs (mul_pos p2 q2)
    nlinarith
  have root : aeval w cub = 0 := by
    rw [cub_aeval]
    apply Subtype.ext
    have c1 : ((27 : K) : ℝ) = 27 := rfl
    have c2 : ((63 : K) : ℝ) = 63 := rfl
    have c3 : ((19683 : K) : ℝ) = 19683 := rfl
    simp only [w]
    push_cast
    rw [c1, c2, c3]
    linear_combination 729 * hm.2
  have mp : minpoly ℚ w = cub := (minpoly.eq_of_irreducible_of_monic cub_irreducible root cub_monic).symm
  have iw : IsIntegral ℚ w := ⟨cub, cub_monic, by rw [← aeval_def]; exact root⟩
  let F := IntermediateField.adjoin ℚ {w}
  have d3 : Module.finrank ℚ F = 3 := by rw [IntermediateField.adjoin.finrank iw, mp, cub_degree]
  obtain ⟨z, z1, z2⟩ := low_root
  let gen : F := IntermediateField.AdjoinSimple.gen ℚ w
  have zr : z ∈ (minpoly ℚ w).aroots ℝ := by rw [mem_aroots, mp]; exact ⟨cub_monic.ne_zero, z2⟩
  let τ : F →ₐ[ℚ] ℝ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ iw).symm ⟨z, zr⟩
  have τw : τ gen = z := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ iw ⟨z, zr⟩
  have gw : algebraMap F K gen = w := IntermediateField.AdjoinSimple.algebraMap_gen ℚ w
  have no : ∀ σ : K →+* ℝ, (∀ a, σ (algebraMap F K a) = τ a) → False := by
    intro σ hσ
    have := hσ gen
    rw [gw, τw] at this
    linarith [bd σ]
  refine ⟨mK, ?_, ?_⟩
  · have t := Module.finrank_mul_finrank ℚ F K
    have ev : Even (Module.finrank F K) := by
      by_contra o
      obtain ⟨σ, hσ⟩ := RealEmbeddings.extends_of_odd (Nat.not_even_iff_odd.1 o) (τ : F →+* ℝ)
      exact no σ (fun a => by first | exact hσ a | exact congrArg (fun f => f a) hσ)
    obtain ⟨k, hk⟩ := ev
    rw [← t, d3, hk]; exact ⟨k, by ring⟩
  · by_contra all
    push Not at all
    let τ' : F →+* ℂ := Complex.ofRealHom.comp (τ : F →+* ℝ)
    haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    obtain ⟨s, hs⟩ := lift_hom (K := K) τ'
    let σ : K →+* ℝ :=
      { toFun := fun a => (s a).re
        map_one' := by simp
        map_zero' := by simp
        map_add' := fun a b => by simp
        map_mul' := fun a b => by simp [all s a] }
    refine no σ fun a => ?_
    have : s (algebraMap F K a) = τ' a := congrArg (fun f => f a) hs
    change (s (algebraMap F K a)).re = τ a
    rw [this]; rfl

end MissedAngles
