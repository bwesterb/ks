import Fields.Local
import Fields.RationalSystem
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Local conditions at all places -/

open scoped Matrix InnerProductSpace
open IsDedekindDomain HeightOneSpectrum NumberField

namespace Fields

open TriangleRules

/-! ### Change of basis -/

section Change
variable {K : Type*} [Field K] {N : Matrix (Fin 3) (Fin 3) K}

theorem bil_congr (P : Matrix (Fin 3) (Fin 3) K) (u v : Fin 3 → K) :
    bil (P * N * Pᵀ) u v = bil N (u ᵥ* P) (v ᵥ* P) := by
  unfold bil
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]

theorem aniso_congr (P : Matrix (Fin 3) (Fin 3) K) (hP : P.det ≠ 0) :
    Anisotropic (P * N * Pᵀ) ↔ Anisotropic N := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
  constructor
  · intro h v hv
    have := h (v ᵥ* P⁻¹) (by
      rw [bil_congr, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]; exact hv)
    have h2 := congrArg (· ᵥ* P) this
    simpa [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu] using h2
  · intro h v hv
    rw [bil_congr] at hv
    have h2 := congrArg (· ᵥ* P⁻¹) (h _ hv)
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu] using h2

theorem aniso_smul {r : K} (hr : r ≠ 0) : Anisotropic (r • N) ↔ Anisotropic N := by
  unfold Anisotropic
  simp only [bil_smul_matrix, mul_eq_zero, hr, false_or]

/-- An orthogonal base with nonzero values diagonalises the form over every extension. -/
theorem aniso_diag (hN : N.IsSymm) {u v w : Fin 3 → K} (h1 : bil N u v = 0) (h2 : bil N u w = 0)
    (h3 : bil N v w = 0) (hu : bil N u u ≠ 0) (hv : bil N v v ≠ 0) (hw : bil N w w ≠ 0)
    {L : Type*} [Field L] (φ : K →+* L) :
    Anisotropic (N.map φ) ↔ Anisotropic ((diag3 (bil N u u) (bil N v v) (bil N w w)).map φ) := by
  have e : diag3 (bil N u u) (bil N v v) (bil N w w) = rows u v w * N * (rows u v w)ᵀ := by
    rw [gram_eq, h1, h2, h3, bil_comm hN v u, bil_comm hN w u, bil_comm hN w v, h1, h2, h3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag3]
  have hd : (rows u v w).det ≠ 0 := by
    intro h0
    have := base_det hN h1 h2 h3
    rw [h0] at this
    exact mul_ne_zero (mul_ne_zero hu hv) hw (by rw [this]; ring)
  have e2 : (rows u v w * N * (rows u v w)ᵀ).map φ
      = (rows u v w).map φ * N.map φ * ((rows u v w).map φ)ᵀ := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  rw [e, e2, aniso_congr]
  have : ((rows u v w).map φ).det = φ (rows u v w).det := by
    rw [RingHom.map_det]; rfl
  rw [this]; exact (map_ne_zero φ).2 hd

end Change

/-! ### Uncolourable forms over a number field -/

section NF
variable {F : Type*} [Field F] [NumberField F] {M : Matrix (Fin 3) (Fin 3) F}

theorem dyadic_of_anisotropic (hM : M.IsSymm) (h : ¬Colourable M) (v : HeightOneSpectrum (𝓞 F))
    (hv : AnisotropicAt M v) : Dyadic v := by
  by_contra h2
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact h ⟨_, odd_prime_colouring v hM h2 hv⟩

/-- **Parity theorem**, from Hilbert reciprocity. -/
theorem parity_form (hrec : HilbertReciprocity F) (hM : M.IsSymm) (ha : Anisotropic M)
    (h : ¬Colourable M) :
    (∀ v : HeightOneSpectrum (𝓞 F), AnisotropicAt M v → Dyadic v) ∧
    {v : HeightOneSpectrum (𝓞 F) | Dyadic v ∧ AnisotropicAt M v}.Finite ∧
    Even ({s : F →+* ℝ | DefiniteAt M s}.ncard +
      {v : HeightOneSpectrum (𝓞 F) | Dyadic v ∧ AnisotropicAt M v}.ncard) := by
  have hdy := dyadic_of_anisotropic hM h
  -- an orthogonal base, from the empty colouring
  obtain ⟨u, v, w, hu, hv, hw, h1, h2, h3⟩ : ∃ u v w : Fin 3 → F, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      bil M u v = 0 ∧ bil M u w = 0 ∧ bil M v w = 0 := by
    by_contra hn
    exact h ⟨∅, by simp, by simp, fun u v w hu hv hw h1 h2 h3 =>
      absurd ⟨u, v, w, hu, hv, hw, h1, h2, h3⟩ hn⟩
  obtain ⟨hf, he⟩ := hrec _ _ _ (ha.ne hu) (ha.ne hv) (ha.ne hw)
  have e1 : {v : HeightOneSpectrum (𝓞 F) | Dyadic v ∧ AnisotropicAt M v} =
      {p | AnisotropicAt (diag3 (bil M u u) (bil M v v) (bil M w w)) p} := by
    ext p
    simp only [Set.mem_ofPred_eq, AnisotropicAt,
      ← aniso_diag hM h1 h2 h3 (ha.ne hu) (ha.ne hv) (ha.ne hw)]
    exact ⟨fun h => h.2, fun h => ⟨hdy p h, h⟩⟩
  have e2 : {s : F →+* ℝ | DefiniteAt M s} =
      {s | DefiniteAt (diag3 (bil M u u) (bil M v v) (bil M w w)) s} := by
    ext s
    simp only [Set.mem_ofPred_eq, DefiniteAt,
      ← aniso_diag hM h1 h2 h3 (ha.ne hu) (ha.ne hv) (ha.ne hw)]
  exact ⟨hdy, e1 ▸ hf, by rw [e1, e2]; exact he⟩

end NF

/-! ### Real places -/

/-- An anisotropic real form is positive or negative definite. -/
theorem definite_sign {N : Matrix (Fin 3) (Fin 3) ℝ} (hN : N.IsSymm) (h : Anisotropic N) :
    N.PosDef ∨ (-N).PosDef := by
  have key : ∀ u v, 0 < bil N u u → ¬bil N v v < 0 := by
    intro u v hu hv
    -- a zero of t ↦ q(u + t v)
    have hD : 0 ≤ discrim (bil N v v) (2 * bil N u v) (bil N u u) := by
      unfold discrim; nlinarith [sq_nonneg (bil N u v), mul_pos hu (neg_pos.2 hv)]
    obtain ⟨t, ht⟩ := exists_quadratic_eq_zero hv.ne ⟨√(discrim (bil N v v) (2 * bil N u v)
      (bil N u u)), (Real.mul_self_sqrt hD).symm⟩
    have h0 : u + t • v = 0 := h _ (by
      simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, bil_comm hN v u]
      linear_combination ht)
    have hu' : u = (-t) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
    rw [hu', bil_smul_left, bil_smul_right] at hu
    nlinarith [mul_self_nonneg t]
  have pd : ∀ N' : Matrix (Fin 3) (Fin 3) ℝ, N'.IsSymm → (∀ v, v ≠ 0 → 0 < bil N' v v) →
      N'.PosDef := by
    intro N' hs hp
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hs
    · simpa [bil] using hp v hv
  by_cases hp : ∃ u, 0 < bil N u u
  · obtain ⟨u, hu⟩ := hp
    exact Or.inl (pd N hN fun v hv => lt_of_le_of_ne (not_lt.1 (key u v hu)) (h.ne hv).symm)
  · push Not at hp
    refine Or.inr (pd _ hN.neg fun v hv => ?_)
    have : bil (-N) v v = -bil N v v := by simp [bil, Matrix.neg_mulVec]
    rw [this]; exact neg_pos.2 (lt_of_le_of_ne (hp v) (h.ne hv))

/-! ### `ℚ` -/

/-- `x² + y² + z²` is anisotropic over `ℚ₂`. -/
theorem three_squares_two (x y z : ℚ_[2]) (h : x * x + y * y + z * z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have main : ∀ x y z : ℚ_[2], x ≠ 0 → ‖y‖ ≤ ‖x‖ → ‖z‖ ≤ ‖x‖ → x * x + y * y + z * z ≠ 0 := by
    intro x y z hx hy hz h
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    let a : ℤ_[2] := ⟨y / x, by rw [norm_div]; exact (div_le_one hx').2 hy⟩
    let b : ℤ_[2] := ⟨z / x, by rw [norm_div]; exact (div_le_one hx').2 hz⟩
    have e : 1 + a * a + b * b = 0 := by
      apply Subtype.ext
      change 1 + y / x * (y / x) + z / x * (z / x) = 0
      field_simp; linear_combination h
    have e' := congrArg (PadicInt.toZModPow (p := 2) 2) e
    simp only [map_add, map_mul, map_one, map_zero] at e'
    revert e'
    generalize PadicInt.toZModPow (p := 2) 2 a = s
    generalize PadicInt.toZModPow (p := 2) 2 b = t
    revert s t
    decide
  by_contra hn
  have hmax : (‖y‖ ≤ ‖x‖ ∧ ‖z‖ ≤ ‖x‖) ∨ (‖x‖ ≤ ‖y‖ ∧ ‖z‖ ≤ ‖y‖) ∨ (‖x‖ ≤ ‖z‖ ∧ ‖y‖ ≤ ‖z‖) := by
    rcases le_total ‖y‖ ‖x‖ with h1 | h1 <;> rcases le_total ‖z‖ ‖x‖ with h2 | h2 <;>
      rcases le_total ‖z‖ ‖y‖ with h3 | h3 <;>
      first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  rcases hmax with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hx : x = 0
    · exact hn ⟨hx, by simpa [hx] using h1, by simpa [hx] using h2⟩
    · exact main x y z hx h1 h2 h
  · by_cases hy : y = 0
    · exact hn ⟨by simpa [hy] using h1, hy, by simpa [hy] using h2⟩
    · exact main y x z hy h1 h2 (by linear_combination h)
  · by_cases hz : z = 0
    · exact hn ⟨by simpa [hz] using h1, by simpa [hz] using h2, hz⟩
    · exact main z x y hz h1 h2 (by linear_combination h)

theorem rational_similar {M : Matrix (Fin 3) (Fin 3) ℚ} (hM : M.IsSymm)
    (hpos : ∀ v, v ≠ 0 → 0 < bil M v v) (h : ¬Colourable M) {L : Type*} [Field L] (φ : ℚ →+* L) :
    Anisotropic (M.map φ) ↔ ∀ x y z : L, x * x + y * y + z * z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨c, e, hc, he⟩ := rational_form hM hpos h
  have h1 : bil M (e 0) (e 1) = 0 := by rw [he]; simp
  have h2 : bil M (e 0) (e 2) = 0 := by rw [he]; simp
  have h3 : bil M (e 1) (e 2) = 0 := by rw [he]; simp
  have q : ∀ i, bil M (e i) (e i) = c := fun i => by rw [he]; simp
  have hc' : φ c ≠ 0 := (map_ne_zero φ).2 hc.ne'
  rw [aniso_diag hM h1 h2 h3 (by rw [q]; exact hc.ne') (by rw [q]; exact hc.ne')
    (by rw [q]; exact hc.ne') φ, q, q, q]
  have hb : ∀ v : Fin 3 → L, bil ((diag3 c c c).map φ) v v
      = φ c * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) := by
    intro v
    simp [bil, diag3, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.diagonal]; ring
  constructor
  · intro ha x y z hxyz
    have := ha ![x, y, z] (by rw [hb]; simp [hxyz])
    exact ⟨congrFun this 0, congrFun this 1, congrFun this 2⟩
  · intro ha v hv
    rw [hb, mul_eq_zero, or_iff_right hc'] at hv
    obtain ⟨h0, h1, h2⟩ := ha _ _ _ hv
    ext i; fin_cases i <;> assumption

theorem aniso_transfer {M : Matrix (Fin 3) (Fin 3) ℚ} {L L' : Type*} [Field L] [Field L']
    (e : L ≃+* L') (φ : ℚ →+* L) (φ' : ℚ →+* L') (ha : Anisotropic (M.map φ)) :
    Anisotropic (M.map φ') := by
  have hf : φ' = (e : L →+* L').comp φ := Subsingleton.elim _ _
  intro w hw
  have h2 := bil_map (M := M.map φ) (e : L →+* L') (e.symm ∘ w) (e.symm ∘ w)
  have h1 : (⇑(e : L →+* L')) ∘ (e.symm ∘ w) = w := by ext i; simp
  rw [h1, Matrix.map_map] at h2
  have h3 : bil (M.map φ) (e.symm ∘ w) (e.symm ∘ w) = 0 := by
    apply e.injective
    rw [map_zero, ← hw, hf]
    exact h2.symm
  exact funext fun i => (map_eq_zero e.symm).1 (congrFun (ha _ h3) i)

theorem prime_ideal (p : Nat.Primes) (h2 : p.1 ≠ 2) :
    (2 : ℤ) ∉ ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p).asIdeal := by
  intro h
  have hgen := congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply p)
  change Rat.HeightOneSpectrum.natGenerator _ = p.1 at hgen
  have := (Rat.HeightOneSpectrum.natGenerator_dvd_iff _ (n := 2)).2 (by
    have := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv ℤ) h
    rwa [map_ofNat] at this)
  rw [hgen] at this
  exact h2 ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).1 this)

/-- The odd-prime theorem over `ℚ` with the `p`-adic numbers of Mathlib. -/
theorem odd_prime_rat {M : Matrix (Fin 3) (Fin 3) ℚ} (hM : M.IsSymm) (p : ℕ) [hp : Fact p.Prime]
    (h2 : p ≠ 2) (ha : Anisotropic (M.map (algebraMap ℚ ℚ_[p]))) : Colourable M := by
  have h2v := prime_ideal ⟨p, hp.out⟩ h2
  have hf : Finite (ℤ ⧸ ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, hp.out⟩).asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient (HeightOneSpectrum.ne_bot _)
  exact ⟨_, odd_prime_colouring _ hM h2v (aniso_transfer
    (Padic.adicCompletionEquiv (R := ℤ) ⟨p, hp.out⟩).toRingEquiv (algebraMap ℚ ℚ_[p]) _ ha)⟩

/-- **Parity over `ℚ`, without any hypothesis.** -/
theorem rational_places {M : Matrix (Fin 3) (Fin 3) ℚ} (hM : M.IsSymm)
    (hpos : ∀ v, v ≠ 0 → 0 < bil M v v) (h : ¬Colourable M) (p : ℕ) [hp : Fact p.Prime] :
    Anisotropic (M.map (algebraMap ℚ ℚ_[p])) ↔ p = 2 := by
  constructor
  · intro ha
    by_contra h2
    exact h (odd_prime_rat hM p h2 ha)
  · rintro rfl
    exact (rational_similar hM hpos h _).2 three_squares_two

end Fields
