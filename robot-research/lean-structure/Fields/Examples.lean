import Fields.Moving
import Fields.General
import Mathlib.RingTheory.LaurentSeries

/-! # Controls -/

namespace Fields

open TriangleRules
open scoped InnerProductSpace

/-- The whole-number system has coordinates in `ℚ` with the usual form. -/
theorem moving36_coord : HasCoordinates (Rat.castHom ℝ) (1 : Matrix (Fin 3) (Fin 3) ℚ)
    (fun v i => (moving36 v i : ℚ)) fun v => intRay (moving36 v) := by
  refine ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, ?_, fun v => ⟨1, one_ne_zero, ?_⟩⟩
  · intro i j
    simp only [OrthonormalBasis.coe_toBasis, Matrix.one_apply]
    rw [orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i j]
    split_ifs <;> simp
  · ext j; fin_cases j <;> simp [intRay, Fin.sum_univ_three]

/-- The hypotheses of 2c can be met: the rays of `ℚ³` have no colouring for `x² + y² + z²`. -/
theorem usual_form_uncolourable : ¬Colourable (1 : Matrix (Fin 3) (Fin 3) ℚ) :=
  not_colourable moving36_isKS moving36_coord

theorem one_pos_def : ∀ v : Fin 3 → ℚ, v ≠ 0 → 0 < bil (1 : Matrix (Fin 3) (Fin 3) ℚ) v v := by
  intro v hv
  have h := moving36_coord.pos v hv
  exact (Rat.cast_pos (K := ℝ)).1 h

/-- **1a is false for `p = 2`**: `x² + y² + z²` is anisotropic over `ℚ₂` but has no colouring. -/
theorem two_is_different : ∃ M : Matrix (Fin 3) (Fin 3) ℚ, M.IsSymm ∧
    Anisotropic (M.map (algebraMap ℚ ℚ_[2])) ∧ ¬Colourable M :=
  ⟨1, Matrix.isSymm_one, (parity_over_Q Matrix.isSymm_one one_pos_def usual_form_uncolourable 2).2 rfl,
    usual_form_uncolourable⟩

/-- The hypothesis of 2a can be met: all invariants of the 36 rays are rational. -/
example : ∃ z, IntegerCoordinates (fun v => intRay (moving36 v)) z :=
  rational_system moving36_isKS fun a l =>
    ⟨_, (invariant_eq moving36_coord moving36_isKS.ne_zero a l).symm⟩

/-- `x² + y² + 3z²` is anisotropic over `ℚ₃` ... -/
theorem anisotropic_three (x y z : ℚ_[3]) (h : x * x + y * y + 3 * (z * z) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have res : ∀ (m x y z : ℚ_[3]), m ≠ 0 → ‖x‖ ≤ ‖m‖ → ‖y‖ ≤ ‖m‖ → ‖z‖ ≤ ‖m‖ →
      x * x + y * y + 3 * (z * z) = 0 → ∃ a b c : ZMod (3 ^ 2), a * a + b * b + 3 * (c * c) = 0 ∧
        (x = m → a = 1) ∧ (y = m → b = 1) ∧ (z = m → c = 1) := by
    intro m x y z hm hx hy hz h
    have hm' : 0 < ‖m‖ := norm_pos_iff.2 hm
    let a : ℤ_[3] := ⟨x / m, by rw [norm_div]; exact (div_le_one hm').2 hx⟩
    let b : ℤ_[3] := ⟨y / m, by rw [norm_div]; exact (div_le_one hm').2 hy⟩
    let c : ℤ_[3] := ⟨z / m, by rw [norm_div]; exact (div_le_one hm').2 hz⟩
    have e : a * a + b * b + 3 * (c * c) = 0 := by
      apply Subtype.ext
      change x / m * (x / m) + y / m * (y / m) + 3 * (z / m * (z / m)) = 0
      field_simp; linear_combination h
    have one : ∀ (r : ℚ_[3]) (hr : ‖r / m‖ ≤ 1), r = m →
        PadicInt.toZModPow (p := 3) 2 (⟨r / m, hr⟩ : ℤ_[3]) = 1 := by
      intro r hr h
      have : (⟨r / m, hr⟩ : ℤ_[3]) = (1 : ℤ_[3]) :=
        Subtype.ext (show r / m = ((1 : ℤ_[3]) : ℚ_[3]) by rw [h, div_self hm]; rfl)
      exact (congrArg (PadicInt.toZModPow (p := 3) 2) this).trans (map_one _)
    refine ⟨PadicInt.toZModPow 2 a, PadicInt.toZModPow 2 b, PadicInt.toZModPow 2 c, ?_, one x _,
      one y _, one z _⟩
    have e' := congrArg (PadicInt.toZModPow (p := 3) 2) e
    simpa only [map_add, map_mul, map_zero, map_ofNat] using e'
  have d1 : ∀ b c : ZMod (3 ^ 2), 1 * 1 + b * b + 3 * (c * c) ≠ 0 := by decide
  have d2 : ∀ a c : ZMod (3 ^ 2), a * a + 1 * 1 + 3 * (c * c) ≠ 0 := by decide
  have d3 : ∀ a b : ZMod (3 ^ 2), a * a + b * b + 3 * (1 * 1) ≠ 0 := by decide
  by_contra hn
  have hmax : ∃ m, (m = x ∨ m = y ∨ m = z) ∧ ‖x‖ ≤ ‖m‖ ∧ ‖y‖ ≤ ‖m‖ ∧ ‖z‖ ≤ ‖m‖ := by
    rcases le_total ‖y‖ ‖x‖ with h1 | h1 <;> rcases le_total ‖z‖ ‖x‖ with h2 | h2 <;>
      rcases le_total ‖z‖ ‖y‖ with h3 | h3 <;>
      first
      | exact ⟨x, Or.inl rfl, by linarith, by linarith, by linarith⟩
      | exact ⟨y, Or.inr (Or.inl rfl), by linarith, by linarith, by linarith⟩
      | exact ⟨z, Or.inr (Or.inr rfl), by linarith, by linarith, by linarith⟩
  obtain ⟨m, hm, h1, h2, h3⟩ := hmax
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h1 h2 h3
    exact hn ⟨norm_le_zero_iff.1 h1, norm_le_zero_iff.1 h2, norm_le_zero_iff.1 h3⟩
  obtain ⟨a, b, c, e, ha, hb, hc⟩ := res m x y z hm0 h1 h2 h3 h
  rcases hm with hm | hm | hm
  · rw [ha hm.symm] at e; exact d1 _ _ e
  · rw [hb hm.symm] at e; exact d2 _ _ e
  · rw [hc hm.symm] at e; exact d3 _ _ e

/-- ... so its rays have a colouring: **the hypotheses of 1a can be met by a definite form.** -/
theorem example_three : Colourable (diag3 (1 : ℚ) 1 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine odd_prime_over_Q (Matrix.isSymm_diagonal _) 3 (by norm_num) fun v hv => ?_
  have e : bil ((diag3 (1 : ℚ) 1 3).map (algebraMap ℚ ℚ_[3])) v v
      = v 0 * v 0 + v 1 * v 1 + 3 * (v 2 * v 2) := by
    simp [bil, diag3, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.diagonal]; ring
  rw [e] at hv
  obtain ⟨h0, h1, h2⟩ := anisotropic_three _ _ _ hv
  ext i; fin_cases i <;> assumption

/-! ### The reciprocity hypothesis at one form -/

open IsDedekindDomain NumberField in
/-- What `HilbertReciprocity ℚ` claims for `x² + y² + z²` is true: one real embedding, one finite
place (the prime 2), together 2. -/
theorem reciprocity_usual_form :
    {s : ℚ →+* ℝ | DefiniteAt (diag3 (1 : ℚ) 1 1) s}.ncard = 1 ∧
    {v : HeightOneSpectrum (𝓞 ℚ) | AnisotropicAt (diag3 (1 : ℚ) 1 1) v}.ncard = 1 := by
  have e1 : diag3 (1 : ℚ) 1 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag3]
  rw [e1]
  constructor
  · rw [Set.ncard_eq_one]
    refine ⟨Rat.castHom ℝ, Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun s _ => Subsingleton.elim _ _⟩⟩
    intro v hv
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at hv
    simp only [bil, Matrix.one_mulVec, dotProduct_self_eq_zero] at hv
    exact hv
  · rw [Set.ncard_eq_one]
    let P := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
    refine ⟨P.symm ⟨2, Nat.prime_two⟩, Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun v hv => ?_⟩⟩
    · exact aniso_transfer (Padic.adicCompletionEquiv (R := 𝓞 ℚ) ⟨2, Nat.prime_two⟩).toRingEquiv
        (algebraMap ℚ ℚ_[2]) _
        ((parity_over_Q Matrix.isSymm_one one_pos_def usual_form_uncolourable 2).2 rfl)
    · have h2 := dyadic_of_anisotropic Matrix.isSymm_one usual_form_uncolourable v hv
      refine (Equiv.eq_symm_apply P).2 (Subtype.ext ?_)
      have := (Rat.HeightOneSpectrum.natGenerator_dvd_iff v (n := 2)).2 (by
        have := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) h2
        rwa [map_ofNat] at this)
      exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator v)
        Nat.prime_two).1 this

/-! ### The residue field must be finite

`K = ℚ((X))`, a complete field with a discrete valuation, residue field `ℚ` of characteristic 0. -/

/-- The coefficient of a square at twice a lower bound of the order. -/
theorem coeff_square (f : LaurentSeries ℚ) (n : ℤ) (h : ∀ m < n, f.coeff m = 0) :
    (f * f).coeff (n + n) = f.coeff n * f.coeff n := by
  rw [HahnSeries.coeff_mul]
  rw [Finset.sum_eq_single (n, n)]
  · rintro ⟨i, j⟩ hij hne
    have hs := (Finset.mem_antidiagonal.1 hij).2.2
    simp only at hs ⊢
    rcases lt_or_ge i n with hi | hi
    · rw [h i hi, zero_mul]
    · rcases lt_or_ge j n with hj | hj
      · rw [h j hj, mul_zero]
      · exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
  · intro hn
    by_contra h0
    exact hn (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul h0, left_ne_zero_of_mul h0, rfl⟩)

/-- `x² + y² + z²` is anisotropic over `ℚ((X))`. -/
theorem laurent_anisotropic : Anisotropic (1 : Matrix (Fin 3) (Fin 3) (LaurentSeries ℚ)) := by
  classical
  intro v hv
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  -- the smallest order
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => v i ≠ 0)
    (fun i => (v i).order) ⟨i₀, by simp [hi₀]⟩
  have hj0 : v j ≠ 0 := by simpa using hj
  set n := (v j).order
  have hlow : ∀ i, ∀ m < n, (v i).coeff m = 0 := by
    intro i m hm
    by_cases hi : v i = 0
    · simp [hi]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (hm.trans_le (hmin i (by simp [hi])))
  have e : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 0 := by
    simpa [bil, dotProduct, Fin.sum_univ_three] using hv
  have e2 := congrArg (fun f : LaurentSeries ℚ => f.coeff (n + n)) e
  simp only [HahnSeries.coeff_add, coeff_square _ n (hlow _), HahnSeries.coeff_zero] at e2
  have hc : (v j).coeff n ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 hj0
  have p : ∀ i, 0 ≤ (v i).coeff n * (v i).coeff n := fun i => mul_self_nonneg _
  have : (v j).coeff n * (v j).coeff n = 0 := by
    have := p 0; have := p 1; have := p 2
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at * <;> linarith
  exact hc (mul_self_eq_zero.1 this)

/-- A colouring over a larger field restricts to a smaller one. -/
theorem colourable_restrict {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {M : Matrix (Fin 3) (Fin 3) K} (h : Colourable (M.map φ)) : Colourable M := by
  obtain ⟨c, hc⟩ := h
  have h0 : ∀ v : Fin 3 → K, v ≠ 0 → φ ∘ v ≠ 0 := fun v hv h =>
    hv (funext fun i => (map_eq_zero φ).1 (congrFun h i))
  have ho : ∀ u v, bil M u v = 0 → bil (M.map φ) (φ ∘ u) (φ ∘ v) = 0 := fun u v h => by
    rw [bil_map, h, map_zero]
  refine ⟨{v | φ ∘ v ∈ c}, ?_, fun u v hu hv h => hc.pair _ _ (h0 u hu) (h0 v hv) (ho u v h),
    fun u v w hu hv hw h1 h2 h3 => hc.base _ _ _ (h0 u hu) (h0 v hv) (h0 w hw) (ho _ _ h1)
      (ho _ _ h2) (ho _ _ h3)⟩
  intro r hr v
  have : φ ∘ (r • v) = φ r • (φ ∘ v) := by ext i; simp
  simp only [Set.mem_ofPred_eq, this]
  exact hc.ray _ ((map_ne_zero φ).2 hr) _

/-- **The odd-prime theorem fails for infinite residue fields**: over the complete discretely
valued field `ℚ((X))`, residue characteristic 0, the form `x² + y² + z²` is anisotropic and has no
colouring. -/
theorem residue_field_must_be_finite : ∃ M : Matrix (Fin 3) (Fin 3) (LaurentSeries ℚ),
    M.IsSymm ∧ Anisotropic M ∧ ¬Colourable M := by
  refine ⟨1, Matrix.isSymm_one, laurent_anisotropic, fun h => usual_form_uncolourable ?_⟩
  refine colourable_restrict (HahnSeries.C : ℚ →+* LaurentSeries ℚ) ?_
  rwa [Matrix.map_one _ (map_zero _) (map_one _)]

end Fields
