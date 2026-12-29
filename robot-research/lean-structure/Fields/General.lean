import Fields.Main

/-! # General forms -/

namespace Fields

open TriangleRules NumberField IsDedekindDomain
open scoped InnerProductSpace WithZero

variable {V : Type} {K : Type*} [Field K] {ι : K →+* ℝ} {M : Matrix (Fin 3) (Fin 3) K}
  {y : V → Fin 3 → K} {x : V → E}

/-- **G1.  Every quadratic character is defeated by a right angle of the system.**
A Kochen-Specker system with coordinates in any field `K` and form `M`; `χ` any homomorphism
`Kˣ → {1, -1}`, extended by `χ 0 = 0`.  Then two orthogonal rays `u`, `v` *of the system* have
`χ (det M * q) = 1` at both. -/
theorem character_pair (hx : IsKS x) (H : HasCoordinates ι M y x) (χ : K →*₀ ℤ) :
    ∃ u v, u ≠ v ∧ ⟪x u, x v⟫_ℝ = 0 ∧
      χ (M.det * bil M (y u) (y u)) = 1 ∧ χ (M.det * bil M (y v) (y v)) = 1 := by
  by_contra hn
  push Not at hn
  have h0 := H.coord_ne_zero hx.ne_zero
  have ha := H.anisotropic
  obtain ⟨u, v, w, -, -, -, h1, h2, h3, hu, hv, hw⟩ :=
    hx.uncolourable {v | χ (M.det * bil M (y v) (y v)) = 1}
      (fun u hu v hv huv h => hn u v huv h hu hv)
  have e := base_det H.symm ((H.orth u v).1 h1) ((H.orth u w).1 h2) ((H.orth v w).1 h3)
  have hne := mul_ne_zero (mul_ne_zero (ha.ne (h0 u)) (ha.ne (h0 v))) (ha.ne (h0 w))
  have hd : M.det ≠ 0 := fun h => hne (by rw [e, h, zero_mul])
  have hr : (rows (y u) (y v) (y w)).det ≠ 0 := fun h => hne (by rw [e, h]; ring)
  have m1 : ∀ v, χ (M.det * bil M (y v) (y v)) ≠ 1 → χ (M.det * bil M (y v) (y v)) = -1 :=
    fun v h => (chi_sq χ (mul_ne_zero hd (ha.ne (h0 v)))).resolve_left h
  have e2 : M.det * bil M (y u) (y u) * (M.det * bil M (y v) (y v)) * (M.det * bil M (y w) (y w))
      = (M.det ^ 2 * (rows (y u) (y v) (y w)).det) * (M.det ^ 2 * (rows (y u) (y v) (y w)).det) := by
    linear_combination M.det ^ 3 * e
  have e3 := congrArg χ e2
  rw [map_mul χ (_ * _), map_mul χ (M.det * _), m1 u hu, m1 v hv, m1 w hw, map_mul χ (_ * _)] at e3
  rcases chi_sq χ (mul_ne_zero (pow_ne_zero 2 hd) hr) with h | h <;> rw [h] at e3 <;>
    norm_num at e3

/-- **G2.  The same for a discrete valuation**, with any residue field (finite or not, also of
characteristic 2): two orthogonal rays of the system have `det M * q` of even order. -/
theorem valuation_pair (hx : IsKS x) (H : HasCoordinates ι M y x) (v : Valuation K ℤᵐ⁰) :
    ∃ a b, a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0 ∧ Even (WithZero.log (v (M.det * bil M (y a) (y a)))) ∧
      Even (WithZero.log (v (M.det * bil M (y b) (y b)))) := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := character_pair hx H (valChar v)
  exact ⟨a, b, h1, h2, (valChar_one h3).2, (valChar_one h4).2⟩

/-- **G3.  A discrete valuation colours unless the form is similar to a unit form**: any field, any
discrete valuation, no completion and no condition on the residue field. -/
theorem valuation_colouring (hM : M.IsSymm) (ha : Anisotropic M) (v : Valuation K ℤᵐ⁰)
    (h : ¬∃ a b c, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ bil M a b = 0 ∧ bil M a c = 0 ∧ bil M b c = 0 ∧
      Even (WithZero.log (v (M.det * bil M a a))) ∧ Even (WithZero.log (v (M.det * bil M b b))) ∧
      Even (WithZero.log (v (M.det * bil M c c)))) : Colourable M :=
  ⟨_, character_colouring hM ha (valChar v) fun ⟨a, b, c, h1, h2, h3, h4, h5, h6, e1, e2, e3⟩ =>
    h ⟨a, b, c, h1, h2, h3, h4, h5, h6, (valChar_one e1).2, (valChar_one e2).2, (valChar_one e3).2⟩⟩

/-- **G4.  Fields with one real place.**  Under Hilbert reciprocity: if `F` has only one embedding
into `ℝ`, the form of a system over `F` is anisotropic at a place above 2. -/
theorem dyadic_of_one_real_place {F : Type*} [Field F] [NumberField F] (hrec : HilbertReciprocity F)
    {ι : F →+* ℝ} (h1 : ∀ s : F →+* ℝ, s = ι) {M : Matrix (Fin 3) (Fin 3) F} {y : V → Fin 3 → F}
    (hx : IsKS x) (H : HasCoordinates ι M y x) :
    ∃ v : HeightOneSpectrum (𝓞 F), Dyadic v ∧ AnisotropicAt M v := by
  by_contra hv
  obtain ⟨-, hι, -, he⟩ := parity hrec hx H
  have h0 : {v : HeightOneSpectrum (𝓞 F) | Dyadic v ∧ AnisotropicAt M v} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun v h => hv ⟨v, h⟩
  have h2 : {s : F →+* ℝ | DefiniteAt M s} = {ι} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hι, fun s _ => h1 s⟩
  rw [h0, h2, Set.ncard_empty, Set.ncard_singleton] at he
  exact absurd he (by decide)

end Fields
