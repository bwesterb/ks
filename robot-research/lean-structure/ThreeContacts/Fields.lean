import ThreeContacts.Main
import Mathlib.Analysis.Matrix.Order
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The field of the relative position has degree at most eight

Each piece has coordinates in a real field `K`, with a positive definite metric over `K`.  A map `T`
takes the coordinates of the second piece to those of the first, up to a common factor, and one entry
of `T` is 1; so the entries of `T` are the ratios of entries of any multiple of `T`.
-/

open Matrix

namespace ThreeContacts

/-- Conjugate relative maps over the complex numbers, scaled to have entry `(m, n)` equal to 1. -/
def Conj (G G' : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → Fin 3 → ℝ) (m n : Fin 3) :
    Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  {U | U m n = 1 ∧ (∃ ν : ℂ, ν ≠ 0 ∧ Uᵀ * cm G * U = ν • cm G') ∧
    ∀ i, cv (a i) ⬝ᵥ ((cm G * U) *ᵥ cv (b i)) = 0}

theorem factor {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ, IsUnit L.det ∧ G = Lᵀ * L := by
  open scoped MatrixOrder in
  have h0 : 0 ≤ G := nonneg_iff_posSemidef.2 hG.posSemidef
  have h1 : CFC.sqrt G * CFC.sqrt G = G := CFC.sqrt_mul_sqrt_self G h0
  have h2 : (CFC.sqrt G)ᵀ = CFC.sqrt G := by
    have := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg G)).1
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
  refine ⟨CFC.sqrt G, ?_, by rw [h2, h1]⟩
  have := hG.det_pos
  rw [← h1, det_mul] at this
  exact (left_ne_zero_of_mul this.ne').isUnit

theorem cm_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) : cm (A * B) = cm A * cm B :=
  (Complex.ofRealHom).mapMatrix.map_mul A B

theorem cm_unit {L : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit L.det) : IsUnit (cm L).det := by
  have : (cm L).det = ((L.det : ℝ) : ℂ) := ((Complex.ofRealHom).map_det L).symm
  rw [this]
  exact (Complex.ofReal_ne_zero.2 h.ne_zero).isUnit

theorem different_map {L : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit L.det) {v w : Fin 3 → ℝ}
    (d : Different v w) : Different (L *ᵥ v) (L *ᵥ w) := by
  have inj : ∀ {x y : Fin 3 → ℝ}, L *ᵥ x = L *ᵥ y → x = y := fun {x y} e => by
    have := congrArg (L⁻¹ *ᵥ ·) e
    simpa [mulVec_mulVec, nonsing_inv_mul _ h] using this
  refine ⟨fun e => d.1 (inj (by rw [e, mulVec_zero])), fun e => d.2.1 (inj (by rw [e, mulVec_zero])),
    fun r e => d.2.2 r (inj (by rw [e, mulVec_smul]))⟩

/-- **At most eight conjugates.** -/
theorem conj_card {G G' : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) (hG' : G'.PosDef)
    {a b : Fin 3 → Fin 3 → ℝ} (ha : ∀ i j, i ≠ j → Different (a i) (a j))
    (hb : ∀ i j, i ≠ j → Different (b i) (b j)) (m n : Fin 3) : (Conj G G' a b m n).encard ≤ 8 := by
  classical
  obtain ⟨L, hL, rfl⟩ := factor hG
  obtain ⟨M, hM, rfl⟩ := factor hG'
  have cL := cm_unit hL
  have cM := cm_unit hM
  have tr : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, cm Aᵀ = (cm A)ᵀ := fun _ => rfl
  have key : ∀ U ∈ Conj (Lᵀ * L) (Mᵀ * M) a b m n, ∃ ρ : ℂ, ρ ≠ 0 ∧
      ρ • (cm L * U * (cm M)⁻¹) ∈ CContacts (fun i => L *ᵥ a i) (fun i => M *ᵥ b i) := by
    rintro U ⟨-, ⟨ν, ν0, hν⟩, hc⟩
    rw [cm_mul, cm_mul, tr, tr] at hν
    set W := cm L * U * (cm M)⁻¹ with hW
    have hWW : Wᵀ * W = ν • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      calc Wᵀ * W = ((cm M)⁻¹)ᵀ * (Uᵀ * ((cm L)ᵀ * cm L) * U) * (cm M)⁻¹ := by
            rw [hW]; simp only [transpose_mul, Matrix.mul_assoc]
        _ = ν • ((cm M * (cm M)⁻¹)ᵀ * (cm M * (cm M)⁻¹)) := by
            rw [hν]; simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := by rw [mul_nonsing_inv _ cM]; simp
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ν⁻¹ (n := 2) (by norm_num)
    have σ0 : σ ≠ 0 := by rintro rfl; exact inv_ne_zero ν0 (by rw [← hσ]; ring)
    have one : ∀ ρ : ℂ, ρ ^ 2 = ν⁻¹ → (ρ • W) * (ρ • W)ᵀ = 1 := fun ρ hρ => by
      refine mul_eq_one_comm.1 ?_
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hWW, smul_smul, smul_smul, ← sq, hρ,
        inv_mul_cancel₀ ν0, one_smul]
    have contact : ∀ ρ : ℂ, ∀ i, cv (L *ᵥ a i) ⬝ᵥ ((ρ • W) *ᵥ cv (M *ᵥ b i)) = 0 := fun ρ i => by
      rw [← cv_mul, ← cv_mul, smul_mulVec, dotProduct_smul, mulVec_mulVec, hW, Matrix.mul_assoc,
        nonsing_inv_mul _ cM, Matrix.mul_one, dotProduct_comm, dotProduct_mulVec,
        ← mulVec_transpose, mulVec_mulVec, dotProduct_comm, ← Matrix.mul_assoc, ← tr, ← cm_mul, hc i,
        smul_zero]
    have dd : (σ • W).det = 1 ∨ (σ • W).det = -1 := by
      refine mul_self_eq_one_iff.1 ?_
      have := congrArg det (one σ hσ)
      rwa [det_mul, det_transpose, det_one] at this
    rcases dd with d | d
    · exact ⟨σ, σ0, ⟨one σ hσ, d⟩, contact σ⟩
    · refine ⟨-σ, neg_ne_zero.2 σ0, ⟨one (-σ) (by rw [neg_sq, hσ]), ?_⟩, contact (-σ)⟩
      rw [neg_smul, det_neg, d]; norm_num
  choose! ρ ρ0 hρ using key
  refine le_trans ?_ (eight_complex (fun i j hij => different_map hL (ha i j hij))
    (fun i j hij => different_map hM (hb i j hij)))
  refine Set.encard_le_encard_of_injOn (f := fun U => ρ U • (cm L * U * (cm M)⁻¹)) hρ ?_
  intro U hU V hV h
  have h' : ρ U • U = ρ V • V := by
    have := congrArg (fun X => (cm L)⁻¹ * X * cm M) h
    simpa [Matrix.mul_assoc, nonsing_inv_mul _ cM, ← Matrix.mul_assoc (cm L)⁻¹,
      nonsing_inv_mul _ cL] using this
  have e := congrFun (congrFun h' m) n
  simp only [Matrix.smul_apply, hU.1, hV.1, smul_eq_mul, mul_one] at e
  rw [e] at h'
  exact smul_right_injective _ (ρ0 V hV) h'

/-! ### Algebraic if there are finitely many conjugates -/

/-- In a domain of finite type over `K ⊆ ℂ` with finitely many homomorphisms to `ℂ` every element is
algebraic over `K`. -/
theorem integral_of_finite {K A : Type*} [Field K] [Algebra K ℂ] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] [Finite (A →ₐ[K] ℂ)] (x : A) : IsIntegral K x := by
  classical
  by_contra hx
  have tx : Transcendental K x := fun h => hx h.isIntegral
  have := Fintype.ofFinite (A →ₐ[K] ℂ)
  let q (φ : A →ₐ[K] ℂ) : Polynomial K := if IsIntegral K (φ x) then minpoly K (φ x) else 1
  have q0 : ∀ φ, q φ ≠ 0 := fun φ => by
    simp only [q]; split_ifs with h
    · exact minpoly.ne_zero h
    · exact one_ne_zero
  have p0 : Polynomial.aeval x (∏ φ, q φ) ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.2 (fun φ _ => q0 φ) ((transcendental_iff.1 tx) _ e)
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have jac : (⊥ : Ideal A).jacobson = ⊥ :=
    IsJacobsonRing.out ‹_› (Ideal.isPrime_bot (α := A)).isRadical
  obtain ⟨m, hm, hpm⟩ : ∃ m : Ideal A, m.IsMaximal ∧ Polynomial.aeval x (∏ φ, q φ) ∉ m := by
    by_contra H
    push Not at H
    refine p0 ?_
    have : Polynomial.aeval x (∏ φ, q φ) ∈ (⊥ : Ideal A).jacobson :=
      Ideal.mem_sInf.2 fun {I} hI => H I hI.2
    rwa [jac] at this
  let := Ideal.Quotient.field m
  have fin : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let ψ : (A ⧸ m) →ₐ[K] ℂ := IsAlgClosed.lift
  let φ : A →ₐ[K] ℂ := ψ.comp (Ideal.Quotient.mkₐ K m)
  have hφ : IsIntegral K (φ x) := (Algebra.IsIntegral.isIntegral (R := K) (Ideal.Quotient.mkₐ K m x)).map ψ
  have z : φ (Polynomial.aeval x (∏ φ, q φ)) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ φ) ?_
    simp only [q, ite_eq_left hφ, minpoly.aeval]
  refine hpm (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  exact ψ.toRingHom.injective (z.trans (map_zero _).symm)

section
variable (K : Subfield ℝ)

/-- Coordinates in `K` as real vectors and matrices. -/
def rv (v : Fin 3 → K) : Fin 3 → ℝ := fun i => (v i : ℝ)
def rm (G : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) ℝ := G.map (fun x => (x : ℝ))

variable {K}

/-- Homomorphisms to `ℂ` give different conjugates. -/
theorem hom_count {G G' : Matrix (Fin 3) (Fin 3) K} (hG : (rm K G).PosDef) (hG' : (rm K G').PosDef)
    {a b : Fin 3 → Fin 3 → K} (ha : ∀ i j, i ≠ j → Different (rv K (a i)) (rv K (a j)))
    (hb : ∀ i j, i ≠ j → Different (rv K (b i)) (rv K (b j))) {m n : Fin 3}
    {B : Type*} [CommRing B] [Algebra K B] (T : Matrix (Fin 3) (Fin 3) B) (μ : B) (hμ : IsUnit μ)
    (h1 : T m n = 1)
    (hT : Tᵀ * G.map (algebraMap K B) * T = μ • G'.map (algebraMap K B))
    (hc : ∀ i, (fun k => algebraMap K B (a i k)) ⬝ᵥ
      ((G.map (algebraMap K B) * T) *ᵥ fun k => algebraMap K B (b i k)) = 0)
    (gen : ∀ φ ψ : B →ₐ[K] ℂ, (∀ i j, φ (T i j) = ψ (T i j)) → φ μ = ψ μ → φ = ψ) :
    Finite (B →ₐ[K] ℂ) ∧ Nat.card (B →ₐ[K] ℂ) ≤ 8 := by
  have comp : ∀ (φ : B →ₐ[K] ℂ) (H : Matrix (Fin 3) (Fin 3) K),
      (H.map (algebraMap K B)).map φ = cm (rm K H) := fun φ H => by
    ext i j
    exact φ.commutes _
  have eqn : ∀ φ : B →ₐ[K] ℂ, (T.map φ)ᵀ * cm (rm K G) * T.map φ = φ μ • cm (rm K G') := fun φ => by
    have := congrArg (fun X => X.map φ) hT
    rw [Matrix.map_mul, Matrix.map_mul, comp, transpose_map] at this
    rw [this, ← comp φ G']
    ext i j
    simp
  have mem : ∀ φ : B →ₐ[K] ℂ, T.map φ ∈
      Conj (rm K G) (rm K G') (fun i => rv K (a i)) (fun i => rv K (b i)) m n := fun φ => by
    refine ⟨by simp [h1], ⟨φ μ, (hμ.map φ).ne_zero, eqn φ⟩, fun i => ?_⟩
    have := congrArg φ (hc i)
    rw [map_zero, ← AlgHom.coe_toRingHom, RingHom.map_dotProduct] at this
    rw [← this]
    congr 1
    · funext k; exact (φ.commutes _).symm
    · funext k
      rw [Function.comp_apply, RingHom.map_mulVec]
      congr 1
      · rw [AlgHom.coe_toRingHom, Matrix.map_mul, comp]
      · funext k; exact (φ.commutes _).symm
  have g0 : ((rm K G' 0 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hG'.diag_pos (i := 0)).ne'
  have inj : Function.Injective fun φ : B →ₐ[K] ℂ => T.map φ := fun φ ψ h => by
    dsimp only at h
    refine gen φ ψ (fun i j => congrFun (congrFun h i) j) ?_
    have e1 := eqn φ
    rw [h, eqn ψ] at e1
    have := congrFun (congrFun e1 0) 0
    exact (mul_right_cancel₀ g0 this).symm
  have card : (Set.range fun φ : B →ₐ[K] ℂ => T.map φ).encard ≤ 8 :=
    (Set.encard_le_encard (Set.range_subset_iff.2 mem)).trans (conj_card hG hG' ha hb m n)
  rw [← Set.image_univ, inj.encard_image, Set.encard_univ] at card
  have hf : Finite (B →ₐ[K] ℂ) := by
    rw [← ENat.card_lt_top]
    exact lt_of_le_of_lt card (by decide)
  refine ⟨hf, ?_⟩
  rw [ENat.card_eq_coe_natCard] at card
  exact_mod_cast card

/-- **Degree at most eight.**  The two pieces have coordinates in `K ⊆ ℝ` and positive definite
metrics `G`, `G'` over `K`; `T` is a real similarity from the second metric to the first
(`Tᵀ G T = μ G'`, `μ ≠ 0`) with `a i ⟂ T (b i)` in the metric `G`, for three different rays on each side,
and one entry of `T` is 1.  Then the entries of `T` lie in an extension of `K` of degree at most 8. -/
theorem field_degree {G G' : Matrix (Fin 3) (Fin 3) K} (hG : (rm K G).PosDef)
    (hG' : (rm K G').PosDef) {a b : Fin 3 → Fin 3 → K}
    (ha : ∀ i j, i ≠ j → Different (rv K (a i)) (rv K (a j)))
    (hb : ∀ i j, i ≠ j → Different (rv K (b i)) (rv K (b j)))
    {T : Matrix (Fin 3) (Fin 3) ℝ} {m n : Fin 3} (h1 : T m n = 1) {μ : ℝ} (hμ : μ ≠ 0)
    (hT : Tᵀ * rm K G * T = μ • rm K G')
    (hc : ∀ i, rv K (a i) ⬝ᵥ ((rm K G * T) *ᵥ rv K (b i)) = 0) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range fun p : Fin 3 × Fin 3 => T p.1 p.2)) ∧
    Module.finrank K (IntermediateField.adjoin K (Set.range fun p : Fin 3 × Fin 3 => T p.1 p.2)) ≤ 8 := by
  -- the ring generated by the entries, `μ` and its inverse
  let S : Set ℝ := (Set.range fun p : Fin 3 × Fin 3 => T p.1 p.2) ∪ {μ}
  have Sfin : S.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  let A := Algebra.adjoin K (S ∪ {μ⁻¹})
  have inA : ∀ x ∈ S ∪ {μ⁻¹}, x ∈ A := fun x hx => Algebra.subset_adjoin hx
  have hTS : ∀ i j, T i j ∈ S := fun i j => .inl ⟨(i, j), rfl⟩
  have hμS : μ ∈ S := .inr rfl
  have ftA : Algebra.FiniteType K A :=
    (Subalgebra.fg_iff_finiteType A).1 (Subalgebra.fg_def.2 ⟨_, Sfin.union (Set.finite_singleton _), rfl⟩)
  let TA : Matrix (Fin 3) (Fin 3) A := fun i j => ⟨T i j, inA _ (.inl (hTS i j))⟩
  let μA : A := ⟨μ, inA _ (.inl hμS)⟩
  let νA : A := ⟨μ⁻¹, inA _ (.inr rfl)⟩
  have uA : μA * νA = 1 := Subtype.ext (mul_inv_cancel₀ hμ)
  have cA := hom_count hG hG' ha hb (m := m) (n := n) TA μA (IsUnit.of_mul_eq_one _ uA) (Subtype.ext h1)
    (by
      ext i j
      have := congrFun (congrFun hT i) j
      simp only [mul_apply, transpose_apply, Matrix.smul_apply, map_apply, rm, smul_eq_mul] at this ⊢
      push_cast
      exact this)
    (fun i => by
      apply Subtype.ext
      have := hc i
      simp only [dotProduct, mulVec, mul_apply, map_apply, rm, rv] at this ⊢
      push_cast
      exact this)
    (fun φ ψ h h' => by
      refine AlgHom.adjoin_ext fun x hx => ?_
      rcases hx with (⟨p, rfl⟩ | rfl) | rfl
      · exact h p.1 p.2
      · exact h'
      · have e1 : φ μA * φ νA = 1 := by rw [← map_mul, uA, map_one]
        have e2 : ψ μA * ψ νA = 1 := by rw [← map_mul, uA, map_one]
        have h'' : φ μA = ψ μA := h'
        rw [← h''] at e2
        exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e1) (e1.trans e2.symm))
  have := cA.1
  have int : ∀ x ∈ S, IsIntegral K x := fun x hx =>
    (integral_of_finite (K := K) (⟨x, inA _ (.inl hx)⟩ : A)).map A.val
  -- the field generated by the entries and `μ`
  let F := IntermediateField.adjoin K S
  have inF : ∀ x ∈ S, x ∈ F := fun x hx => IntermediateField.subset_adjoin _ _ hx
  have : Finite S := Sfin
  have fF : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin int
  let TF : Matrix (Fin 3) (Fin 3) F := fun i j => ⟨T i j, inF _ (hTS i j)⟩
  let μF : F := ⟨μ, inF _ hμS⟩
  have cF := hom_count hG hG' ha hb (m := m) (n := n) TF μF
    (IsUnit.mk0 _ (fun e => hμ (congrArg Subtype.val e))) (Subtype.ext h1)
    (by
      ext i j
      have := congrFun (congrFun hT i) j
      simp only [mul_apply, transpose_apply, Matrix.smul_apply, map_apply, rm, smul_eq_mul] at this ⊢
      push_cast
      exact this)
    (fun i => by
      apply Subtype.ext
      have := hc i
      simp only [dotProduct, mulVec, mul_apply, map_apply, rm, rv] at this ⊢
      push_cast
      exact this)
    (fun φ ψ h h' => by
      refine IntermediateField.adjoin_algHom_ext K fun x hx => ?_
      rcases hx with ⟨p, rfl⟩ | rfl
      · exact h p.1 p.2
      · exact h')
  have deg : Module.finrank K F ≤ 8 := by
    rw [← AlgHom.natCard_of_splits K F ℂ (fun _ => IsAlgClosed.splits _)]
    exact cF.2
  have le : IntermediateField.adjoin K (Set.range fun p : Fin 3 × Fin 3 => T p.1 p.2) ≤ F :=
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  exact ⟨FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
      (IntermediateField.inclusion le).injective,
    (LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective).trans deg⟩

end

end ThreeContacts
