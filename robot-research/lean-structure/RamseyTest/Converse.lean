import RamseyTest.Systems

/-! # Section 4: algebraic coordinates give the tensor criterion -/

open scoped InnerProductSpace TensorProduct
open TriangleRules ThreeSquares OneFailure

namespace RamseyTest

/-! ### The idempotent `e` and the matrix `P = e diag(−1,1,1,1)` -/

/-- **The matrix of the text**: unit vectors with coordinates in a number field satisfy the tensor criterion.  The element `e` with `m(e) = 1` and `(a ⊗ 1) e = (1 ⊗ a) e` is the one of a
separable extension. -/
theorem tensor_of_algebraic {s d : ℕ} (a : Fin s → EuclideanSpace ℝ (Fin d)) (alg : ∀ i k, IsAlgebraic ℚ (a i k)) (unit : ∀ i, ∑ k, a i k ^ 2 = 1) : TensorCriterion a := by
  classical
  haveI : FiniteDimensional ℚ (coordField a) := by
    unfold coordField
    haveI : Finite (Set.range fun q : Fin s × Fin d => a q.1 q.2) := Set.finite_range _
    exact IntermediateField.finiteDimensional_adjoin fun r hr => by
      obtain ⟨q, rfl⟩ := hr; exact (alg q.1 q.2).isIntegral
  haveI : Algebra.FormallyUnramified ℚ (coordField a) := .of_isSeparable ℚ (coordField a)
  let e : coordField a ⊗[ℚ] coordField a := Algebra.FormallyUnramified.elem ℚ (coordField a)
  have e1 : Algebra.TensorProduct.lmul' ℚ (S := coordField a) e = 1 := Algebra.FormallyUnramified.lmul_elem
  have e2 : ∀ r : coordField a, (r ⊗ₜ[ℚ] (1 : coordField a)) * e = ((1 : coordField a) ⊗ₜ[ℚ] r) * e := fun r => by
    have := Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem (R := ℚ) (S := coordField a) r
    rw [sub_mul] at this
    exact (sub_eq_zero.1 this).symm
  let g : Option (Fin d) → coordField a := fun α => α.elim (-1) fun _ => 1
  refine ⟨Matrix.diagonal fun α => ((1 : coordField a) ⊗ₜ[ℚ] g α) * e, fun i => ?_, fun k l => ?_⟩
  · have h1 : ∀ α, ∑ β, (extended a i α ⊗ₜ[ℚ] (1 : coordField a)) * Matrix.diagonal (fun α => ((1 : coordField a) ⊗ₜ[ℚ] g α) * e) α β * ((1 : coordField a) ⊗ₜ[ℚ] extended a i β) =
        ((1 : coordField a) ⊗ₜ[ℚ] (g α * (extended a i α * extended a i α))) * e := fun α => by
      rw [Finset.sum_eq_single α (fun β _ hb => by rw [Matrix.diagonal_apply_ne _ hb.symm, mul_zero, zero_mul]) (by simp), Matrix.diagonal_apply_eq]
      have h2 : ((1 : coordField a) ⊗ₜ[ℚ] (g α * (extended a i α * extended a i α)) : coordField a ⊗[ℚ] coordField a) =
          ((1 : coordField a) ⊗ₜ[ℚ] g α) * (((1 : coordField a) ⊗ₜ[ℚ] extended a i α) * ((1 : coordField a) ⊗ₜ[ℚ] extended a i α)) := by
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [h2]
      have := e2 (extended a i α)
      linear_combination ((1 : coordField a) ⊗ₜ[ℚ] g α) * ((1 : coordField a) ⊗ₜ[ℚ] extended a i α) * this
    simp only [h1, ← Finset.sum_mul, ← TensorProduct.tmul_sum]
    have z : ∑ α, g α * (extended a i α * extended a i α) = 0 := by
      have u : ∑ k : Fin d, extended a i (some k) * extended a i (some k) = 1 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        exact (Finset.sum_congr rfl fun k _ => (pow_two (a i k)).symm).trans (unit i)
      rw [Fintype.sum_option]
      change (-1 : coordField a) * (1 * 1) + ∑ k : Fin d, (1 : coordField a) * (extended a i (some k) * extended a i (some k)) = 0
      simp only [one_mul]; rw [u]; ring
    rw [z, TensorProduct.tmul_zero, zero_mul]
  · by_cases kl : k = l
    · subst kl
      rw [Matrix.diagonal_apply_eq, map_mul, e1, ite_eq_left rfl, mul_one]
      change Algebra.TensorProduct.lmul' ℚ (S := coordField a) ((1 : coordField a) ⊗ₜ[ℚ] (1 : coordField a)) = 1
      simp
    · rw [Matrix.diagonal_apply_ne _ (by simpa using kl), map_zero, ite_eq_right kl]

/-! ### From a set of points in space to coordinates in one of its frames -/

theorem ramsey_subset {d : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin d))} (h : Q ⊆ P) (hP : RamseySet P) : RamseySet Q := fun r hr => by
  obtain ⟨m, hm, k⟩ := hP r hr
  refine ⟨m, hm, fun c => ?_⟩
  obtain ⟨b, hb, l, hl⟩ := k c
  exact ⟨fun q => b ⟨q, h q.2⟩, fun i j => hb _ _, l, fun i => hl _⟩

/-- **Algebraic ⇒ Ramsey** (hypothesis: the outside theorem), for a finite set of unit vectors that contains the six vectors of a frame, with algebraic coordinates in this frame. -/
theorem ramsey_of_algebraic (hout : RamseyClassification) {P : Set E} (fin : P.Finite) (unit : ∀ p ∈ P, ‖p‖ = 1) (neg : ∀ p ∈ P, -p ∈ P) {x y z : E} (fr : Frame x y z)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (alg : ∀ p ∈ P, IsAlgebraic ℚ ⟪x, p⟫_ℝ ∧ IsAlgebraic ℚ ⟪y, p⟫_ℝ ∧ IsAlgebraic ℚ ⟪z, p⟫_ℝ) : RamseySet P := by
  classical
  haveI : Fintype P := fin.fintype
  let φ : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let co : E → E := fun p => !₂[⟪x, p⟫_ℝ, ⟪y, p⟫_ℝ, ⟪z, p⟫_ℝ]
  have ci : ∀ p q, ⟪co p, co q⟫_ℝ = ⟪p, q⟫_ℝ := fun p q => by rw [fr.inner p q, inner_eq]; simp [co]
  have cs : ∀ p q, co p - co q = co (p - q) := fun p q => by ext i; fin_cases i <;> simp [co, inner_sub_right]
  have cn : ∀ p, ‖co p‖ = ‖p‖ := fun p => by
    have := ci p p
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have cd : ∀ p q, dist (co p) (co q) = dist p q := fun p q => by rw [dist_eq_norm, dist_eq_norm, cs, cn]
  let a : Fin (Fintype.card P) → E := fun i => co (φ i)
  have ra : ∀ p ∈ P, co p ∈ Set.range a := fun p hp => ⟨φ.symm ⟨p, hp⟩, by simp [a]⟩
  have inj : Function.Injective a := fun i j h => φ.injective (Subtype.ext (dist_eq_zero.1 (by rw [← cd]; exact dist_eq_zero.2 h)))
  have two : 2 ≤ Fintype.card P := by
    have n : (⟨x, hx⟩ : P) ≠ ⟨y, hy⟩ := fun e => by
      have e : x = y := congrArg Subtype.val e
      have := fr.orth.1; rw [← e, fr.unit.1] at this; exact one_ne_zero this
    exact Fintype.one_lt_card_iff.2 ⟨_, _, n⟩
  have span : affineSpan ℝ (Set.range a) = ⊤ := by
    have ne : (Set.range a).Nonempty := ⟨_, ra x hx⟩
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 ne), direction_affineSpan, eq_top_iff]
    have m : ∀ p ∈ P, co p ∈ vectorSpan ℝ (Set.range a) := fun p hp => by
      have k := vsub_mem_vectorSpan ℝ (ra p hp) (ra _ (neg p hp))
      rw [vsub_eq_sub, cs, sub_neg_eq_add, ← two_smul ℝ p] at k
      have : co p = (1 / 2 : ℝ) • co ((2 : ℝ) • p) := by ext i; fin_cases i <;> simp [co, real_inner_smul_right]
      rw [this]; exact Submodule.smul_mem _ _ k
    obtain ⟨u1, u2, u3⟩ := fr.unit
    obtain ⟨o1, o2, o3⟩ := fr.orth
    intro p _
    have : p = p 0 • co x + p 1 • co y + p 2 • co z := by
      ext i; fin_cases i <;> simp [co, u1, u2, u3, o1, o2, o3, real_inner_comm y x, real_inner_comm z x, real_inner_comm z y] <;> simp_all [real_inner_comm]
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (m x hx)) (Submodule.smul_mem _ _ (m y hy))) (Submodule.smul_mem _ _ (m z hz))
  have R : Ramsey a := (hout _ 3 a two (by norm_num) inj span).2 (tensor_of_algebraic a (fun i k => by
      obtain ⟨h1, h2, h3⟩ := alg _ (φ i).2
      fin_cases k
      exacts [h1, h2, h3]) fun i => by
      have := cn (φ i)
      rw [unit _ (φ i).2] at this
      have := unit_inner this
      rw [inner_eq] at this
      rw [Fin.sum_univ_three]; change co _ 0 ^ 2 + co _ 1 ^ 2 + co _ 2 ^ 2 = 1; linarith)
  intro r hr
  obtain ⟨m, hm, k⟩ := R r hr
  refine ⟨m, hm, fun c => ?_⟩
  obtain ⟨b, hb, l, hl⟩ := k c
  exact ⟨fun p => b (φ.symm p), fun i j => by rw [hb]; change dist (co _) (co _) = _; rw [cd, Equiv.apply_symm_apply, Equiv.apply_symm_apply], l, fun i => hl _⟩

/-! ### Algebraic squared cosines -/

theorem algebraic_of_sq {r : ℝ} (h : IsAlgebraic ℚ (r ^ 2)) : IsAlgebraic ℚ r := h.of_pow two_pos

variable {V : Type} {x : V → E}

theorem cosSq_unit (unit : ∀ v, ‖x v‖ = 1) (v w : V) : CosineField.cosSq (x v) (x w) = ⟪x v, x w⟫_ℝ ^ 2 := by rw [CosineField.cosSq, unit, unit]; norm_num

/-- `F` is algebraic if and only if the inner products of the unit vectors are. -/
theorem algebraic_iff (unit : ∀ v, ‖x v‖ = 1) : (∀ c ∈ CosineField.cosField x, IsAlgebraic ℚ c) ↔ ∀ v w, IsAlgebraic ℚ ⟪x v, x w⟫_ℝ := by
  constructor
  · intro h v w
    exact algebraic_of_sq (by rw [← cosSq_unit unit]; exact h _ (CosineField.cosSq_mem x v w))
  · intro h c hc
    have le : CosineField.cosField x ≤ (algebraicClosure ℚ ℝ).toSubfield := Subfield.closure_le.2 (by
      rintro _ ⟨v, w, rfl⟩
      rw [cosSq_unit unit]
      exact mem_algebraicClosure_iff.2 ((h v w).pow 2))
    exact mem_algebraicClosure_iff.1 (le hc)

theorem algebraic_cr {p q r : E} (h1 : IsAlgebraic ℚ ⟪p, p⟫_ℝ) (h2 : IsAlgebraic ℚ ⟪q, q⟫_ℝ) (h3 : IsAlgebraic ℚ ⟪r, r⟫_ℝ) (h4 : IsAlgebraic ℚ ⟪p, q⟫_ℝ)
    (h5 : IsAlgebraic ℚ ⟪p, r⟫_ℝ) (h6 : IsAlgebraic ℚ ⟪q, r⟫_ℝ) : IsAlgebraic ℚ ⟪r, cr p q⟫_ℝ := by
  refine algebraic_of_sq ?_
  have e : ⟪r, cr p q⟫_ℝ ^ 2 = ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ * ⟪r, r⟫_ℝ + (⟪p, q⟫_ℝ * ⟪p, r⟫_ℝ * ⟪q, r⟫_ℝ + ⟪p, q⟫_ℝ * ⟪p, r⟫_ℝ * ⟪q, r⟫_ℝ) - ⟪p, p⟫_ℝ * ⟪q, r⟫_ℝ ^ 2 - ⟪q, q⟫_ℝ * ⟪p, r⟫_ℝ ^ 2 -
      ⟪r, r⟫_ℝ * ⟪p, q⟫_ℝ ^ 2 := by simp only [inner_eq]; simp [cr]; ring
  rw [e]
  have t := (h4.mul h5).mul h6
  exact ((((h1.mul h2).mul h3).add (t.add t)).sub (h1.mul (h6.pow 2))).sub (h2.mul (h5.pow 2)) |>.sub (h3.mul (h4.pow 2))

theorem algebraic_root : IsAlgebraic ℚ (√2)⁻¹ := by
  refine algebraic_of_sq ?_
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have : (2 : ℝ)⁻¹ = algebraMap ℚ ℝ 2⁻¹ := by simp
  rw [this]; exact isAlgebraic_algebraMap _

end RamseyTest
