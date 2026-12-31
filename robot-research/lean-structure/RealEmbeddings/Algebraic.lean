import RealEmbeddings.Embed
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # Finitely many real numbers can be replaced by algebraic ones

`specialise`: finitely many real numbers lie in a ring `A ⊂ ℝ` that has a homomorphism to the real
algebraic numbers.  So every finite set of rays has a placement with the same right angles and
algebraic coordinates (049b, section 5; 049d, sections 2 and 3).  This replaces Tarski's transfer
principle: only the implicit function theorem for one simple root (intermediate values) is used. -/

open scoped InnerProductSpace
open TriangleRules CosineField Polynomial

namespace RealEmbeddings

/-! ### A presentation: algebraically independent numbers and one integral element -/

theorem algebraic_over {u S : Set ℝ} (hu : Maximal (fun x : Set ℝ => AlgebraicIndepOn ℚ id x ∧ x ⊆ S) u) {s : ℝ}
    (hs : s ∈ S) : IsAlgebraic (IntermediateField.adjoin ℚ u) s := by
  have h : IsAlgebraic (Algebra.adjoin ℚ u) s := by
    by_contra ht
    have ins : AlgebraicIndepOn ℚ id (insert s u) := hu.1.1.insert (by rwa [Set.image_id])
    have := hu.2 ⟨ins, Set.insert_subset hs hu.1.2⟩ (Set.subset_insert _ _) (Set.mem_insert s u)
    exact ht (isAlgebraic_algebraMap (⟨s, Algebra.subset_adjoin this⟩ : Algebra.adjoin ℚ u))
  obtain ⟨q, q0, hq⟩ := h
  have le : Algebra.adjoin ℚ u ≤ (IntermediateField.adjoin ℚ u).toSubalgebra :=
    IntermediateField.algebra_adjoin_le_adjoin ℚ u
  let i : Algebra.adjoin ℚ u →+* IntermediateField.adjoin ℚ u := (Subalgebra.inclusion le).toRingHom
  refine ⟨q.map i, (Polynomial.map_ne_zero_iff (Subalgebra.inclusion_injective le)).2 q0, ?_⟩
  rw [aeval_def, eval₂_map]
  exact hq

theorem exists_presentation (S : Finset ℝ) : ∃ (n : Type) (_ : Finite n) (τ : n → ℝ)
    (p : (MvPolynomial n ℚ)[X]) (θ : ℝ) (G : MvPolynomial n ℚ), p.Monic ∧
    (∀ q : (MvPolynomial n ℚ)[X], q.eval₂ (MvPolynomial.aeval τ : MvPolynomial n ℚ →ₐ[ℚ] ℝ).toRingHom θ = 0 ↔ p ∣ q) ∧
    MvPolynomial.aeval τ G ≠ 0 ∧
    ∀ s ∈ S, ∃ q : (MvPolynomial n ℚ)[X],
      MvPolynomial.aeval τ G * s = q.eval₂ (MvPolynomial.aeval τ : MvPolynomial n ℚ →ₐ[ℚ] ℝ).toRingHom θ := by
  classical
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℝ) (S : Set ℝ) (Set.empty_subset _)
    ((algebraicIndependent_empty_iff ℚ ℝ).2 (algebraMap ℚ ℝ).injective)
  have fu : Finite u := (S.finite_toSet.subset hu.1.2).to_subtype
  let B := MvPolynomial u ℚ
  let K := IntermediateField.adjoin ℚ u
  let τ : u → ℝ := (↑)
  let e : B →ₐ[ℚ] ℝ := MvPolynomial.aeval τ
  have ei : Function.Injective e := hu.1.1
  letI : Algebra B ℝ := e.toRingHom.toAlgebra
  let τK : u → K := fun i => ⟨i, IntermediateField.subset_adjoin ℚ u i.2⟩
  letI : Algebra B K := (MvPolynomial.aeval τK : B →ₐ[ℚ] K).toRingHom.toAlgebra
  have tow : ∀ b : B, ((algebraMap B K b : K) : ℝ) = e b := fun b => by
    have : (K.val.comp (MvPolynomial.aeval τK : B →ₐ[ℚ] K)) = e := by ext i; simp [τK, e, τ]
    exact DFunLike.congr_fun this b
  haveI : IsScalarTower B K ℝ := IsScalarTower.of_algebraMap_eq fun b => (tow b).symm
  have eBK : Function.Injective (algebraMap B K) := fun a b h => ei (by rw [← tow, ← tow, h])
  haveI : FaithfulSMul B ℝ := (faithfulSMul_iff_algebraMap_injective B ℝ).2 ei
  haveI : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 eBK
  have frac : ∀ z : K, ∃ x y : B, y ≠ 0 ∧ (z : ℝ) = e x / e y := fun z => by
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_iff ℚ _).1 z.2
    by_cases hs : s = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [h, hs]; simp
    · exact ⟨r, s, hs, h⟩
  haveI : IsFractionRing B K := IsFractionRing.of_field B K fun z => by
    obtain ⟨x, y, -, h⟩ := frac z
    exact ⟨x, y, Subtype.ext (by rw [h, ← tow, ← tow]; rfl)⟩
  -- the primitive element
  let M := IntermediateField.adjoin K (S : Set ℝ)
  haveI : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin fun s hs =>
    (algebraic_over hu hs).isIntegral
  obtain ⟨a, ha⟩ := Field.exists_primitive_element K M
  have aint : IsIntegral K (a : ℝ) := (Algebra.IsIntegral.isIntegral a).map M.val
  have repr : ∀ s ∈ S, ∃ q : K[X], s = aeval (a : ℝ) q := fun s hs => by
    have h1 : (⟨s, IntermediateField.subset_adjoin K _ hs⟩ : M) ∈ IntermediateField.adjoin K {a} := by
      rw [ha]; exact IntermediateField.mem_top
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic a), Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨q, hq⟩ := h1
    refine ⟨q, ?_⟩
    have := congrArg (M.val) hq
    have h2 := Polynomial.aeval_algHom_apply M.val a q
    exact (h2.trans this).symm
  have alg : IsAlgebraic B (a : ℝ) := (IsFractionRing.isAlgebraic_iff B K ℝ).2 aint.isAlgebraic
  obtain ⟨b, b0, hb⟩ := alg.exists_integral_multiple
  set θ : ℝ := b • (a : ℝ) with hθ
  have θe : θ = e b * a := Algebra.smul_def _ _
  have clear : ∀ q : K[X], ∃ g : B, g ≠ 0 ∧ ∃ r : B[X], e g * aeval (a : ℝ) q = r.eval₂ e.toRingHom θ := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q q' h h' =>
      obtain ⟨g, g0, r, hr⟩ := h
      obtain ⟨g', g0', r', hr'⟩ := h'
      refine ⟨g * g', mul_ne_zero g0 g0', C g' * r + C g * r', ?_⟩
      rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, ← hr, ← hr', map_add, map_mul]
      show _ = e g' * _ + e g * _
      ring
    | monomial n c =>
      obtain ⟨x, y, y0, h⟩ := frac c
      refine ⟨y * b ^ n, mul_ne_zero y0 (pow_ne_zero n b0), monomial n x, ?_⟩
      have ey : e y ≠ 0 := (map_ne_zero_iff e ei).2 y0
      rw [eval₂_monomial, aeval_monomial, θe, map_mul, map_pow]
      show _ * ((c : ℝ) * _) = e x * _
      rw [h]; field_simp; ring
  have common : ∀ T : Finset ℝ, T ⊆ S → ∃ G : B, G ≠ 0 ∧ ∀ s ∈ T, ∃ r : B[X], e G * s = r.eval₂ e.toRingHom θ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_ne_zero, by simp⟩
    | insert s T _ ih =>
      intro hT
      obtain ⟨G, G0, hG⟩ := ih ((Finset.subset_insert _ _).trans hT)
      obtain ⟨q, hq⟩ := repr s (hT (Finset.mem_insert_self _ _))
      obtain ⟨g, g0, r, hr⟩ := clear q
      refine ⟨G * g, mul_ne_zero G0 g0, fun t ht => ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · refine ⟨C G * r, ?_⟩
        rw [eval₂_mul, eval₂_C, ← hr, ← hq, map_mul]
        show _ = e G * _
        ring
      · obtain ⟨r', hr'⟩ := hG t ht
        refine ⟨C g * r', ?_⟩
        rw [eval₂_mul, eval₂_C, ← hr', map_mul]
        show _ = e g * _
        ring
  obtain ⟨G, G0, hG⟩ := common S subset_rfl
  exact ⟨u, fu, τ, minpoly B θ, θ, G, minpoly.monic hb, fun q => minpoly.isIntegrallyClosed_dvd_iff hb q,
    (map_ne_zero_iff e ei).2 G0, hG⟩

/-! ### Moving the independent numbers to rational ones -/

/-- A real polynomial takes both signs near a simple root. -/
theorem both_signs (q : ℝ[X]) {θ : ℝ} (h0 : q.eval θ = 0) (h1 : q.derivative.eval θ ≠ 0) :
    (∃ z, q.eval z < 0) ∧ ∃ z, 0 < q.eval z := by
  have d := q.hasDerivAt θ
  constructor
  · by_contra h
    push Not at h
    refine h1 (IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun z => ?_) d)
    rw [h0]; exact h z
  · by_contra h
    push Not at h
    refine h1 (IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun z => ?_) d)
    rw [h0]; exact h z

/-- **Specialisation.**  Finitely many real numbers lie in (the image under `ι` of) a ring `A` that has a
second homomorphism `φ` to `ℝ` whose values are algebraic numbers. -/
theorem specialise (S : Finset ℝ) : ∃ (A : Type) (_ : CommRing A) (ι φ : A →+* ℝ), Function.Injective ι ∧
    (∀ s ∈ S, s ∈ Set.range ι) ∧ ∀ a, IsAlgebraic ℚ (φ a) := by
  obtain ⟨n, _, τ, p, θ, G, mon, ker, G0, hS⟩ := exists_presentation S
  let ev : (n → ℝ) → MvPolynomial n ℚ →+* ℝ := fun t => (MvPolynomial.aeval t : MvPolynomial n ℚ →ₐ[ℚ] ℝ).toRingHom
  have ev_cont : ∀ b : MvPolynomial n ℚ, Continuous fun t => ev t b := fun b => by
    have : (fun t => ev t b) = fun t => MvPolynomial.eval t (b.map (algebraMap ℚ ℝ)) := by
      funext t; exact (MvPolynomial.eval_map _ _ _).symm
    rw [this]; exact MvPolynomial.continuous_eval _
  have rootθ : p.eval₂ (ev τ) θ = 0 := (ker p).2 dvd_rfl
  have pos : 0 < p.natDegree := by
    rcases Nat.eq_zero_or_pos p.natDegree with h | h
    · rw [mon.natDegree_eq_zero.1 h, eval₂_one] at rootθ
      exact absurd rootθ one_ne_zero
    · exact h
  have simple : p.derivative.eval₂ (ev τ) θ ≠ 0 := fun h => by
    have d := (ker _).1 h
    have lt := natDegree_derivative_lt pos.ne'
    have z : derivative p = 0 := by
      by_contra n
      exact mon.not_dvd_of_natDegree_lt n lt d
    have := natDegree_eq_zero_of_derivative_eq_zero z
    omega
  obtain ⟨⟨z1, h1⟩, ⟨z2, h2⟩⟩ := both_signs (p.map (ev τ)) (θ := θ) (by rw [eval_map]; exact rootθ)
    (by rw [derivative_map, eval_map]; exact simple)
  have cont : ∀ z, Continuous fun t => (p.map (ev t)).eval z := fun z => by
    simp only [eval_map, eval₂_eq_sum_range]
    exact continuous_finsetSum _ fun i _ => (ev_cont _).mul continuous_const
  have op : IsOpen {t : n → ℝ | (p.map (ev t)).eval z1 < 0 ∧ 0 < (p.map (ev t)).eval z2 ∧ ev t G ≠ 0} :=
    (isOpen_lt (cont z1) continuous_const).inter ((isOpen_lt continuous_const (cont z2)).inter
      (isOpen_ne_fun (ev_cont G) continuous_const))
  obtain ⟨t, t1, t2, t3⟩ := (DenseRange.piMap fun _ : n => (Rat.denseRange_cast (𝕜 := ℝ))).exists_mem_open op
    ⟨τ, h1, h2, G0⟩
  set t' : n → ℝ := Pi.map (fun _ => ((↑) : ℚ → ℝ)) t
  obtain ⟨θ', hθ'⟩ := mem_range_of_exists_le_of_exists_ge (p.map (ev t')).continuous ⟨z1, t1.le⟩ ⟨z2, t2.le⟩
  have hθ' : (p.map (ev t')).eval θ' = 0 := hθ'
  -- values at rational points are rational
  have rat : ∀ b, ev t' b = ((MvPolynomial.aeval t b : ℚ) : ℝ) := fun b => by
    have : (MvPolynomial.aeval t' : MvPolynomial n ℚ →ₐ[ℚ] ℝ) =
        (Algebra.ofId ℚ ℝ).comp (MvPolynomial.aeval t : MvPolynomial n ℚ →ₐ[ℚ] ℚ) := by ext i; simp [t', Pi.map]
    exact DFunLike.congr_fun this b
  have θalg : IsAlgebraic ℚ θ' := by
    refine ⟨p.map (MvPolynomial.aeval t : MvPolynomial n ℚ →ₐ[ℚ] ℚ).toRingHom, (mon.map _).ne_zero, ?_⟩
    rw [aeval_def, eval₂_map, ← hθ', eval_map]
    congr 1
    ext b
    · simp
    · simp [ev, t', Pi.map]
  let R := AdjoinRoot p
  let ι₀ : R →+* ℝ := AdjoinRoot.lift (ev τ) θ rootθ
  let φ₀ : R →+* ℝ := AdjoinRoot.lift (ev t') θ' (by rw [← eval_map]; exact hθ')
  have ι₀i : Function.Injective ι₀ := (injective_iff_map_eq_zero _).2 fun a ha => by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [AdjoinRoot.lift_mk] at ha
    exact AdjoinRoot.mk_eq_zero.2 ((ker q).1 ha)
  let g : R := AdjoinRoot.of p G
  have g1 : ι₀ g = MvPolynomial.aeval τ G := AdjoinRoot.lift_of _
  have g2 : φ₀ g = ev t' G := AdjoinRoot.lift_of _
  let A := Localization.Away g
  have u1 : IsUnit (ι₀ g) := by rw [g1]; exact isUnit_iff_ne_zero.2 G0
  have u2 : IsUnit (φ₀ g) := by rw [g2]; exact isUnit_iff_ne_zero.2 t3
  have φ₀alg : ∀ a, IsAlgebraic ℚ (φ₀ a) := fun a => by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [AdjoinRoot.lift_mk, eval₂_eq_sum_range]
    have : ∀ i, ev t' (q.coeff i) * θ' ^ i ∈ algebraicClosure ℚ ℝ := fun i =>
      mul_mem (by rw [rat]; exact (algebraicClosure ℚ ℝ).algebraMap_mem _)
        (pow_mem (mem_algebraicClosure_iff.2 θalg) i)
    exact mem_algebraicClosure_iff.1 (sum_mem fun i _ => this i)
  let ι : A →+* ℝ := IsLocalization.Away.lift g u1
  let φ : A →+* ℝ := IsLocalization.Away.lift g u2
  have ιe : ∀ a, ι (algebraMap R A a) = ι₀ a := fun a => IsLocalization.Away.lift_eq g u1 a
  have φe : ∀ a, φ (algebraMap R A a) = φ₀ a := fun a => IsLocalization.Away.lift_eq g u2 a
  -- every element is a quotient
  have quot : ∀ a : A, ∃ (r : R) (k : ℕ), a * algebraMap R A g ^ k = algebraMap R A r := fun a => by
    obtain ⟨⟨r, m⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) a
    obtain ⟨k, hk⟩ := m.2
    refine ⟨r, k, ?_⟩
    have hk' : (m : R) = g ^ k := hk.symm
    rw [← map_pow, ← hk']; exact h
  have gu : IsUnit (algebraMap R A g) := IsLocalization.Away.algebraMap_isUnit g
  refine ⟨A, inferInstance, ι, φ, (injective_iff_map_eq_zero _).2 fun a ha => ?_, fun s hs => ?_, fun a => ?_⟩
  · obtain ⟨r, k, h⟩ := quot a
    have := congrArg ι h
    rw [map_mul, ha, zero_mul, ιe] at this
    have r0 : r = 0 := ι₀i (by rw [← this, map_zero])
    rw [r0, map_zero] at h
    exact (gu.pow k).mul_left_eq_zero.1 h
  · obtain ⟨q, hq⟩ := hS s hs
    obtain ⟨v, hv⟩ := gu.exists_right_inv
    refine ⟨algebraMap R A (AdjoinRoot.mk p q) * v, ?_⟩
    have e1 : ι (algebraMap R A g) * ι v = 1 := by rw [← map_mul, hv, map_one]
    rw [map_mul, ιe, AdjoinRoot.lift_mk]
    rw [ιe, g1] at e1
    have : eval₂ (ev τ) θ q = MvPolynomial.aeval τ G * s := hq.symm
    rw [this]; linear_combination s * e1
  · obtain ⟨r, k, h⟩ := quot a
    have := congrArg φ h
    rw [map_mul, map_pow, φe, φe] at this
    have n0 : φ₀ g ^ k ≠ 0 := pow_ne_zero k u2.ne_zero
    rw [eq_div_of_mul_eq n0 this]
    exact mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (φ₀alg r))
      (pow_mem (mem_algebraicClosure_iff.2 (φ₀alg g)) k))

/-! ### Placements with algebraic coordinates -/

/-- **Every finite set of rays has a placement with exactly the same right angles and with algebraic
coordinates.**  No colouring is involved. -/
theorem algebraic_placement {V : Type} [Finite V] {x : V → E} (h0 : ∀ v, x v ≠ 0)
    (hp : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) :
    ∃ x' : V → E, SameGraph x x' ∧ ∀ v i, IsAlgebraic ℚ (x' v i) := by
  classical
  have := Fintype.ofFinite V
  let cr : V → V → Fin 3 → Fin 3 → ℝ := fun v w i j => x v i * x w j - x v j * x w i
  let S : Finset ℝ := (Finset.univ.image fun q : V × Fin 3 => x q.1 q.2) ∪
    (Finset.univ.image fun q : V × V => (⟪x q.1, x q.2⟫_ℝ)⁻¹) ∪
    Finset.univ.image fun q : (V × V) × (Fin 3 × Fin 3) => (cr q.1.1 q.1.2 q.2.1 q.2.2)⁻¹
  obtain ⟨A, _, ι, φ, hι, hS, alg⟩ := specialise S
  have s1 : ∀ v i, ∃ a, ι a = x v i := fun v i => hS _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.2 ⟨(v, i), Finset.mem_univ _, rfl⟩)))
  have s2 : ∀ v w, ∃ a, ι a = (⟪x v, x w⟫_ℝ)⁻¹ := fun v w => hS _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(v, w), Finset.mem_univ _, rfl⟩)))
  have s3 : ∀ v w i j, ∃ a, ι a = (cr v w i j)⁻¹ := fun v w i j => hS _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨((v, w), (i, j)), Finset.mem_univ _, rfl⟩))
  choose y hy using s1
  -- a number and its image vanish together if the inverse is in the ring
  have key : ∀ (a b : A), ι b = (ι a)⁻¹ → (φ a = 0 ↔ ι a = 0) := fun a b hb => by
    constructor
    · intro h
      by_contra n
      have : a * b = 1 := hι (by rw [map_mul, hb, mul_inv_cancel₀ n, map_one])
      have := congrArg φ this
      rw [map_mul, h, zero_mul, map_one] at this
      exact zero_ne_one this
    · intro h
      rw [(map_eq_zero_iff ι hι).1 h, map_zero]
  let x' : V → E := fun v => Fields.toE fun i => φ (y v i)
  have xi : ∀ v i, x' v i = φ (y v i) := fun v i => rfl
  have orth : ∀ v w, ⟪x' v, x' w⟫_ℝ = 0 ↔ ⟪x v, x w⟫_ℝ = 0 := fun v w => by
    have e1 : ⟪x v, x w⟫_ℝ = ι (∑ i, y v i * y w i) := by
      rw [PiLp.inner_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, hy, hy]; simp [mul_comm]
    have e2 : ⟪x' v, x' w⟫_ℝ = φ (∑ i, y v i * y w i) := by
      rw [CriticalFields.inner_toE', map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul φ _ _).symm
    obtain ⟨b, hb⟩ := s2 v w
    rw [e1, e2]; exact key _ b (by rw [hb, e1])
  refine ⟨x', ⟨fun v h => ?_, fun v w hvw r h => ?_, orth⟩, fun v i => by rw [xi]; exact alg _⟩
  · have := (orth v v).1 (by rw [h, inner_zero_left])
    exact h0 v (inner_self_eq_zero.1 this)
  · -- all minors vanish
    have m : ∀ i j, cr v w i j = 0 := fun i j => by
      obtain ⟨b, hb⟩ := s3 v w i j
      have e1 : cr v w i j = ι (y v i * y w j - y v j * y w i) := by
        rw [map_sub, map_mul, map_mul, hy, hy, hy, hy]
      rw [e1]
      refine (key _ b (by rw [hb, e1])).1 ?_
      have := congrArg (fun q : E => q i) h
      have h2 := congrArg (fun q : E => q j) h
      simp only [PiLp.smul_apply, smul_eq_mul, xi] at this h2
      rw [map_sub, map_mul, map_mul, this, h2]; ring
    obtain ⟨k, hk⟩ : ∃ k, x v k ≠ 0 := by
      by_contra n; push Not at n; exact h0 v (by ext i; exact n i)
    refine hp v w hvw (x w k / x v k) ?_
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hk]
    have := m k j
    simp only [cr] at this
    linear_combination this

end RealEmbeddings
