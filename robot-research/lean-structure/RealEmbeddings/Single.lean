import RealEmbeddings.Algebraic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Norm.Transitivity

/-! # One generator (049d, end of section 1 and section 2) -/

open scoped InnerProductSpace
open TriangleRules CosineField Polynomial IntermediateField

namespace RealEmbeddings

/-! ### Extending embeddings; no geometry -/

section Abstract
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem normal_sqrt' {s : K} {a : F} (hs : s ^ 2 = algebraMap F K a) : Normal F (adjoin F {s}) :=
  LocalAngles.normal_sqrt hs

/-- `K = F(s,t)` with `s²`, `t²` in `F`, and `σ : F → L` takes both squares to squares: `σ` has
exactly `[K:F]` extensions to `K`. -/
theorem card_extensions [CharZero F] {L : Type*} [Field L] (σ : F →+* L) {s t : K} {a b : F}
    (hs : s ^ 2 = algebraMap F K a) (ht : t ^ 2 = algebraMap F K b) (hK : adjoin F {s, t} = ⊤)
    {c d : L} (hc : c ^ 2 = σ a) (hd : d ^ 2 = σ b) :
    Nat.card {τ : K →+* L // τ.comp (algebraMap F K) = σ} = Module.finrank F K := by
  letI := σ.toAlgebra
  have is : ∀ {s : K} {a : F}, s ^ 2 = algebraMap F K a → IsIntegral F s := fun {s a} h =>
    ⟨X ^ 2 - C a, monic_X_pow_sub_C a two_ne_zero, by simp [h]⟩
  have sp : ∀ {s : K} {a : F} {c : L}, s ^ 2 = algebraMap F K a → c ^ 2 = σ a →
      ((minpoly F s).map (algebraMap F L)).Splits := fun {s a c} h h' => by
    have dv : minpoly F s ∣ X ^ 2 - C a := minpoly.dvd F s (by simp [h])
    have fac : (X ^ 2 - C a).map (algebraMap F L) = (X - C c) * (X - C (-c)) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, show algebraMap F L a = c ^ 2 from h'.symm,
        C_pow, C_neg]; ring
    refine Splits.of_dvd ?_ ?_ (Polynomial.map_dvd _ dv)
    · rw [fac]; exact (Splits.X_sub_C c).mul (Splits.X_sub_C (-c))
    · rw [fac]; exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hS : ∀ z ∈ ({s, t} : Set K), IsIntegral F z ∧ ((minpoly F z).map (algebraMap F L)).Splits := by
    rintro z (rfl | rfl)
    · exact ⟨is hs, sp hs hc⟩
    · exact ⟨is ht, sp ht hd⟩
  obtain ⟨φ⟩ := nonempty_algHom_of_adjoin_splits hS hK
  haveI : FiniteDimensional F K := by
    haveI : FiniteDimensional F (adjoin F ({s, t} : Set K)) := finiteDimensional_adjoin fun z hz => (hS z hz).1
    rw [hK] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  haveI : Normal F K := by
    have n : ∀ z : ({s, t} : Set K), Normal F (adjoin F {(z : K)}) := by
      rintro ⟨z, rfl | rfl⟩
      · exact normal_sqrt' hs
      · exact normal_sqrt' ht
    have e : (⊤ : IntermediateField F K) = ⨆ z : ({s, t} : Set K), adjoin F {(z : K)} := by
      rw [← hK, ← biSup_adjoin_simple, ← iSup_subtype'']
    haveI : Normal F (⊤ : IntermediateField F K) := by rw [e]; exact normal_iSup F K _
    exact Normal.of_algEquiv (topEquiv (F := F) (E := K))
  have all : ∀ z : K, ((minpoly F z).map (algebraMap F L)).Splits := fun z => by
    have h1 := (Normal.splits ‹_› z).map (φ : K →+* L)
    rwa [Polynomial.map_map, show (φ : K →+* L).comp (algebraMap F K) = algebraMap F L from φ.comp_algebraMap] at h1
  rw [← AlgHom.natCard_of_splits F K L all]
  refine Nat.card_congr ⟨fun τ => ⟨τ.1, fun r => RingHom.congr_fun τ.2 r⟩, fun τ => ⟨τ.toRingHom, τ.comp_algebraMap⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- A real polynomial of odd degree has a real root. -/
theorem odd_root {q : ℝ[X]} (h : Odd q.natDegree) : ∃ r, q.eval r = 0 := by
  -- one of two polynomials tends to infinity on each side
  have up : ∀ q : ℝ[X], 0 < q.natDegree → 0 ≤ q.leadingCoeff → ∃ z, 0 ≤ q.eval z := fun q hq hl => by
    have := tendsto_atTop_of_leadingCoeff_nonneg q (natDegree_pos_iff_degree_pos.1 hq) hl
    exact (this.eventually_ge_atTop 0).exists
  have pos : 0 < q.natDegree := h.pos
  have refl : ∀ z, (q.comp (-X)).eval z = q.eval (-z) := fun z => by simp
  have dr : (q.comp (-X)).natDegree = q.natDegree := by rw [natDegree_comp]; simp
  have lr : (q.comp (-X)).leadingCoeff = -q.leadingCoeff := by
    rw [leadingCoeff_comp (by simp)]; simp [h.neg_one_pow]
  have both : (∃ z, q.eval z ≤ 0) ∧ ∃ z, 0 ≤ q.eval z := by
    rcases le_total 0 q.leadingCoeff with hl | hl
    · obtain ⟨z, hz⟩ := up q pos hl
      obtain ⟨w, hw⟩ := up (-q.comp (-X)) (by rwa [natDegree_neg, dr]) (by rw [leadingCoeff_neg, lr, neg_neg]; exact hl)
      rw [eval_neg, refl] at hw
      exact ⟨⟨-w, by linarith⟩, z, hz⟩
    · obtain ⟨z, hz⟩ := up (-q) (by rwa [natDegree_neg]) (by rw [leadingCoeff_neg]; linarith)
      obtain ⟨w, hw⟩ := up (q.comp (-X)) (by rwa [dr]) (by rw [lr]; linarith)
      rw [eval_neg] at hz; rw [refl] at hw
      exact ⟨⟨z, by linarith⟩, -w, hw⟩
  obtain ⟨⟨a, ha⟩, b, hb⟩ := both
  exact mem_range_of_exists_le_of_exists_ge q.continuous ⟨a, ha⟩ ⟨b, hb⟩

/-- **A real embedding extends across an extension of odd degree.** -/
theorem extends_of_odd [CharZero F] (h : Odd (Module.finrank F K)) (σ : F →+* ℝ) :
    ∃ τ : K →+* ℝ, τ.comp (algebraMap F K) = σ := by
  haveI : FiniteDimensional F K := Module.finite_of_finrank_pos h.pos
  obtain ⟨a, ha⟩ := Field.exists_primitive_element F K
  have ai : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  have deg : (minpoly F a).natDegree = Module.finrank F K := (Field.primitive_element_iff_minpoly_natDegree_eq F a).1 ha
  letI := σ.toAlgebra
  obtain ⟨r, hr⟩ := odd_root (q := (minpoly F a).map (algebraMap F ℝ)) (by rwa [natDegree_map, deg])
  let φ := (algHomAdjoinIntegralEquiv F ai (K := ℝ)).symm ⟨r, by
    rw [mem_aroots]; exact ⟨minpoly.ne_zero ai, by rw [aeval_def, ← eval_map]; exact hr⟩⟩
  let ψ : K →ₐ[F] ℝ := φ.comp ((equivOfEq ha).trans topEquiv).symm.toAlgHom
  exact ⟨ψ.toRingHom, ψ.comp_algebraMap⟩

end Abstract

theorem trans_hom {k L : Type*} [Field k] [Field L] [Algebra k L] {c r : L} (hc : Transcendental k c)
    (hr : Transcendental k r) : ∃ φ : k⟮c⟯ →ₐ[k] L, φ (AdjoinSimple.gen k c) = r := by
  refine ⟨k⟮r⟯.val.comp ((RatFunc.algEquivOfTranscendental c hc).symm.trans
    (RatFunc.algEquivOfTranscendental r hr)).toAlgHom, ?_⟩
  show (((RatFunc.algEquivOfTranscendental r hr) ((RatFunc.algEquivOfTranscendental c hc).symm (AdjoinSimple.gen k c)) :
    k⟮r⟯) : L) = r
  rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]

theorem relfinrank_incl {F K : Subfield ℝ} (h : F ≤ K) :
    letI : Algebra F K := (Subfield.inclusion h).toAlgebra
    F.relfinrank K = Module.finrank F K := by
  letI : Algebra F K := (Subfield.inclusion h).toAlgebra
  rw [Subfield.relfinrank_eq_finrank_of_le h]
  let e : Subfield.extendScalars h ≃ₗ[F] K :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.finrank_eq

/-- A number and a conjugate of it. -/
theorem embed_conj {c r : ℝ} (hc : IsAlgebraic ℚ c) (hr : aeval r (minpoly ℚ c) = 0) :
    ∃ τ : Subfield.closure ({c} : Set ℝ) →+* ℝ, τ ⟨c, Subfield.subset_closure rfl⟩ = r := by
  have le : Subfield.closure ({c} : Set ℝ) ≤ ℚ⟮c⟯.toSubfield :=
    Subfield.closure_le.2 (Set.singleton_subset_iff.2 (mem_adjoin_simple_self ℚ c))
  let φ := (algHomAdjoinIntegralEquiv ℚ hc.isIntegral (K := ℝ)).symm ⟨r, by
    rw [mem_aroots]; exact ⟨minpoly.ne_zero hc.isIntegral, hr⟩⟩
  refine ⟨φ.toRingHom.comp (Subfield.inclusion le), ?_⟩
  exact algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hc.isIntegral _

/-- Two transcendental numbers. -/
theorem embed_trans {c r : ℝ} (hc : Transcendental ℚ c) (hr : Transcendental ℚ r) :
    ∃ τ : Subfield.closure ({c} : Set ℝ) →+* ℝ, τ ⟨c, Subfield.subset_closure rfl⟩ = r := by
  have le : Subfield.closure ({c} : Set ℝ) ≤ ℚ⟮c⟯.toSubfield :=
    Subfield.closure_le.2 (Set.singleton_subset_iff.2 (mem_adjoin_simple_self ℚ c))
  obtain ⟨φ, hφ⟩ := trans_hom hc hr
  exact ⟨φ.toRingHom.comp (Subfield.inclusion le), hφ⟩

/-! ### Systems -/

variable {V : Type} {x : V → E}

theorem card_ext_subfield {F K : Subfield ℝ} (hFK : F ≤ K) (σ : F →+* ℝ) {s t : ℝ} (eK : K = adjoinTwo F s t)
    {a b : F} (hs : s ^ 2 = a) (ht : t ^ 2 = b) (ha : 0 ≤ σ a) (hb : 0 ≤ σ b) :
    Nat.card {τ : K →+* ℝ // τ.comp (Subfield.inclusion hFK) = σ} = F.relfinrank K := by
  letI : Algebra F K := (Subfield.inclusion hFK).toAlgebra
  have sK : s ∈ K := by rw [eK]; exact Subfield.subset_closure (Or.inr (Or.inl rfl))
  have tK : t ∈ K := by rw [eK]; exact Subfield.subset_closure (Or.inr (Or.inr rfl))
  have top : adjoin F ({⟨s, sK⟩, ⟨t, tK⟩} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have le : K ≤ (adjoin F ({⟨s, sK⟩, ⟨t, tK⟩} : Set K)).toSubfield.map K.subtype := by
      refine eK.le.trans (Subfield.closure_le.2 ?_)
      rintro r (hr | rfl | hr)
      · exact ⟨algebraMap F K ⟨r, hr⟩, (adjoin F _).algebraMap_mem _, rfl⟩
      · exact ⟨⟨_, sK⟩, subset_adjoin F _ (Or.inl rfl), rfl⟩
      · exact ⟨⟨t, tK⟩, subset_adjoin F _ (Or.inr rfl), (Set.mem_singleton_iff.1 hr).symm⟩
    obtain ⟨w, hw, e⟩ := le z.2
    rwa [← show w = z from Subtype.ext e]
  have := card_extensions σ (s := (⟨s, sK⟩ : K)) (t := (⟨t, tK⟩ : K)) (Subtype.ext hs) (Subtype.ext ht) top
    (Real.sq_sqrt ha) (Real.sq_sqrt hb)
  rw [relfinrank_incl hFK]
  exact this

/-- **Every real embedding of `F` has exactly `[K:F]` real extensions to the coordinate field `K`** of
a base of `x`. -/
theorem card_real_extensions (hx : IsKS x) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) (σ : cosField x →+* ℝ) :
    Nat.card {τ : coordField x (x ∘ b) →+* ℝ // τ.comp (Subfield.inclusion (cosField_le hx.ne_zero hb)) = σ} =
      (cosField x).relfinrank (coordField x (x ∘ b)) := by
  obtain ⟨u, hu⟩ := exists_interior hx hb
  have pos := diag_pos hx hb hu σ
  have p : ∀ i, 0 ≤ σ (cosF x u (b i) / cosF x u (b 2)) := fun i => by
    rw [map_div₀]; exact (div_pos (pos i) (pos 2)).le
  exact card_ext_subfield _ σ (coordField_eq hx hb hu) (a := cosF x u (b 0) / cosF x u (b 2))
    (b := cosF x u (b 1) / cosF x u (b 2)) (ratio_sq (hx.ne_zero u) 0 2) (ratio_sq (hx.ne_zero u) 1 2) (p 0) (p 1)

/-- **A single squared cosine that generates `F` is algebraic, with every real conjugate in `[0,1]`.** -/
theorem single_generator (hx : IsKS x) {v w : V} (h : cosField x = Subfield.closure {cosSq (x v) (x w)}) :
    IsAlgebraic ℚ (cosSq (x v) (x w)) ∧
      ∀ r : ℝ, aeval r (minpoly ℚ (cosSq (x v) (x w))) = 0 → 0 ≤ r ∧ r ≤ 1 := by
  set c := cosSq (x v) (x w)
  have bd : ∀ r : ℝ, (∃ τ : Subfield.closure ({c} : Set ℝ) →+* ℝ, τ ⟨c, Subfield.subset_closure rfl⟩ = r) →
      0 ≤ r ∧ r ≤ 1 := by
    rintro r ⟨τ, rfl⟩
    have := image_bounds hx (τ.comp (Subfield.inclusion h.le)) v w
    exact ⟨this.1, this.2.1⟩
  have alg : IsAlgebraic ℚ c := by
    by_contra tc
    have tn : Transcendental ℚ (-c) := fun h => tc (by simpa using h.neg)
    have h1 := bd _ (embed_trans tc tn)
    have h2 := image_bounds hx (cosField x).subtype v w
    have h3 : 0 ≤ c := h2.1
    have : c = 0 := by linarith [h1.1]
    exact tc (by rw [this]; exact isAlgebraic_zero)
  exact ⟨alg, fun r hr => bd r (embed_conj alg hr)⟩

/-- **If a measured squared cosine has a real conjugate outside `[0,1]`, then `[F : ℚ(c)]` is even**
(or infinite: then `relfinrank` is 0). -/
theorem even_of_conjugate_outside (hx : IsKS x) {v w : V} (hc : IsAlgebraic ℚ (cosSq (x v) (x w))) {r : ℝ}
    (hr : aeval r (minpoly ℚ (cosSq (x v) (x w))) = 0) (out : r < 0 ∨ 1 < r) :
    Even ((Subfield.closure {cosSq (x v) (x w)}).relfinrank (cosField x)) := by
  by_contra odd
  rw [Nat.not_even_iff_odd] at odd
  have le : Subfield.closure {cosSq (x v) (x w)} ≤ cosField x :=
    Subfield.closure_le.2 (Set.singleton_subset_iff.2 (cosSq_mem x v w))
  obtain ⟨τ, hτ⟩ := embed_conj hc hr
  letI : Algebra (Subfield.closure {cosSq (x v) (x w)}) (cosField x) := (Subfield.inclusion le).toAlgebra
  rw [relfinrank_incl le] at odd
  obtain ⟨σ, hσ⟩ := extends_of_odd odd τ
  have e : σ (cosF x v w) = r := by
    rw [← hτ, ← hσ]; rfl
  have := image_bounds hx σ v w
  rw [e] at this
  rcases out with o | o <;> linarith [this.1, this.2.1]

/-- **Totally real `F`: every squared cosine other than 0 and 1 has norm strictly between 0 and 1** and is
not an algebraic integer. -/
theorem totally_real_norm (hx : IsKS x) [NumberField (cosField x)] [NumberField.IsTotallyReal (cosField x)]
    {v w : V} (hvw : v ≠ w) (ho : ⟪x v, x w⟫_ℝ ≠ 0) :
    0 < Algebra.norm ℚ (cosF x v w) ∧ Algebra.norm ℚ (cosF x v w) < 1 ∧ ¬IsIntegral ℤ (cosF x v w) := by
  set c := cosF x v w
  have re : ∀ φ : cosField x →ₐ[ℚ] ℂ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ φ c = r := fun φ => by
    have hr : NumberField.ComplexEmbedding.IsReal (φ : cosField x →+* ℂ) :=
      NumberField.IsTotallyReal.complexEmbedding_isReal _
    have b := image_bounds hx hr.embedding v w
    exact ⟨_, b.2.2.1 ho, b.2.2.2 hvw, (NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hr c).symm⟩
  choose f f0 f1 hf using re
  have e : ((Algebra.norm ℚ c : ℚ) : ℝ) = ∏ φ : cosField x →ₐ[ℚ] ℂ, f φ := by
    have := Algebra.norm_eq_prod_embeddings ℚ ℂ c
    simp only [hf] at this
    rw [eq_ratCast] at this
    exact_mod_cast this
  have p0 : 0 < ((Algebra.norm ℚ c : ℚ) : ℝ) := by rw [e]; exact Finset.prod_pos fun φ _ => f0 φ
  have ne : (Finset.univ : Finset (cosField x →ₐ[ℚ] ℂ)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.1 (by rw [AlgHom.card]; exact Module.finrank_pos)
  have p1 : ((Algebra.norm ℚ c : ℚ) : ℝ) < 1 := by
    rw [e]
    classical
    obtain ⟨φ, -⟩ := ne
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ φ)]
    have : ∏ ψ ∈ Finset.univ.erase φ, f ψ ≤ 1 := Finset.prod_le_one₀ (fun ψ _ => (f0 ψ).le) fun ψ _ => (f1 ψ).le
    nlinarith [f0 φ, f1 φ]
  have q0 : 0 < Algebra.norm ℚ c := by exact_mod_cast p0
  have q1 : Algebra.norm ℚ c < 1 := by exact_mod_cast p1
  refine ⟨q0, q1, fun i => ?_⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ i)
  rw [← hz, eq_intCast] at q0 q1
  have z0 : 0 < z := by exact_mod_cast q0
  have z1 : z < 1 := by exact_mod_cast q1
  omega

/-- If all coordinates are algebraic, `F` is a number field. -/
theorem numberField_of_algebraic [Finite V] (h : ∀ v i, IsAlgebraic ℚ (x v i)) : NumberField (cosField x) := by
  have c : ∀ v w, IsAlgebraic ℚ (cosSq (x v) (x w)) := fun v w => by
    have inn : ∀ v w, ⟪x v, x w⟫_ℝ ∈ algebraicClosure ℚ ℝ := fun v w => by
      rw [PiLp.inner_apply]
      exact sum_mem fun i _ => by
        simp only [RCLike.inner_apply, conj_trivial]
        exact mul_mem (mem_algebraicClosure_iff.2 (h w i)) (mem_algebraicClosure_iff.2 (h v i))
    rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact mem_algebraicClosure_iff.1 (div_mem (pow_mem (inn v w) 2) (mul_mem (inn v v) (inn w w)))
  let S := Set.range fun q : V × V => cosSq (x q.1) (x q.2)
  haveI : Finite S := (Set.finite_range _).to_subtype
  haveI : FiniteDimensional ℚ (adjoin ℚ S) := finiteDimensional_adjoin (by
    rintro _ ⟨q, rfl⟩; exact (c q.1 q.2).isIntegral)
  have le : cosField x ≤ (adjoin ℚ S).toSubfield := Subfield.closure_le.2 (by
    rintro _ ⟨v, w, rfl⟩; exact subset_adjoin ℚ S ⟨(v, w), rfl⟩)
  have : FiniteDimensional ℚ (cosField x) := FiniteDimensional.of_injective
    ((Subfield.inclusion le).toRatAlgHom.toLinearMap : cosField x →ₗ[ℚ] adjoin ℚ S)
    (Subfield.inclusion le).injective
  exact { to_charZero := inferInstance, to_finiteDimensional := this }

/-- **Every finite system has a placement for which `F` is a number field, generated by one element.** -/
theorem exists_number_field [Finite V] (hx : IsKS x) : ∃ x' : V → E, SameGraph x x' ∧
    NumberField (cosField x') ∧ ∃ α : ℝ, IsAlgebraic ℚ α ∧ cosField x' = Subfield.closure {α} := by
  obtain ⟨x', h, alg⟩ := algebraic_placement hx.ne_zero hx.not_parallel
  haveI := numberField_of_algebraic alg
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ (cosField x')
  refine ⟨x', h, inferInstance, a, ?_, ?_⟩
  · exact (Algebra.IsAlgebraic.isAlgebraic a).algHom (cosField x').subtype.toRatAlgHom
  · apply le_antisymm
    · intro r hr
      have m : (⟨r, hr⟩ : cosField x') ∈ adjoin ℚ {a} := by rw [ha]; exact mem_top
      have le : (adjoin ℚ {a}).toSubfield ≤ (Subfield.closure {(a : ℝ)}).comap (cosField x').subtype := by
        rw [adjoin_toSubfield]
        refine Subfield.closure_le.2 ?_
        rintro z (⟨q, rfl⟩ | hz)
        · show ((algebraMap ℚ (cosField x') q : cosField x') : ℝ) ∈ Subfield.closure {(a : ℝ)}
          have : ((algebraMap ℚ (cosField x') q : cosField x') : ℝ) = (q : ℝ) := by simp
          rw [this]; exact SubfieldClass.ratCast_mem (Subfield.closure {(a : ℝ)}) q
        · rw [Set.mem_singleton_iff.1 hz]; exact Subfield.subset_closure rfl
      exact le m
    · exact Subfield.closure_le.2 (Set.singleton_subset_iff.2 a.2)

end RealEmbeddings
