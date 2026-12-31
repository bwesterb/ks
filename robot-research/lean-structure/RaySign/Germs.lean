import RaySign.Parity
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Order.Filter.FilterProduct
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # Realising the roots at generic parameters (072e, section 2)

`L` is the field of sequences of real numbers modulo an ultrafilter.  A sequence of parameters `s k` that avoids the roots of every polynomial over `K`
is an element of `L` transcendental over `K`.  So no countable field of constants is needed: an extension of odd degree of `K(t)` embeds in `L` with
`t ↦ (s k)`, and every real root can be prescribed. -/

open Polynomial Filter Topology

namespace RaySign

/-- A real polynomial of odd degree has a root. -/
theorem odd_real_root {q : ℝ[X]} (hn : Odd q.natDegree) : ∃ z, q.eval z = 0 := by
  by_contra hc
  push Not at hc
  have h0 : q ≠ 0 := by rintro rfl; simp at hn
  have h1 := lead_right h0 (a := 0) fun z _ => hc z
  have h2 := lead_left h0 hn (a := 0) fun z _ => hc z
  linarith

section Germ

variable (φ : Ultrafilter ℕ)

/-- Sequences modulo the ultrafilter. -/
abbrev Gm := Germ (φ : Filter ℕ) ℝ

/-- The class of a sequence. -/
noncomputable def cl : (ℕ → ℝ) →+* Gm φ := Germ.coeRingHom (φ : Filter ℕ)

theorem cl_eq {f g : ℕ → ℝ} : cl φ f = cl φ g ↔ ∀ᶠ k in φ, f k = g k := Germ.coe_eq

theorem cl_surj (a : Gm φ) : ∃ f, cl φ f = a := Quotient.exists_rep a

theorem odd_germ_root {p : (Gm φ)[X]} (hn : Odd p.natDegree) : ∃ r, p.eval r = 0 := by
  classical
  have h0 : p ≠ 0 := by rintro rfl; simp at hn
  choose f hf using fun i => cl_surj φ (p.coeff i)
  let q : ℕ → ℝ[X] := fun k => ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (f i k)
  have qc : ∀ k i, (q k).coeff i = if i ≤ p.natDegree then f i k else 0 := fun k i => by
    simp only [q, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  have l0 : ∀ᶠ k in φ, f p.natDegree k ≠ 0 := by
    rw [Ultrafilter.eventually_not]
    intro h
    exact leadingCoeff_ne_zero.2 h0 (by rw [leadingCoeff, ← hf, ← map_zero (cl φ), cl_eq]; exact h)
  have ex : ∀ k, ∃ r : ℝ, f p.natDegree k ≠ 0 → (q k).eval r = 0 := fun k => by
    by_cases h : f p.natDegree k = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · have d : (q k).natDegree = p.natDegree := by
        refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_) (by rw [qc, ite_eq_left le_rfl]; exact h)
        rw [qc, ite_eq_right (by omega)]
      obtain ⟨r, hr⟩ := odd_real_root (q := q k) (by rw [d]; exact hn)
      exact ⟨r, fun _ => hr⟩
  choose r hr using ex
  refine ⟨cl φ r, ?_⟩
  rw [eval_eq_sum_range]
  simp only [← hf, ← map_pow, ← map_mul, ← map_sum]
  rw [← map_zero (cl φ), cl_eq]
  filter_upwards [l0] with k hk
  have := hr k hk
  simp only [q, eval_finsetSum, eval_monomial] at this
  simpa using this

end Germ

/-! ### Extensions of odd degree -/

/-- An extension of odd degree embeds in every field in which polynomials of odd degree have roots. -/
theorem exists_hom {F M L : Type*} [Field F] [Field M] [Field L] [CharZero F] [Algebra F M] [FiniteDimensional F M] [Algebra F L]
    (hn : Odd (Module.finrank F M)) (hL : ∀ p : L[X], Odd p.natDegree → ∃ r, p.eval r = 0) : Nonempty (M →ₐ[F] L) := by
  let B := Field.powerBasisOfFiniteOfSeparable F M
  have d : ((minpoly F B.gen).map (algebraMap F L)).natDegree = Module.finrank F M := by
    rw [natDegree_map, B.finrank, B.natDegree_minpoly]
  obtain ⟨r, hr⟩ := hL _ (by rw [d]; exact hn)
  exact ⟨B.lift r (by rw [aeval_def, ← eval_map]; exact hr)⟩

/-- The same with a prescribed root as the image of one element. -/
theorem exists_hom_root {F M L : Type*} [Field F] [Field M] [Field L] [CharZero F] [Algebra F M] [FiniteDimensional F M] [Algebra F L]
    (hn : Odd (Module.finrank F M)) (hL : ∀ p : L[X], Odd p.natDegree → ∃ r, p.eval r = 0) (h : M) {z : L} (hz : aeval z (minpoly F h) = 0) :
    ∃ σ : M →ₐ[F] L, σ h = z := by
  let B := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) h)
  have g : B.gen = IntermediateField.AdjoinSimple.gen F h := rfl
  have mg : minpoly F B.gen = minpoly F h := by rw [g]; exact IntermediateField.minpoly_gen F h
  let τ : IntermediateField.adjoin F {h} →ₐ[F] L := B.lift z (by rw [mg]; exact hz)
  letI : Algebra (IntermediateField.adjoin F {h}) L := τ.toRingHom.toAlgebra
  have odd : Odd (Module.finrank (IntermediateField.adjoin F {h}) M) := by
    have := Module.finrank_mul_finrank F (IntermediateField.adjoin F {h}) M
    rw [← this] at hn; exact (Nat.odd_mul.1 hn).2
  haveI : CharZero (IntermediateField.adjoin F {h}) := charZero_of_injective_algebraMap (R := F) (algebraMap F _).injective
  obtain ⟨σ⟩ := exists_hom (L := L) odd hL
  refine ⟨⟨σ.toRingHom, fun r => ?_⟩, ?_⟩
  · have := σ.commutes (algebraMap F (IntermediateField.adjoin F {h}) r)
    exact this.trans (τ.commutes r)
  · have := σ.commutes (IntermediateField.AdjoinSimple.gen F h)
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · exact B.lift_gen z _

/-! ### A primitive model of the minimal polynomial -/

/-- The minimal polynomial of `h` over `K(t)`, with coefficients in `K[t]` without a common factor. -/
theorem exists_primitive {K F : Type*} [Field K] [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] {p : F[X]} (hp : p ≠ 0) :
    ∃ P : K[X][X], P.IsPrimitive ∧ P.natDegree = p.natDegree ∧ ∃ c : F, c ≠ 0 ∧ P.map (algebraMap K[X] F) = C c * p := by
  classical
  letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid K[X]
  have inj := IsFractionRing.injective K[X] F
  obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) p
  set N := IsLocalization.integerNormalization (nonZeroDivisors K[X]) p
  have b0 : algebraMap K[X] F b ≠ 0 := (map_ne_zero_iff _ inj).2 (nonZeroDivisors.ne_zero hb)
  have e' : N.map (algebraMap K[X] F) = C (algebraMap K[X] F b) * p := by
    rw [e]; ext i; simp [Algebra.smul_def]
  have N0 : N ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at e'
    exact mul_ne_zero (C_ne_zero.2 b0) hp e'.symm
  have c0 : algebraMap K[X] F N.content ≠ 0 := (map_ne_zero_iff _ inj).2 (by rwa [Ne, content_eq_zero_iff])
  refine ⟨N.primPart, N.isPrimitive_primPart, ?_, (algebraMap K[X] F N.content)⁻¹ * algebraMap K[X] F b, mul_ne_zero (inv_ne_zero c0) b0, ?_⟩
  · rw [natDegree_primPart, ← natDegree_map_eq_of_injective inj, e', natDegree_C_mul b0]
  · have := congrArg (Polynomial.map (algebraMap K[X] F)) N.eq_C_content_mul_primPart
    rw [e', Polynomial.map_mul, map_C] at this
    rw [C_mul, mul_assoc, this, ← mul_assoc, ← C_mul, inv_mul_cancel₀ c0, C_1, one_mul]

variable {K : Type*} [Field K] [Algebra K ℝ]

/-- The real family of a polynomial over `K[S]`. -/
noncomputable def realP (P : K[X][X]) : ℝ[X][X] := P.map (mapRingHom (algebraMap K ℝ))

theorem at_realP (P : K[X][X]) (s : ℝ) : at' (realP P) s = P.map (aeval s : K[X] →ₐ[K] ℝ).toRingHom := by
  rw [at', realP, Polynomial.map_map]; congr 1
  ext <;> simp

/-- A primitive polynomial is not 0 at any real parameter. -/
theorem at_primitive {P : K[X][X]} (hP : P.IsPrimitive) (s : ℝ) : at' (realP P) s ≠ 0 := by
  intro h
  rw [at_realP] at h
  have z : ∀ i, aeval s (P.coeff i) = 0 := fun i => by
    have := congrArg (fun q => q.coeff i) h; simpa [coeff_map] using this
  by_cases hs : IsIntegral K s
  · have : C (minpoly K s) ∣ P := (C_dvd_iff_dvd_coeff _ _).2 fun i => minpoly.dvd K s (z i)
    have := aeval_eq_zero_of_dvd_aeval_eq_zero (dvd_refl (minpoly K s)) (minpoly.aeval K s)
    exact minpoly.not_isUnit K s (hP _ ‹_›)
  · refine hP.ne_zero (Polynomial.ext fun i => ?_)
    by_contra h0
    exact hs (IsAlgebraic.isIntegral ⟨_, h0, z i⟩)

/-! ### Realisation -/

section Real

variable {F M : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Field M] [Algebra F M] [FiniteDimensional F M]

/-- **Every real root is realised.**  `s k` is a sequence of parameters that avoids the zeros of every polynomial over `K`; `z k` is a root of `P(s k, Z)`,
where `P` is a multiple of the minimal polynomial of `h`.  Then the extension `M` of odd degree embeds in the sequences with `t ↦ (s k)` and `h ↦ (z k)`. -/
theorem realise (φ : Ultrafilter ℕ) (hn : Odd (Module.finrank F M)) (h : M) {P : K[X][X]} {c : F} (hc : c ≠ 0)
    (hP : P.map (algebraMap K[X] F) = C c * minpoly F h) {s z : ℕ → ℝ} (hs : ∀ p : K[X], p ≠ 0 → ∀ᶠ k in φ, aeval (s k) p ≠ 0)
    (hz : ∀ k, (at' (realP P) (s k)).eval (z k) = 0) :
    ∃ σ : M →+* Gm φ, (∀ p : K[X], σ (algebraMap F M (algebraMap K[X] F p)) = cl φ fun k => aeval (s k) p) ∧ σ h = cl φ z := by
  let j₀ : K[X] →+* Gm φ := (cl φ).comp (Pi.ringHom fun k => (aeval (s k) : K[X] →ₐ[K] ℝ).toRingHom)
  have j0 : ∀ p, j₀ p = cl φ fun k => aeval (s k) p := fun p => rfl
  have inj : Function.Injective j₀ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra h0
    rw [j0, ← map_zero (cl φ), cl_eq] at hp
    obtain ⟨k, h1, h2⟩ := (hp.and (hs p h0)).exists
    exact h2 h1
  let j : F →+* Gm φ := IsFractionRing.lift inj
  have jj : ∀ p, j (algebraMap K[X] F p) = j₀ p := fun p => IsFractionRing.lift_algebraMap inj p
  letI : Algebra F (Gm φ) := j.toAlgebra
  haveI : CharZero K := (algebraMap K ℝ).charZero
  haveI : CharZero F := charZero_of_injective_algebraMap (R := K[X]) (IsFractionRing.injective K[X] F)
  obtain ⟨σ, h1⟩ := exists_hom_root (L := Gm φ) hn (fun p hp => odd_germ_root φ hp) h (z := cl φ z) (by
    have e : eval₂ j (cl φ z) (P.map (algebraMap K[X] F)) = 0 := by
      rw [eval₂_map, show j.comp (algebraMap K[X] F) = j₀ from RingHom.ext jj, eval₂_eq_sum_range]
      simp only [j0, ← map_pow, ← map_mul, ← map_sum]
      rw [← map_zero (cl φ), cl_eq]
      refine Eventually.of_forall fun k => ?_
      have := hz k
      rw [at_realP, eval_map, eval₂_eq_sum_range] at this
      simpa using this
    rw [hP, eval₂_mul, eval₂_C] at e
    exact (mul_eq_zero.1 e).resolve_left ((map_ne_zero_iff _ j.injective).2 hc))
  exact ⟨σ.toRingHom, fun p => (σ.commutes _).trans (jj p), h1⟩

end Real

end RaySign
