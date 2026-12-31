import EightHinges.Field
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # 079, section 1: a derivation whose constants are exactly the algebraic numbers over `k` -/

open TrivSqZeroExt

namespace EightHinges

section core
variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] {σ : Type} {t : σ → L}

/-- **Prescribing a derivation on algebraically independent elements.** -/
theorem exists_derivation_of_indep (ht : AlgebraicIndependent K t) (v : σ → L) : ∃ D : Derivation K L L, ∀ i, D (t i) = v i := by
  let A := MvPolynomial σ K
  letI a1 : Algebra A L := (MvPolynomial.aeval t : A →ₐ[K] L).toRingHom.toAlgebra
  have m1 : ∀ p : A, algebraMap A L p = MvPolynomial.aeval t p := fun p => rfl
  have inj : Function.Injective (algebraMap A L) := ht
  let Q := FractionRing A
  letI a2 : Algebra Q L := (IsFractionRing.lift inj : Q →+* L).toAlgebra
  haveI t1 : IsScalarTower A Q L := .of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap inj p).symm
  haveI s1 : Algebra.FormallySmooth A Q := .of_isLocalization (nonZeroDivisors A)
  haveI cQ : CharZero Q := charZero_of_injective_algebraMap (algebraMap K Q).injective
  haveI s2 : Algebra.FormallySmooth Q L := by
    obtain ⟨ι, w, hw⟩ := exists_isTranscendenceBasis' Q L
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin Q (Set.range w)) L := hw.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable hw.1
  haveI s3 : Algebra.FormallySmooth A L := .comp A Q L
  letI a3 : Algebra A (DualNumber L) := (MvPolynomial.aeval (fun i => (inl (t i) + inr (v i) : DualNumber L)) : A →ₐ[K] DualNumber L).toRingHom.toAlgebra
  have m3 : ∀ p : A, algebraMap A (DualNumber L) p = MvPolynomial.aeval (fun i => (inl (t i) + inr (v i) : DualNumber L)) p := fun p => rfl
  let g : DualNumber L →ₐ[A] L := { (fstHom K L L).toRingHom with
    commutes' := fun p => by
      change fstHom K L L (MvPolynomial.aeval (fun i => (inl (t i) + inr (v i) : DualNumber L)) p) = MvPolynomial.aeval t p
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; congr 2; funext i; simp }
  have gs : Function.Surjective g := fun r => ⟨inl r, rfl⟩
  have gk : IsNilpotent (RingHom.ker (g : DualNumber L →+* L)) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker (g : DualNumber L →+* L))).trans ?_
    rw [Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro p hp q hq
    have hp : p.fst = 0 := hp
    have hq : q.fst = 0 := hq
    rw [Ideal.mem_bot]
    ext <;> simp [hp, hq]
  let h := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A L) g gs gk
  have hg : ∀ r, (h r).fst = r := fun r => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A L) g gs gk r
  have hk : ∀ r : K, h (algebraMap K L r) = inl (algebraMap K L r) := fun r => by
    have e : algebraMap K L r = algebraMap A L (MvPolynomial.C r) := by rw [m1, MvPolynomial.aeval_C]
    rw [e, h.commutes, m3, MvPolynomial.aeval_C, ← e]; rfl
  refine ⟨Derivation.mk' { toFun := fun r => (h r).snd, map_add' := fun p q => by rw [map_add]; rfl, map_smul' := fun r p => ?_ } fun p q => ?_, fun i => ?_⟩
  · rw [Algebra.smul_def, map_mul, hk, snd_mul]; simp [Algebra.smul_def]
  · change (h (p * q)).snd = p • (h q).snd + q • (h p).snd
    rw [map_mul, snd_mul, hg, hg]; simp [mul_comm]
  · change (h (t i)).snd = v i
    have : h (t i) = algebraMap A (DualNumber L) (MvPolynomial.X i) := by
      rw [← h.commutes (MvPolynomial.X i), m1, MvPolynomial.aeval_X]
    rw [this, m3, MvPolynomial.aeval_X]; simp

/-! ### Polynomials: the weight of a monomial -/

/-- The weight `Σ mᵢ λᵢ` of a monomial. -/
def weight (l : σ → K) (m : σ →₀ ℕ) : K := m.sum fun i n => (n : K) * l i

/-- The derivation `tᵢ ↦ λᵢ tᵢ` of the polynomial ring. -/
noncomputable def euler (l : σ → K) : Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
  MvPolynomial.mkDerivation K fun i => l i • MvPolynomial.X i

theorem euler_monomial (l : σ → K) (m : σ →₀ ℕ) (r : K) :
    euler l (MvPolynomial.monomial m r) = MvPolynomial.monomial m (weight l m * r) := by
  classical
  rw [euler, MvPolynomial.mkDerivation_monomial, weight, Finsupp.sum, Finsupp.sum, Finset.sum_mul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  have e : m - Finsupp.single i 1 + Finsupp.single i 1 = m := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1)
  rw [smul_eq_mul, mul_smul_comm, MvPolynomial.X, MvPolynomial.monomial_mul, e, mul_one, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial]
  congr 1
  simp only [smul_eq_mul]; ring

theorem coeff_euler (l : σ → K) (p : MvPolynomial σ K) (m : σ →₀ ℕ) : (euler l p).coeff m = weight l m * p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial n r =>
    rw [euler_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]

/-- **A polynomial that divides its derivative is a monomial.** -/
theorem monomial_of_dvd {l : σ → K} (hl : Function.Injective (weight l)) {p : MvPolynomial σ K} (p0 : p ≠ 0) (h : p ∣ euler l p) :
    ∃ m r, p = MvPolynomial.monomial m r ∧ r ≠ 0 := by
  classical
  obtain ⟨q, hq⟩ := h
  obtain ⟨c, hc⟩ : ∃ c, q = MvPolynomial.C c := by
    by_cases q0 : q = 0
    · exact ⟨0, by rw [q0, map_zero]⟩
    refine ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 ?_⟩
    have h1 : (euler l p).totalDegree ≤ p.totalDegree := MvPolynomial.totalDegree_le_of_support_subset fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_euler] at hm
      exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hm)
    rw [hq, MvPolynomial.totalDegree_mul_of_isDomain p0 q0] at h1
    omega
  have w : ∀ m, p.coeff m ≠ 0 → weight l m = c := fun m hm => by
    have := congrArg (fun r : MvPolynomial σ K => r.coeff m) hq
    beta_reduce at this
    rw [coeff_euler, hc, mul_comm p, MvPolynomial.coeff_C_mul] at this
    exact mul_right_cancel₀ hm this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 p0
  refine ⟨m, p.coeff m, ?_, hm⟩
  ext n
  rw [MvPolynomial.coeff_monomial]
  split_ifs with h
  · rw [h]
  · by_contra hn
    exact h (hl ((w m hm).trans (w n hn).symm))

/-- **Quotients of polynomials**: a constant one is a number of `K`. -/
theorem const_of_quot {l : σ → K} (hl : Function.Injective (weight l)) {p q : MvPolynomial σ K} (q0 : q ≠ 0) (pq : IsRelPrime p q)
    (h : q * euler l p = p * euler l q) : ∃ r : K, p = MvPolynomial.C r * q := by
  classical
  by_cases p0 : p = 0
  · exact ⟨0, by rw [p0, map_zero, zero_mul]⟩
  obtain ⟨m, r, hp, r0⟩ := monomial_of_dvd hl p0 (pq.dvd_of_dvd_mul_left ⟨euler l q, h⟩)
  obtain ⟨n, s, hq, s0⟩ := monomial_of_dvd hl q0 (pq.symm.dvd_of_dvd_mul_left ⟨euler l p, h.symm⟩)
  rw [hp, hq, euler_monomial, euler_monomial, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, add_comm n m] at h
  have := congrArg (fun r : MvPolynomial σ K => r.coeff (m + n)) h
  beta_reduce at this
  rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, if_pos rfl, if_pos rfl] at this
  have : weight l m = weight l n := by
    have k : (r * s) * (weight l m - weight l n) = 0 := by linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_left (mul_ne_zero r0 s0))
  have := hl this
  subst this
  exact ⟨r / s, by rw [hp, hq, MvPolynomial.C_mul_monomial, div_mul_cancel₀ _ s0]⟩

/-- **The constants of the derivation `tᵢ ↦ λᵢ tᵢ`**: algebraic over `K`. -/
theorem kernel_algebraic (ht : IsTranscendenceBasis K t) {l : σ → K} (hl : Function.Injective (weight l)) (D : Derivation K L L)
    (hD : ∀ i, D (t i) = l i • t i) {a : L} (ha : D a = 0) : IsAlgebraic K a := by
  let A := MvPolynomial σ K
  let φ : A →ₐ[K] L := MvPolynomial.aeval t
  have inj : Function.Injective φ := ht.1
  have Dφ : ∀ p : A, D (φ p) = φ (euler l p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C r =>
      have : euler l (MvPolynomial.C r) = 0 := by rw [← MvPolynomial.algebraMap_eq]; exact Derivation.map_algebraMap _ r
      rw [this, map_zero, show φ (MvPolynomial.C r) = algebraMap K L r from MvPolynomial.aeval_C _ _]; exact Derivation.map_algebraMap _ r
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | mul_X p i hp =>
      have h1 : φ (MvPolynomial.X i) = t i := MvPolynomial.aeval_X _ _
      have h2 : euler l (MvPolynomial.X i) = l i • MvPolynomial.X i := MvPolynomial.mkDerivation_X _ _ _
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, h1, hD, h2, hp, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_smul, h1]
  letI a1 : Algebra A L := φ.toRingHom.toAlgebra
  have m1 : ∀ p : A, algebraMap A L p = φ p := fun p => rfl
  let Q := FractionRing A
  letI a2 : Algebra Q L := (IsFractionRing.lift (show Function.Injective (algebraMap A L) from inj) : Q →+* L).toAlgebra
  haveI t1 : IsScalarTower A Q L := .of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap (show Function.Injective (algebraMap A L) from inj) p).symm
  have frac : ∀ c : Q, ∃ p q : A, q ≠ 0 ∧ IsRelPrime p q ∧ algebraMap Q L c * φ q = φ p := fun c => by
    obtain ⟨p, q, h1, h2⟩ := IsFractionRing.exists_reduced_fraction (A := A) c
    refine ⟨p, q, nonZeroDivisors.coe_ne_zero q, h1, ?_⟩
    rw [← m1, ← m1, IsScalarTower.algebraMap_apply A Q L, IsScalarTower.algebraMap_apply A Q L, ← map_mul, ← h2, IsLocalization.mk'_spec]
  have leib : ∀ {b u w : L}, b * u = w → D b * u = D w - b * D u := fun {b u w} h => by
    rw [← h, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  -- `D` maps the image of `Q` into itself, and its constants there are in `K`
  have stable : ∀ c : Q, ∃ c' : Q, algebraMap Q L c' = D (algebraMap Q L c) := fun c => by
    obtain ⟨p, q, q0, -, h⟩ := frac c
    have h' := leib h
    have n0 : φ q ≠ 0 := fun e => q0 (inj (e.trans (map_zero φ).symm))
    refine ⟨(algebraMap A Q (euler l p) - c * algebraMap A Q (euler l q)) / algebraMap A Q q, ?_⟩
    rw [map_div₀, map_sub, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, m1, m1, m1,
      div_eq_iff n0, h', Dφ, Dφ]
  have const : ∀ c : Q, D (algebraMap Q L c) = 0 → ∃ r : K, algebraMap Q L c = algebraMap K L r := fun c hc => by
    obtain ⟨p, q, q0, pq, h⟩ := frac c
    have h' := leib h
    have n0 : φ q ≠ 0 := fun e => q0 (inj (e.trans (map_zero φ).symm))
    rw [hc, zero_mul, Dφ, Dφ] at h'
    obtain ⟨r, hr⟩ := const_of_quot hl q0 pq (inj (by
      rw [map_mul, map_mul]; linear_combination φ q * (sub_eq_zero.1 h'.symm) + φ (euler l q) * h))
    refine ⟨r, mul_right_cancel₀ n0 ?_⟩
    rw [h, hr, map_mul]
    congr 1
    exact MvPolynomial.aeval_C _ _
  -- `a` is algebraic over `Q`
  have alg : IsAlgebraic Q a := by
    have h1 : Algebra.IsAlgebraic A L := by
      have := ht.isAlgebraic
      refine ⟨fun b => ?_⟩
      have hb := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin K (Set.range t)) b
      let e : A →+* Algebra.adjoin K (Set.range t) := (φ.codRestrict _ fun p => by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩).toRingHom
      refine IsAlgebraic.of_ringHom_of_comp_eq (f := e) (g := RingHom.id L) hb ?_ Function.injective_id rfl
      rintro ⟨b, hb⟩
      have hb' := hb
      rw [Algebra.adjoin_range_eq_range_aeval] at hb'
      obtain ⟨p, rfl⟩ := hb'
      exact ⟨p, rfl⟩
    exact (h1.isAlgebraic a).extendScalars (IsFractionRing.injective A Q)
  have hi := alg.isIntegral
  set μ := minpoly Q a with hμ
  have mon : μ.Monic := minpoly.monic hi
  choose δ hδ using stable
  -- the polynomial of the derivatives of the coefficients
  let ν : Polynomial Q := ∑ i ∈ Finset.range μ.natDegree, Polynomial.monomial i (δ (μ.coeff i))
  have pow : ∀ i, D (a ^ i) = 0 := fun i => by rw [Derivation.leibniz_pow, ha]; simp
  have νa : Polynomial.aeval a ν = 0 := by
    have e : Polynomial.aeval a μ = 0 := minpoly.aeval Q a
    have := congrArg D e
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, map_add, map_sum, map_zero, mon.coeff_natDegree, one_smul, pow, add_zero] at this
    rw [← this]
    simp only [ν, map_sum, Polynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hδ, Algebra.smul_def, Derivation.leibniz, pow, smul_zero, zero_add, smul_eq_mul, mul_comm]
  have ν0 : ν = 0 := by
    by_contra n0
    have h1 := minpoly.degree_le_of_ne_zero Q a n0 νa
    have h2 : ν.degree < μ.degree := by
      rw [Polynomial.degree_eq_natDegree mon.ne_zero]
      refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
      exact (Polynomial.degree_monomial_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hi)
    exact absurd h1 (not_le.2 h2)
  have co : ∀ i, ∃ r : K, algebraMap Q L (μ.coeff i) = algebraMap K L r := fun i => by
    apply const
    rcases lt_trichotomy i μ.natDegree with h | h | h
    · have := congrArg (fun p => Polynomial.coeff p i) ν0
      simp only [ν, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero, Finset.sum_ite_eq', Finset.mem_range, h, ite_true] at this
      rw [← hδ, this, map_zero]
    · rw [h, mon.coeff_natDegree, map_one, Derivation.map_one_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, map_zero, map_zero]
  choose r hr using co
  refine ⟨∑ i ∈ Finset.range (μ.natDegree + 1), Polynomial.monomial i (r i), fun e => ?_, ?_⟩
  · have := congrArg (fun p => Polynomial.coeff p μ.natDegree) e
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ite_true] at this
    have h := hr μ.natDegree
    rw [this, map_zero, mon.coeff_natDegree, map_one] at h
    exact one_ne_zero h
  · have e : Polynomial.aeval a μ = 0 := minpoly.aeval Q a
    rw [Polynomial.aeval_eq_sum_range] at e
    rw [← e, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_monomial, Algebra.smul_def, hr]

end core

/-! ### Numbers `λᵢ` -/

/-- **Any number of real algebraic numbers that are linearly independent over the rationals**: powers of a real root of `X^p - 2`, `p` prime. -/
theorem exists_independent (n : ℕ) : ∃ l : Fin n → ℝ, (∀ i, IsAlgebraic ℚ (l i)) ∧ LinearIndependent ℚ l := by
  obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes n
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast pr.ne_zero
  let a : ℝ := (2 : ℝ) ^ ((p : ℝ)⁻¹)
  have ap : a ^ p = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ p0, Real.rpow_one]
  have irr : Irreducible (Polynomial.X ^ p - Polynomial.C (2 : ℚ)) := X_pow_sub_C_irreducible_of_prime pr fun b hb => by
    haveI := Fact.mk Nat.prime_two
    have b0 : b ≠ 0 := by rintro rfl; rw [zero_pow pr.ne_zero] at hb; norm_num at hb
    have h := congrArg (padicValRat 2) hb
    rw [padicValRat.pow] at h
    have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) (by norm_num)
    rw [h2] at h
    have := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h)
    have := pr.two_le
    omega
  have mon : (Polynomial.X ^ p - Polynomial.C (2 : ℚ)).Monic := Polynomial.monic_X_pow_sub_C _ pr.ne_zero
  have mp : minpoly ℚ a = Polynomial.X ^ p - Polynomial.C 2 := (minpoly.eq_of_irreducible_of_monic irr (by simp [ap]) mon).symm
  have deg : (minpoly ℚ a).natDegree = p := by rw [mp, Polynomial.natDegree_X_pow_sub_C]
  have li := linearIndependent_pow (K := ℚ) a
  have ia : IsAlgebraic ℚ a := ⟨_, irr.ne_zero, by simp [ap]⟩
  refine ⟨fun i => a ^ (i : ℕ), fun i => ia.pow _, ?_⟩
  exact li.comp (fun i : Fin n => (⟨i, by rw [deg]; exact i.2.trans_le hp⟩ : Fin (minpoly ℚ a).natDegree)) fun i j h => by
    simpa [Fin.ext_iff] using h

/-! ### The statement of section 1 -/

/-- The numbers algebraic over `k`, and the numbers `T`: the field `L = K(T)` of the text. -/
noncomputable def bigField (k : Subfield ℝ) (T : Set ℝ) : Subfield ℝ := Subfield.closure ({a | IsAlgebraic k a} ∪ T)

/-- **079, section 1.**  `K`: the real numbers algebraic over `k`; `L = K(T)` for a finite set `T`.  Some derivation `D : L → L` is zero exactly on `K`. -/
theorem exact_derivation (k : Subfield ℝ) {T : Set ℝ} (hT : T.Finite) :
    ∃ D : Derivation ℤ (bigField k T) (bigField k T), ∀ a, D a = 0 ↔ IsAlgebraic k (a : ℝ) := by
  classical
  let K := algebraicClosure k ℝ
  have memK : ∀ {r : ℝ}, r ∈ K ↔ IsAlgebraic k r := fun {r} => mem_algebraicClosure_iff
  let L := IntermediateField.adjoin K T
  have eL : L.toSubfield = bigField k T := by
    have : L.toSubfield = Subfield.closure (Set.range (algebraMap K ℝ) ∪ T) := rfl
    rw [this, bigField]
    congr 2
    ext r
    exact ⟨fun ⟨a, h⟩ => h ▸ memK.1 a.2, fun h => ⟨⟨r, memK.2 h⟩, rfl⟩⟩
  -- a finite transcendence basis
  let s : Set L := (↑) ⁻¹' T
  have fs : s.Finite := hT.preimage Subtype.val_injective.injOn
  have TL : T ⊆ L := IntermediateField.subset_adjoin K T
  have low : ∀ r ∈ Algebra.adjoin K T, ∃ r' ∈ Algebra.adjoin K s, (r' : ℝ) = r := fun r hr => by
    have : Algebra.adjoin K T = (Algebra.adjoin K s).map L.val := by
      rw [AlgHom.map_adjoin]
      congr 1
      ext r
      exact ⟨fun h => ⟨⟨r, TL h⟩, h, rfl⟩, by rintro ⟨r, h, rfl⟩; exact h⟩
    rw [this] at hr
    exact hr
  haveI : Algebra.IsAlgebraic (Algebra.adjoin K s) L := ⟨fun x => by
    obtain ⟨u, hu, w, hw, e⟩ := IntermediateField.mem_adjoin_iff_div.1 x.2
    obtain ⟨u', hu', rfl⟩ := low u hu
    obtain ⟨w', hw', rfl⟩ := low w hw
    have : x = u' * w'⁻¹ := Subtype.ext (by rw [e, div_eq_mul_inv]; rfl)
    rw [this]
    exact (isAlgebraic_algebraMap (⟨u', hu'⟩ : Algebra.adjoin K s)).mul (isAlgebraic_algebraMap (⟨w', hw'⟩ : Algebra.adjoin K s)).inv⟩
  haveI : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).2 (algebraMap K L).injective
  obtain ⟨b, bs, hb⟩ := exists_isTranscendenceBasis_subset (R := K) s
  haveI : Fintype b := (fs.subset bs).fintype
  obtain ⟨l, la, li⟩ := exists_independent (Fintype.card b)
  let e := Fintype.equivFin b
  have lK : ∀ i, l i ∈ K := fun i => memK.2 ((la i).extendScalars (algebraMap ℚ k).injective)
  let m : b → K := fun i => ⟨l (e i), lK _⟩
  have hm : Function.Injective (weight m) := fun u v h => by
    have h' : ∑ i : b, ((u i : ℚ) - (v i : ℚ)) • l (e i) = 0 := by
      have w : ∀ u : b →₀ ℕ, ((weight m u : K) : ℝ) = ∑ i : b, (u i : ℝ) * l (e i) := fun u => by
        rw [weight, Finsupp.sum_fintype _ _ (by simp)]
        push_cast; rfl
      have h := congrArg (fun a : K => (a : ℝ)) h
      beta_reduce at h
      rw [w, w] at h
      simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
      push_cast
      rw [h, sub_self]
    have := Fintype.linearIndependent_iff.1 (li.comp e e.injective) _ h'
    ext i
    exact_mod_cast sub_eq_zero.1 (this i)
  obtain ⟨D, hD⟩ := exists_derivation_of_indep hb.1 fun i => m i • (i : L)
  have ker : ∀ a : L, D a = 0 ↔ IsAlgebraic k (a : ℝ) := fun a => by
    constructor
    · intro h
      have h1 := (kernel_algebraic hb hm D hD h).algebraMap (A := ℝ)
      haveI : Algebra.IsAlgebraic k K := algebraicClosure.isAlgebraic k ℝ
      exact h1.restrictScalars k
    · intro h
      exact D.map_algebraMap (⟨a, memK.2 h⟩ : K)
  rw [← eL]
  exact ⟨D.restrictScalars ℤ, ker⟩

end EightHinges
