import EightHinges.Join

/-! # From transcendental squared cosines to one derivation (079, section 1, in the form needed for finitely many numbers) -/

open Polynomial TrivSqZeroExt
open Matrix Hinges
open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace EightHinges

/-- **For `c` transcendental over `k` some derivation of `ℝ` over `k` has `D c = 1`** (the proof of `RamseyTest.exists_derivation`, there over `ℚ`). -/
theorem exists_derivation (k : Subfield ℝ) {c : ℝ} (hc : Transcendental k c) : ∃ D : Derivation k ℝ ℝ, D c = 1 := by
  letI a1 : Algebra k[X] ℝ := (aeval c : k[X] →ₐ[k] ℝ).toRingHom.toAlgebra
  have m1 : ∀ p : k[X], algebraMap k[X] ℝ p = aeval c p := fun p => rfl
  haveI t0 : IsScalarTower k k[X] ℝ := .of_algebraMap_eq fun r => (aeval_C c r).symm
  have inj : Function.Injective (algebraMap k[X] ℝ) := transcendental_iff_injective.1 hc
  let K := FractionRing k[X]
  letI a2 : Algebra K ℝ := (IsFractionRing.lift inj : K →+* ℝ).toAlgebra
  haveI t1 : IsScalarTower k[X] K ℝ := .of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap inj p).symm
  haveI s1 : Algebra.FormallySmooth k[X] K := .of_isLocalization (nonZeroDivisors k[X])
  haveI s2 : Algebra.FormallySmooth K ℝ := by
    obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' K ℝ
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range v)) ℝ := hv.isAlgebraic_field
    haveI : CharZero K := (algebraMap K ℝ).charZero
    exact .of_algebraicIndependent_of_isSeparable hv.1
  haveI s3 : Algebra.FormallySmooth k[X] ℝ := .comp k[X] K ℝ
  letI a3 : Algebra k[X] (DualNumber ℝ) := (aeval (inl c + inr 1 : DualNumber ℝ) : k[X] →ₐ[k] DualNumber ℝ).toRingHom.toAlgebra
  have m3 : ∀ p : k[X], algebraMap k[X] (DualNumber ℝ) p = aeval (inl c + inr 1 : DualNumber ℝ) p := fun p => rfl
  let g : DualNumber ℝ →ₐ[k[X]] ℝ := { (fstHom k ℝ ℝ).toRingHom with
    commutes' := fun p => by
      change fstHom k ℝ ℝ (aeval (inl c + inr 1 : DualNumber ℝ) p) = aeval c p
      rw [← aeval_algHom_apply]; congr 2; simp }
  have gs : Function.Surjective g := fun r => ⟨inl r, rfl⟩
  have gk : IsNilpotent (RingHom.ker (g : DualNumber ℝ →+* ℝ)) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker (g : DualNumber ℝ →+* ℝ))).trans ?_
    rw [Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro p hp q hq
    have hp : p.fst = 0 := hp
    have hq : q.fst = 0 := hq
    rw [Ideal.mem_bot]
    ext <;> simp [hp, hq]
  let h := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k[X] ℝ) g gs gk
  have hg : ∀ r, (h r).fst = r := fun r => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k[X] ℝ) g gs gk r
  have hk : ∀ r : k, h (r : ℝ) = inl (r : ℝ) := fun r => by
    have e : (r : ℝ) = algebraMap k[X] ℝ (C r) := by rw [m1, aeval_C]; rfl
    rw [e, h.commutes, m3, aeval_C, ← e]; rfl
  refine ⟨Derivation.mk' { toFun := fun r => (h r).snd, map_add' := fun p q => by rw [map_add]; rfl, map_smul' := fun r p => ?_ } fun p q => ?_, ?_⟩
  · have : r • p = (r : ℝ) * p := rfl
    rw [this, map_mul, hk, snd_mul]; simp; rfl
  · change (h (p * q)).snd = p • (h q).snd + q • (h p).snd
    rw [map_mul, snd_mul, hg, hg]; simp [mul_comm]
  · change (h c).snd = 1
    have : h c = algebraMap k[X] (DualNumber ℝ) X := by
      rw [← h.commutes X, m1, aeval_X]
    rw [this, m3, aeval_X]; simp

/-- **A derivation over `k` kills every number that is algebraic over `k`.** -/
theorem kills_algebraic {k : Subfield ℝ} (D : Derivation k ℝ ℝ) {a : ℝ} (h : IsAlgebraic k a) : D a = 0 := by
  have hi := h.isIntegral
  have e : D (aeval a (minpoly k a)) = 0 := by rw [minpoly.aeval, map_zero]
  rw [Derivation.map_aeval] at e
  exact (smul_eq_zero.1 e).resolve_left ((minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval _ a))

/-- **One derivation for finitely many numbers** (079, section 1, for a finite set instead of a finitely generated field): it is zero exactly at those that
are algebraic over `k`. -/
theorem exists_test (k : Subfield ℝ) (T : Finset ℝ) : ∃ D : Derivation k ℝ ℝ, ∀ a ∈ T, D a = 0 ↔ IsAlgebraic k a := by
  classical
  let N : ℝ → Submodule ℝ (Derivation k ℝ ℝ) := fun a =>
    { carrier := {D | D a = 0}
      add_mem' := fun {D D'} h h' => by
        have h : D a = 0 := h
        have h' : D' a = 0 := h'
        change (D + D') a = 0
        rw [Derivation.add_apply, h, h', add_zero]
      zero_mem' := rfl
      smul_mem' := fun r D h => by
        have h : D a = 0 := h
        change (r • D) a = 0
        rw [Derivation.smul_apply, h, smul_zero] }
  let T' := T.filter fun a => Transcendental k a
  have := Subspace.biUnion_ne_univ_of_top_notMem (s := T'.image N) (by
    intro h
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
    obtain ⟨D, hD⟩ := exists_derivation k (Finset.mem_filter.1 ha).2
    have : D ∈ N a := e ▸ Submodule.mem_top
    have : D a = 0 := this
    rw [hD] at this; exact one_ne_zero this)
  obtain ⟨D, hD⟩ := (Set.ne_univ_iff_exists_notMem _).1 this
  refine ⟨D, fun a ha => ⟨fun h => ?_, kills_algebraic D⟩⟩
  by_contra t
  exact hD (Set.mem_iUnion₂.2 ⟨N a, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ha, t⟩), h⟩)

/-- A derivation of `ℝ` as a derivation of the field `⊤`. -/
noncomputable def onTop {k : Subfield ℝ} (D : Derivation k ℝ ℝ) : Derivation ℤ (⊤ : Subfield ℝ) (⊤ : Subfield ℝ) :=
  Derivation.mk' { toFun := fun a => ⟨D a, trivial⟩, map_add' := fun a b => Subtype.ext (by simp), map_smul' := fun n a => Subtype.ext (by simp) }
    fun a b => Subtype.ext (by simp)

/-- The coordinates in the field `⊤`. -/
def topCoord {V : Type} (y : V → E) (v : V) (i : Fin 3) : (⊤ : Subfield ℝ) := ⟨y v i, trivial⟩

variable {V : Type} [Fintype V] {y : V → E}

/-- **Hinges over `k` are the hinges of one derivation.** -/
theorem hinge_iff_field (k : Subfield ℝ) (hr : IsRays y) : ∃ D : Derivation ℤ (⊤ : Subfield ℝ) (⊤ : Subfield ℝ),
    (∀ u w, D (topCoord y u ⬝ᵥ topCoord y w) ≠ 0 ↔ Transcendental k (⟪y u, y w⟫_ℝ ^ 2)) ∧ ∀ v, Hinge (topCoord y) D v ↔ FieldHinge k y v := by
  classical
  obtain ⟨D, hD⟩ := exists_test k (Finset.univ.image fun p : V × V => ⟪y p.1, y p.2⟫_ℝ ^ 2)
  have key : ∀ u w, onTop D (topCoord y u ⬝ᵥ topCoord y w) ≠ 0 ↔ Transcendental k (⟪y u, y w⟫_ℝ ^ 2) := fun u w => by
    have h := hD (⟪y u, y w⟫_ℝ ^ 2) (Finset.mem_image.2 ⟨(u, w), Finset.mem_univ _, rfl⟩)
    have e : ((onTop D (topCoord y u ⬝ᵥ topCoord y w) : (⊤ : Subfield ℝ)) : ℝ) = D ⟪y u, y w⟫_ℝ := by
      rw [← coe_dot (x := topCoord y) fun v i => rfl]; rfl
    rw [Transcendental, ← h, not_iff_not, ← ZeroMemClass.coe_eq_zero, e, pow_two, Derivation.leibniz, smul_eq_mul]
    constructor
    · intro h; rw [h]; simp
    · intro h
      by_cases z : ⟪y u, y w⟫_ℝ = 0
      · rw [z, map_zero]
      · have : (2 * ⟪y u, y w⟫_ℝ) * D ⟪y u, y w⟫_ℝ = 0 := by linear_combination h
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero z)
  refine ⟨onTop D, key, fun v => ?_⟩
  have adj : ∀ u, (perp (topCoord y)).Adj v u ↔ Orth y v u := fun u => perp_adj hr fun v i => rfl
  constructor
  · rintro ⟨u, w, h1, h2, h3⟩; exact ⟨u, w, (adj u).1 h1, (adj w).1 h2, (key u w).1 h3⟩
  · rintro ⟨u, w, h1, h2, h3⟩; exact ⟨u, w, (adj u).2 h1, (adj w).2 h2, (key u w).2 h3⟩

/-- **The theorem of 079b.** -/
theorem eight_fields : EightForFields := by
  intro h20 h24 V _ y hc hn hu k hk
  obtain ⟨D, h1, h2⟩ := hinge_iff_field k hc.ks.isRays
  obtain ⟨u, w, h⟩ := hk
  have S : Setting y ⊤ (topCoord y) D := ⟨hc, hn, h20, h24, fun _ _ => rfl, hu, u, w, (h1 u w).2 h⟩
  have := eight S
  simpa only [h2] using this

end EightHinges
