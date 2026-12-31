import Mathlib

/-! # A derivation of the real numbers that does not kill a given transcendental number (078, section 1)

The text extends `d/dc` by a transcendence basis and implicit differentiation.  Here: `ℝ` is formally smooth over `ℚ[X]`, `X ↦ c`, so the identity of `ℝ` lifts to a ring
homomorphism `ℝ → ℝ[ε]` with `c ↦ c + ε`; its second component is the derivation. -/

open Polynomial TrivSqZeroExt

namespace RamseyTest

/-- **For a transcendental `c` some derivation `D : ℝ → ℝ` has `D c = 1`.** -/
theorem exists_derivation {c : ℝ} (hc : Transcendental ℚ c) : ∃ D : Derivation ℚ ℝ ℝ, D c = 1 := by
  letI a1 : Algebra ℚ[X] ℝ := (aeval c : ℚ[X] →ₐ[ℚ] ℝ).toRingHom.toAlgebra
  have m1 : ∀ p : ℚ[X], algebraMap ℚ[X] ℝ p = aeval c p := fun p => rfl
  have inj : Function.Injective (algebraMap ℚ[X] ℝ) := transcendental_iff_injective.1 hc
  let K := FractionRing ℚ[X]
  letI a2 : Algebra K ℝ := (IsFractionRing.lift inj : K →+* ℝ).toAlgebra
  haveI t1 : IsScalarTower ℚ[X] K ℝ := .of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap inj p).symm
  haveI s1 : Algebra.FormallySmooth ℚ[X] K := .of_isLocalization (nonZeroDivisors ℚ[X])
  haveI s2 : Algebra.FormallySmooth K ℝ := by
    obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' K ℝ
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range v)) ℝ := hv.isAlgebraic_field
    haveI : CharZero K := algebraRat.charZero K
    exact .of_algebraicIndependent_of_isSeparable hv.1
  haveI s3 : Algebra.FormallySmooth ℚ[X] ℝ := .comp ℚ[X] K ℝ
  letI a3 : Algebra ℚ[X] (DualNumber ℝ) := (aeval (inl c + inr 1 : DualNumber ℝ) : ℚ[X] →ₐ[ℚ] DualNumber ℝ).toRingHom.toAlgebra
  have m3 : ∀ p : ℚ[X], algebraMap ℚ[X] (DualNumber ℝ) p = aeval (inl c + inr 1 : DualNumber ℝ) p := fun p => rfl
  let g : DualNumber ℝ →ₐ[ℚ[X]] ℝ := { (fstHom ℚ ℝ ℝ).toRingHom with
    commutes' := fun p => by
      change fstHom ℚ ℝ ℝ (aeval (inl c + inr 1 : DualNumber ℝ) p) = aeval c p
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
  let h := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℚ[X] ℝ) g gs gk
  have hg : ∀ r, (h r).fst = r := fun r => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℚ[X] ℝ) g gs gk r
  let h' : ℝ →ₐ[ℚ] DualNumber ℝ := h.toRingHom.toRatAlgHom
  have hh : ∀ r, h' r = h r := fun _ => rfl
  refine ⟨Derivation.mk' ((sndHom ℝ ℝ).restrictScalars ℚ ∘ₗ h'.toLinearMap) fun p q => ?_, ?_⟩
  · change (h (p * q)).snd = p • (h q).snd + q • (h p).snd
    rw [map_mul, snd_mul, hg, hg]; simp [mul_comm]
  · change (h c).snd = 1
    have : h c = algebraMap ℚ[X] (DualNumber ℝ) X := by
      rw [← h.commutes X, m1, aeval_X]
    rw [this, m3, aeval_X]; simp

end RamseyTest
