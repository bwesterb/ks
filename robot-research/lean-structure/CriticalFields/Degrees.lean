import CriticalFields.MotionMain
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.AlgebraicCard

/-! # The fields on the 36-ray curve: no bound on the degree (049c, end of section 4) -/

open Polynomial hiding X
open TriangleRules CosineField

namespace CriticalFields

theorem mem_gen {K : Subfield ℝ} {r : ℝ} : Subfield.closure {r} ≤ K ↔ r ∈ K := by
  rw [Subfield.closure_le, Set.singleton_subset_iff]; rfl

/-- **One generator, 36 rays, one graph.**  For every real number `θ` (algebraic or not) the graph of
the 36 rays has a position in which every ray is needed and `F` is `ℚ(θ)` or a quadratic extension of it. -/
theorem rays36_over (θ : ℝ) : ∃ x : Fin 36 → E, IsCriticalKS x ∧ orthGraph x = orthGraph start36 ∧
    Subfield.closure {θ} ≤ cosField x ∧
    ((Subfield.closure {θ}).relfinrank (cosField x) = 1 ∨
      (Subfield.closure {θ}).relfinrank (cosField x) = 2) := by
  obtain ⟨-, -, ⟨ε, hε, h⟩, -⟩ := motion36
  obtain ⟨m, hm⟩ := exists_nat_gt (|θ| / ε)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  set t : ℝ := 4/5 + θ / m with ht
  have hn : |t - 4/5| < ε := by
    rw [ht, add_sub_cancel_left, abs_div, abs_of_pos hm0, div_lt_iff₀ hm0]
    rwa [div_lt_iff₀ hε, mul_comm] at hm
  obtain ⟨h1, h2, h3, h4⟩ := h t hn
  have hθ : θ = (t - 4/5) * m := by rw [ht]; field_simp; ring
  have hc : ∀ K : Subfield ℝ, (4/5 : ℝ) ∈ K := fun K => K.div_mem (ofNat_mem K 4) (ofNat_mem K 5)
  have mt : ∀ K : Subfield ℝ, t ∈ K → θ ∈ K := fun K hK => by
    rw [hθ]; exact K.mul_mem (K.sub_mem hK (hc K)) (natCast_mem K m)
  have tm : ∀ K : Subfield ℝ, θ ∈ K → t ∈ K := fun K hK =>
    K.add_mem (hc K) (K.div_mem hK (natCast_mem K m))
  have hle : Subfield.closure {θ} ≤ cosField (motion t) :=
    mem_gen.2 (mt _ (by rw [h4]; exact Subfield.subset_closure (by simp)))
  refine ⟨motion t, h1, h2, hle, ?_⟩
  -- the square root
  set F := Subfield.closure {θ} with hF
  have htF : t ∈ F := tm F (mem_gen.1 le_rfl)
  have two := ofNat_mem F 2
  have num : ∀ a b c : ℕ, (a * t ^ 2 + b * t + c : ℝ) ∈ F := fun a b c =>
    F.add_mem (F.add_mem (F.mul_mem (natCast_mem F a) (F.pow_mem htF 2)) (F.mul_mem (natCast_mem F b) htF))
      (natCast_mem F c)
  have hB : 21 * t ^ 2 + 16 * t + 4 ∈ F := by exact_mod_cast num 21 16 4
  have hA : 15 * t ^ 2 - 4 * t + 2 ∈ F := by
    have := F.sub_mem (num 15 0 2) (F.mul_mem (natCast_mem F 4) htF)
    convert this using 1; push_cast; ring
  have hC : 12 * t ^ 2 + 14 * t + 8 ∈ F := by exact_mod_cast num 12 14 8
  have hD : disc t ∈ F := F.sub_mem (F.pow_mem hB 2) (F.mul_mem (F.mul_mem (ofNat_mem F 4) hA) hC)
  have e : cosField (motion t) = adjoinTwo F √(disc t) 0 := by
    rw [h4]
    apply le_antisymm
    · refine Subfield.closure_le.2 ?_
      rintro r (rfl | rfl)
      · exact le_adjoinTwo F _ _ htF
      · have a := le_adjoinTwo F √(disc t) 0
        exact Subfield.div_mem _ (Subfield.add_mem _ (Subfield.neg_mem _ (a hB))
          (Subfield.subset_closure (by simp))) (Subfield.mul_mem _ (a two) (a hA))
    · refine Subfield.closure_le.2 ?_
      have ha : F ≤ Subfield.closure {t, sOf t} := by rw [← h4]; exact hle
      rintro r (hr | rfl | hr)
      · exact ha hr
      · have : √(disc t) = 2 * (15 * t ^ 2 - 4 * t + 2) * sOf t + (21 * t ^ 2 + 16 * t + 4) := by
          unfold sOf
          rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (lead_pos t).ne')]; ring
        rw [this]
        exact Subfield.add_mem _ (Subfield.mul_mem _ (Subfield.mul_mem _ (ha two) (ha hA))
          (Subfield.subset_closure (by simp))) (ha hB)
      · rw [Set.mem_singleton_iff.1 hr]; exact Subfield.zero_mem _
  by_cases hs : √(disc t) ∈ F
  · left; rw [e]; exact degree_one hs F.zero_mem
  · right; rw [e]
    refine degree_two ?_ hs F.zero_mem
    by_cases h0 : 0 ≤ disc t
    · rw [Real.sq_sqrt h0]; exact hD
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h0)]; norm_num

/-- `2^(1/d)` has degree `d`. -/
theorem degree_root {d : ℕ} (hd : 0 < d) : Module.finrank ℚ (Subfield.closure {(2 : ℝ) ^ (1 / d : ℝ)}) = d := by
  set θ : ℝ := (2 : ℝ) ^ (1 / d : ℝ)
  have hθ : θ ^ d = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [one_div, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  have hm : (Polynomial.X ^ d - C 2 : ℤ[X]).Monic := monic_X_pow_sub_C _ hd.ne'
  have hdeg : (Polynomial.X ^ d - C 2 : ℤ[X]).natDegree = d := natDegree_X_pow_sub_C
  have hE : (Polynomial.X ^ d - C 2 : ℤ[X]).IsEisensteinAt (Ideal.span {2}) := by
    refine ⟨?_, fun {n} hn => ?_, ?_⟩
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · rw [hdeg] at hn
      rw [coeff_sub, coeff_X_pow, ite_eq_right hn.ne, coeff_C, zero_sub, Ideal.neg_mem_iff]
      split_ifs
      · exact Ideal.mem_span_singleton_self _
      · exact Ideal.zero_mem _
    · rw [coeff_sub, coeff_X_pow, ite_eq_right hd.ne, coeff_C_zero, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      norm_num
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two
  have hirr := hE.irreducible hp hm.isPrimitive (by rw [hdeg]; exact hd)
  have hirr' := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr
  have hmap : (Polynomial.X ^ d - C 2 : ℤ[X]).map (algebraMap ℤ ℚ) = Polynomial.X ^ d - C 2 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X]
    rw [show (C 2 : ℤ[X]) = 2 from rfl, Polynomial.map_ofNat]; rfl
  rw [hmap] at hirr'
  have hmp : Polynomial.X ^ d - C 2 = minpoly ℚ θ :=
    minpoly.eq_of_irreducible_of_monic hirr' (by simp [hθ]) (monic_X_pow_sub_C _ hd.ne')
  have hint : IsIntegral ℚ θ := ⟨_, monic_X_pow_sub_C (2 : ℚ) hd.ne', by simp [hθ]⟩
  have hK : Subfield.closure {θ} = (IntermediateField.adjoin ℚ {θ}).toSubfield := by
    apply le_antisymm
    · exact mem_gen.2 (IntermediateField.mem_adjoin_simple_self ℚ θ)
    · have : IntermediateField.adjoin ℚ {θ} ≤ (Subfield.closure {θ}).toIntermediateField
          fun q => by simp :=
        IntermediateField.adjoin_simple_le_iff.2 (mem_gen.1 le_rfl)
      exact this
  have : Module.finrank ℚ (IntermediateField.adjoin ℚ {θ}) = d := by
    rw [IntermediateField.adjoin.finrank hint, ← hmp, natDegree_X_pow_sub_C]
  rw [hK]; exact this

theorem finrank_rel {A B : Subfield ℝ} (h : A ≤ B) :
    Module.finrank ℚ A * A.relfinrank B = Module.finrank ℚ B := by
  rw [Subfield.relfinrank_eq_finrank_of_le h]
  exact Module.finrank_mul_finrank ℚ A (Subfield.extendScalars h)

/-- **No bound on the degree of `F` for one graph on 36 rays**, although every ray is needed. -/
theorem rays36_degree {d : ℕ} (hd : 0 < d) : ∃ x : Fin 36 → E, IsCriticalKS x ∧
    orthGraph x = orthGraph start36 ∧
    (Module.finrank ℚ (cosField x) = d ∨ Module.finrank ℚ (cosField x) = 2 * d) := by
  obtain ⟨x, h1, h2, h3, h4⟩ := rays36_over ((2 : ℝ) ^ (1 / d : ℝ))
  refine ⟨x, h1, h2, ?_⟩
  rw [← finrank_rel h3, degree_root hd]
  rcases h4 with h | h <;> rw [h]
  · left; ring
  · right; ring

/-- `F` can contain transcendental numbers. -/
theorem rays36_transcendental : ∃ x : Fin 36 → E, IsCriticalKS x ∧
    orthGraph x = orthGraph start36 ∧ ∃ r ∈ cosField x, Transcendental ℚ r := by
  obtain ⟨θ, hθ⟩ := (Set.nonempty_compl (s := {r : ℝ | IsAlgebraic ℚ r})).2 fun h => by
    have := (Algebraic.countable ℚ ℝ); rw [h] at this; exact Set.not_countable_univ this
  obtain ⟨x, h1, h2, h3, -⟩ := rays36_over θ
  exact ⟨x, h1, h2, θ, mem_gen.1 h3, hθ⟩

end CriticalFields
