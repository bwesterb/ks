import IntegralRank.Statement
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Invariant factors and ranks (057zzax, section 4)

READ THIS.  `factorCount`: for every Smith normal form of the row lattice the rank over a field `K` is the number of factors that are not zero in `K`.  `units`: if the rank over every prime field is the real rank
then every factor is a unit.  `rightInverse`: the integer right inverse.  No geometry, nothing assumed.
-/

open Finset
open EvenBases (mult used)
open ModularRank

namespace IntegralRank

variable {V : Type} [DecidableEq V] {T : Finset (Finset V)}

/-- Reduction of an integer vector to a field. -/
def red (K : Type) [Field K] (z : V → ℤ) : V → K := fun v => (z v : K)

section
variable {K : Type} [Field K]

omit [DecidableEq V] in
theorem red_add (a b : V → ℤ) : red K (a + b) = red K a + red K b := by ext v; simp [red]
omit [DecidableEq V] in
theorem red_smul (r : ℤ) (a : V → ℤ) : red K (r • a) = (r : K) • red K a := by ext v; simp [red]
theorem red_row (t : Finset V) : red K (row ℤ t) = row K t := by ext v; simp only [red, row]; split_ifs <;> simp

omit [DecidableEq V] in
/-- Reduction of a span. -/
theorem red_span (s : Set (V → ℤ)) : Submodule.span K (red K '' (Submodule.span ℤ s : Set (V → ℤ))) = Submodule.span K (red K '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨z, hz, rfl⟩
  change red K z ∈ Submodule.span K (red K '' s)
  induction hz using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => rw [show red K (0 : V → ℤ) = 0 by ext v; simp [red]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [red_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [red_smul]; exact Submodule.smul_mem _ _ ha

theorem span_row (T : Finset (Finset V)) : Submodule.span K (row K '' (T : Set (Finset V))) = Submodule.span K (red K '' (lattice T : Set (V → ℤ))) := by
  rw [lattice, red_span, Set.image_image]; simp only [red_row]

variable [Fintype V]

/-- An integer basis stays a basis over every field. -/
theorem red_basis (b : Module.Basis V ℤ (V → ℤ)) : LinearIndependent K fun i => red K (b i) := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
  have h : Submodule.span K (red K '' (Set.range b)) = ⊤ := by
    rw [← red_span, b.span_eq]
    refine eq_top_iff.2 fun z _ => ?_
    have e : z = ∑ v, z v • red K (Pi.single v 1 : V → ℤ) := by
      ext w; simp [red, Pi.single_apply]
    rw [e]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, rfl⟩)
  rw [← Set.range_comp] at h
  exact h.ge

variable {n : ℕ} (S : Module.Basis.SmithNormalForm (lattice T) V n)

open scoped Classical in
/-- **The rank counts the factors that are not zero in the field.** -/
theorem rank_count : rowRank K T = (univ.filter fun i => (S.a i : K) ≠ 0).card := by
  have e : Submodule.span K (row K '' (T : Set (Finset V))) = Submodule.span K (Set.range fun i : {i // (S.a i : K) ≠ 0} => red K (S.bM (S.f i.1))) := by
    have l : (lattice T : Submodule ℤ (V → ℤ)) = Submodule.span ℤ (Set.range fun i => ((S.bN i : lattice T) : V → ℤ)) := by
      have := congrArg (Submodule.map (lattice T).subtype) S.bN.span_eq
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
      exact this.symm
    rw [span_row, (congrArg (fun L : Submodule ℤ (V → ℤ) => Submodule.span K (red K '' (L : Set (V → ℤ)))) l).trans (red_span _), ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      change red K (S.bN i : V → ℤ) ∈ _
      rw [S.snf, red_smul]
      by_cases a : (S.a i : K) = 0
      · rw [a, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, a⟩, rfl⟩)
    · rintro _ ⟨⟨i, a⟩, rfl⟩
      have : red K (S.bM (S.f i)) = (S.a i : K)⁻¹ • red K (S.bN i : V → ℤ) := by rw [S.snf, red_smul, smul_smul, inv_mul_cancel₀ a, one_smul]
      change red K (S.bM (S.f i)) ∈ _
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [rowRank, e]
  have li := (red_basis (K := K) S.bM).comp (fun i : {i // (S.a i : K) ≠ 0} => S.f i.1) fun i j h => Subtype.ext (S.f.injective h)
  exact (finrank_span_eq_card li).trans (Fintype.card_subtype _)

omit [Fintype V] in
theorem factor_ne (i : Fin n) : S.a i ≠ 0 := fun h => by
  have := S.snf i
  rw [h, zero_smul] at this
  exact S.bN.ne_zero i (Subtype.ext this)

include S in
theorem rank_real : rowRank ℝ T = n := by
  rw [rank_count S, filter_true_of_mem fun i _ => by exact_mod_cast factor_ne S i]; simp

end

/-- **Section 4, ranks.** -/
theorem factorCount : FactorCount := fun _ _ _ _ _ S => ⟨rank_real S, factor_ne S, fun _ _ => rank_count S⟩

variable [Fintype V]

theorem exists_smith (T : Finset (Finset V)) : ∃ n, Nonempty (Module.Basis.SmithNormalForm (lattice T) V n) :=
  ⟨_, ⟨((lattice T).smithNormalForm (Pi.basisFun ℤ V)).2⟩⟩

/-- The minor criterion: the rank over any field is at most the real rank. -/
theorem rank_le (K : Type) [Field K] (T : Finset (Finset V)) : rowRank K T ≤ rowRank ℝ T := by
  obtain ⟨n, ⟨S⟩⟩ := exists_smith T
  rw [rank_real S, rank_count S]; exact (card_le_univ _).trans (by simp)

theorem factor_prime {n : ℕ} (S : Module.Basis.SmithNormalForm (lattice T) V n) {p : ℕ} [Fact p.Prime] (h : rowRank (ZMod p) T = rowRank ℝ T) (i : Fin n) : ¬(p : ℤ) ∣ S.a i := by
  rw [rank_real S, rank_count S] at h
  have : (univ.filter fun i => (S.a i : ZMod p) ≠ 0) = univ := (card_eq_iff_eq_univ _).1 (by rw [Fintype.card_fin]; convert h)
  have m := (mem_filter.1 (this ▸ mem_univ i)).2
  exact fun d => m ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d)

/-- **Equal ranks: all factors are units.** -/
theorem units {n : ℕ} (S : Module.Basis.SmithNormalForm (lattice T) V n) (h : ∀ (p : ℕ) [Fact p.Prime], rowRank (ZMod p) T = rowRank ℝ T) (i : Fin n) : |S.a i| = 1 := by
  by_contra k
  have : (S.a i).natAbs ≠ 1 := fun e => k (by rw [Int.abs_eq_natAbs, e]; rfl)
  obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd this
  have : Fact p.Prime := ⟨hp⟩
  exact factor_prime S (h p) i (Int.natCast_dvd.2 d)

theorem row_mem {t : Finset V} (ht : t ∈ T) : row ℤ t ∈ lattice T := Submodule.subset_span ⟨t, ht, rfl⟩

omit [Fintype V] in
theorem rank_full (K : Type) [Field K] (h : Indep K T) : rowRank K T = T.card := by
  classical
  refine le_antisymm ?_ (card_le_rank subset_rfl h)
  have := finrank_span_finset_le_card (R := K) (T.image (row K))
  rw [coe_image] at this
  exact this.trans card_image_le

/-- Factors one: every integer functional on the lattice extends to all integer vectors. -/
theorem extend {n : ℕ} (S : Module.Basis.SmithNormalForm (lattice T) V n) (u : ∀ i, |S.a i| = 1) (φ : lattice T →ₗ[ℤ] ℤ) : ∃ ψ : (V → ℤ) →ₗ[ℤ] ℤ, ∀ z : lattice T, ψ z = φ z := by
  have sq : ∀ i, S.a i * S.a i = 1 := fun i => by rw [← abs_mul_abs_self, u i, one_mul]
  refine ⟨∑ i, (φ (S.bN i) * S.a i) • (LinearMap.proj (S.f i) ∘ₗ S.bM.equivFun.toLinearMap), ?_⟩
  suffices e : (∑ i, (φ (S.bN i) * S.a i) • (LinearMap.proj (S.f i) ∘ₗ S.bM.equivFun.toLinearMap)) ∘ₗ (lattice T).subtype = φ from fun z => LinearMap.congr_fun e z
  refine S.bN.ext fun j => ?_
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply, LinearMap.smul_apply, S.snf, map_smul, LinearMap.proj_apply, LinearEquiv.coe_coe, Pi.smul_apply,
    Module.Basis.equivFun_self, smul_eq_mul]
  rw [sum_eq_single j (fun i _ ij => by rw [ite_eq_right fun k => ij (S.f.injective k).symm]; ring) (by simp)]
  rw [ite_eq_left rfl]; linear_combination φ (S.bN j) * sq j

omit [Fintype V] in
theorem indep_int (h : Indep ℝ T) : LinearIndependent ℤ fun t : T => row ℤ t.1 := by
  refine Fintype.linearIndependent_iff.2 fun g hg t => ?_
  have := h (fun s => if hs : s ∈ T then (g ⟨s, hs⟩ : ℝ) else 0) (fun v => ?_) t.1 t.2
  · simp only [t.2, dite_true] at this; exact_mod_cast this
  · rw [rel_attach (fun s : T => (g s : ℝ)) v]
    have := congrFun hg v
    rw [Finset.sum_apply] at this
    have k := congrArg (Int.cast : ℤ → ℝ) this
    rw [Int.cast_sum, Pi.zero_apply, Int.cast_zero] at k
    refine Eq.trans (sum_congr rfl fun s _ => ?_) k
    simp only [Pi.smul_apply, row, smul_eq_mul]; push_cast; split_ifs <;> ring

theorem right_of_units {n : ℕ} (S : Module.Basis.SmithNormalForm (lattice T) V n) (u : ∀ i, |S.a i| = 1) (h : Indep ℝ T) :
    ∃ B : V → Finset V → ℤ, ∀ s ∈ T, ∀ t ∈ T, ∑ v ∈ s, B v t = if s = t then 1 else 0 := by
  have li := indep_int h
  have el : Submodule.span ℤ (Set.range fun t : T => row ℤ t.1) = lattice T := by rw [lattice, Set.image_eq_range]; rfl
  let b := (Module.Basis.span li).map (LinearEquiv.ofEq _ _ el)
  have hb : ∀ t : T, ((b t : lattice T) : V → ℤ) = row ℤ t.1 := fun t => by simp [b, Module.Basis.span_apply]
  choose ψ hψ using fun t : T => extend S u (LinearMap.proj t ∘ₗ b.equivFun.toLinearMap)
  refine ⟨fun v t => if ht : t ∈ T then ψ ⟨t, ht⟩ (Pi.single v 1) else 0, fun s hs t ht => ?_⟩
  simp only [ht, dite_true]
  have e : row ℤ s = ∑ v ∈ s, (Pi.single v 1 : V → ℤ) := by ext w; simp [row, Finset.sum_apply, Pi.single_apply]
  rw [← map_sum, ← e, ← hb ⟨s, hs⟩, hψ]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_self, LinearMap.proj_apply, Subtype.mk.injEq]

/-- **The integer right inverse.** -/
theorem rightInverse : RightInverse := fun V _ _ T => by
  constructor
  · intro h
    obtain ⟨n, ⟨S⟩⟩ := exists_smith T
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have r := (h 2 Nat.prime_two).real
    exact right_of_units S (units S fun p hp => by rw [rank_full _ (h p hp.out), rank_full _ r]) r
  · rintro ⟨B, hB⟩ p hp c hc t ht
    have : Fact p.Prime := ⟨hp⟩
    have z : ∑ s ∈ T, c s * ((∑ v ∈ s, B v t : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [← sum_rel T c fun v => (B v t : ZMod p)]
      exact sum_eq_zero fun v _ => by rw [hc, zero_mul]
    rw [sum_congr rfl fun s hs => by rw [hB s hs t ht], sum_eq_single t (fun s _ st => by rw [ite_eq_right st]; simp) (fun k => absurd ht k)] at z
    simpa using z

end IntegralRank
