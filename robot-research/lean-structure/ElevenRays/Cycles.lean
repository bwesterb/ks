import ElevenRays.Main1

/-! # Cyclic products, and an automorphism that changes one sign -/

open scoped InnerProductSpace
open TriangleRules
open CosineField hiding Congruent

namespace ElevenRays

variable {V : Type} {x y : V → E}

/-! ### Cyclic products as products of the entries of a matrix -/

/-- Product of the entries of `g` along a walk. -/
def walk (g : V → V → ℝ) : V → List V → ℝ
  | _, [] => 1
  | a, b :: l => g a b * walk g b l

theorem walkProd_eq {X : V → E} (h : ∀ v, ⟪X v, X v⟫_ℝ = 1) (a : V) (l : List V) : Fields.walkProd X a l = walk (fun v w => ⟪X v, X w⟫_ℝ) a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [Fields.walkProd, walk, ih, h, div_one]

theorem invariant_congruent (h : Congruent x y) (hy : ∀ v, y v ≠ 0) (a : V) (l : List V) : Fields.invariant x a l = Fields.invariant y a l := by
  obtain ⟨L, h⟩ := congruent_symm h
  refine Fields.invariant_congr ⟨L.symm, fun v => ?_⟩ hy a l
  obtain ⟨r, hr, e⟩ := h v
  exact ⟨r, hr, by rw [e, map_smul, L.symm_apply_apply]⟩

/-- A cyclic product in unit inner products. -/
theorem invariant_unit (h0 : ∀ v, x v ≠ 0) (a : V) (l : List V) : Fields.invariant x a l = walk (fun v w => ⟪unit x v, unit x w⟫_ℝ) a (l ++ [a]) := by
  have u0 : ∀ v, unit x v ≠ 0 := fun v => ne_zero_of_one (unit_self (h0 v))
  rw [invariant_congruent (unit_congruent h0) u0, Fields.invariant, walkProd_eq fun v => unit_self (h0 v)]

theorem walk_mem {g : V → V → ℝ} {M : Subfield ℝ} (h : ∀ v w, g v w ∈ M) (a : V) (l : List V) : walk g a l ∈ M := by
  induction l generalizing a with
  | nil => exact M.one_mem
  | cons b l ih => exact M.mul_mem (h a b) (ih b)

theorem walk_sq {g : V → V → ℝ} {M : Subfield ℝ} (h : ∀ v w, g v w ^ 2 ∈ M) (a : V) (l : List V) : walk g a l ^ 2 ∈ M := by
  induction l generalizing a with
  | nil => rw [walk, one_pow]; exact M.one_mem
  | cons b l ih => rw [walk, mul_pow]; exact M.mul_mem (h a b) (ih b)

theorem walk_map {g g' : V → V → ℝ} {M : Subfield ℝ} (h : ∀ v w, g v w ∈ M) (s : M →+* ℝ) (e : ∀ v w, g' v w = s ⟨g v w, h v w⟩) (a : V) (l : List V) :
    walk g' a l = s ⟨walk g a l, walk_mem h a l⟩ := by
  induction l generalizing a with
  | nil => exact (map_one s).symm
  | cons b l ih => rw [walk, ih, e, ← map_mul]; rfl

theorem tri_invariant (h0 : ∀ v, x v ≠ 0) (a b c : V) : SignField.tri (x a) (x b) (x c) = Fields.invariant x a [b, c] := by
  rw [invariant_unit h0, ← unit_tri]; simp [walk, pr, mul_assoc]

theorem cosSq_invariant (h0 : ∀ v, x v ≠ 0) (a b : V) : cosSq (x a) (x b) = Fields.invariant x a [b] := by
  rw [invariant_unit h0, ← unit_sq]; simp only [walk, List.cons_append, List.nil_append, mul_one]; rw [real_inner_comm (unit x a) (unit x b), sq]

/-- `L ⊆ K`: two-step returns. -/
theorem cosField_le_coordField (h0 : ∀ v, x v ≠ 0) : cosField x ≤ Fields.coordField x := by
  refine Subfield.closure_le.2 ?_
  rintro r ⟨v, w, rfl⟩
  exact Subfield.subset_closure ⟨v, [w], cosSq_invariant h0 v w⟩

theorem tri_mem (h0 : ∀ v, x v ≠ 0) (a b c : V) : SignField.tri (x a) (x b) (x c) ∈ Fields.coordField x := Subfield.subset_closure ⟨a, [b, c], tri_invariant h0 a b c⟩

theorem tri_sq (h0 : ∀ v, x v ≠ 0) (a b c : V) : SignField.tri (x a) (x b) (x c) ^ 2 ∈ cosField x := by
  rw [tri_invariant h0, invariant_unit h0]; exact walk_sq (fun v w => by rw [unit_sq]; exact cosSq_mem x v w) _ _

/-! ### An automorphism -/

open Polynomial in
/-- `L(all g i)` for square roots `g i` of numbers of `L`: a number `z` of it with `z² ∈ L`, `z ∉ L`, is sent to `-z` by an embedding in `ℝ` that fixes `L`. -/
theorem exists_sigma {ι : Type} (L : Subfield ℝ) (g : ι → ℝ) (hg : ∀ i, g i ^ 2 ∈ L) {z : ℝ} (hz : ∀ M : Subfield ℝ, L ≤ M → (∀ i, g i ∈ M) → z ∈ M) (z2 : z ^ 2 ∈ L) (zL : z ∉ L) :
    ∃ (M : Subfield ℝ) (_ : L ≤ M) (_ : ∀ i, g i ∈ M) (hz : z ∈ M) (s : M →+* ℝ), (∀ c (hc : c ∈ M), c ∈ L → s ⟨c, hc⟩ = c) ∧ s ⟨z, hz⟩ = -z := by
  let N := IntermediateField.adjoin L (Set.range g)
  have hN : ∀ i, g i ∈ N := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hL : L ≤ N.toSubfield := fun c hc => N.algebraMap_mem ⟨c, hc⟩
  have zN : z ∈ N := hz N.toSubfield hL hN
  have root : ∀ r : ℝ, (h : r ^ 2 ∈ L) → aeval r (X ^ 2 - C (⟨r ^ 2, h⟩ : L)) = 0 := fun r h => by
    simp only [map_sub, map_pow, aeval_X, aeval_C]; exact sub_self _
  have monic : ∀ c : L, (X ^ 2 - C c).Monic := fun c => monic_X_pow_sub_C c two_ne_zero
  have int : ∀ r : ℝ, r ^ 2 ∈ L → IsIntegral L r := fun r h => ⟨_, monic ⟨r ^ 2, h⟩, by rw [← aeval_def]; exact root r h⟩
  have key : ∀ s ∈ Set.range g, IsIntegral L s ∧ ((minpoly L s).map (algebraMap L ℝ)).Splits := by
    rintro _ ⟨i, rfl⟩
    refine ⟨int _ (hg i), ?_⟩
    have d := Polynomial.map_dvd (algebraMap L ℝ) (minpoly.dvd L (g i) (root _ (hg i)))
    refine Splits.of_dvd ?_ ((monic _).map _).ne_zero d
    have e : (X ^ 2 - C (⟨g i ^ 2, hg i⟩ : L)).map (algebraMap L ℝ) = (X - C (g i)) * (X - C (-g i)) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      have : algebraMap L ℝ ⟨g i ^ 2, hg i⟩ = g i ^ 2 := rfl
      rw [this]; simp only [map_neg, map_pow]; ring
    rw [e]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  have mp : minpoly L z = X ^ 2 - C (⟨z ^ 2, z2⟩ : L) := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (int z z2)) (monic _) (minpoly.dvd L z (root z z2)) ?_).symm
    rw [natDegree_X_pow_sub_C]
    exact (minpoly.two_le_natDegree_iff (int z z2)).2 fun ⟨c, hc⟩ => zL (hc ▸ c.2)
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval (K := ℝ) key zN (y := -z) (by
    rw [mp]; simp only [map_sub, map_pow, aeval_X, aeval_C, neg_sq]; exact sub_self _)
  refine ⟨N.toSubfield, hL, hN, zN, ⟨⟨⟨fun c => φ ⟨c.1, c.2⟩, map_one φ⟩, fun a b => map_mul φ ⟨a.1, a.2⟩ ⟨b.1, b.2⟩⟩, map_zero φ, fun a b => map_add φ ⟨a.1, a.2⟩ ⟨b.1, b.2⟩⟩, fun c hc cL => ?_, hφ⟩
  exact φ.commutes ⟨c, cL⟩

end ElevenRays
