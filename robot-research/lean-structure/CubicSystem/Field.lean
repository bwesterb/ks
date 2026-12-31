import CubicSystem.Rigidity
import CriticalFields.Degrees
import RealEmbeddings.Rigid
import Fields.RationalSystem
import Mathlib.Algebra.CubicDiscriminant

/-! # The field of the squared cosines is exactly `ℚ(∛2)`; the general theorems on rigid systems apply -/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings Polynomial

namespace CubicSystem

theorem val_mem {F : Subfield ℝ} (h : t ∈ F) (x : Cub) : val t x ∈ F :=
  add_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) h)) (mul_mem (intCast_mem _ _) (pow_mem h 2))

/-- The squared cosine of `p₀` and `e₁`. -/
theorem cos_p_e : cosSq (ray (p 0)) (ray (e 1)) = 1 / (1 + t ^ 2) := by
  unfold cosSq
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_ray, inner_ray, inner_ray]
  have h : ∀ k (m : Fin 3), model t (k, 0) m = val t (seed k m) := fun k m => by simp [model, coef]
  have h' : ∀ m : Fin 3, model t (e 1) m = val t (seed 0 (m - 1)) := fun m => rfl
  simp only [Fin.sum_univ_three, h, h']
  simp [val, seed, show (2 : Fin 3) - 1 = 1 from rfl, show (0 : Fin 3) - 1 = 2 from rfl]
  ring

/-- **The field of the squared cosines is `ℚ(t)`.** -/
theorem field_eq : cosField ray = Subfield.closure {t} := by
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    have h : t ∈ Subfield.closure {t} := Subfield.subset_closure rfl
    rintro _ ⟨v, w, rfl⟩
    show cosSq (ray v) (ray w) ∈ Subfield.closure {t}
    unfold cosSq
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_ray, inner_ray, inner_ray, model_dot t_cube, model_dot t_cube,
      model_dot t_cube]
    exact div_mem (pow_mem (val_mem h _) 2) (mul_mem (val_mem h _) (val_mem h _))
  · refine Subfield.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have m := cosSq_mem ray (p 0) (e 1)
    rw [cos_p_e] at m
    have n : (1 + t ^ 2) ≠ 0 := by positivity
    have m2 : t ^ 2 ∈ cosField ray := by
      have := sub_mem (inv_mem m) (one_mem (cosField ray))
      rwa [one_div, inv_inv, add_sub_cancel_left] at this
    have e : t = 2 / t ^ 2 := by
      have := t_pos.ne'
      field_simp; exact t_cube
    show t ∈ cosField ray
    rw [e]; exact div_mem (ofNat_mem _ 2) m2

theorem degree : Module.finrank ℚ (cosField ray) = 3 := by
  rw [field_eq]; exact CriticalFields.degree_root (d := 3) (by norm_num)

/-- The minimal polynomial of `t` is `X³ - 2`, with discriminant `-108 = -3 · 6²`. -/
theorem minpoly_t : minpoly ℚ t = X ^ 3 - Polynomial.C 2 ∧ (⟨1, 0, 0, -2⟩ : Cubic ℚ).toPoly = X ^ 3 - Polynomial.C 2 ∧
    (⟨1, 0, 0, -2⟩ : Cubic ℚ).discr = -108 := by
  refine ⟨minpoly_eq t_cube, ?_, by norm_num [Cubic.discr]⟩
  simp [Cubic.toPoly, sub_eq_add_neg]

/-! ### The theorems of `RealEmbeddings` on rigid systems -/

/-- The cyclic symmetry as an automorphism of the graph of right angles. -/
def rotAut : orthGraph ray ≃g orthGraph ray where
  toFun := rot
  invFun v := (v.1, v.2 - 1)
  left_inv v := by simp [rot]
  right_inv v := by simp [rot]
  map_rel_iff' := by
    intro v w
    simp only [Equiv.coe_fn_mk, orthGraph_adj_iff]
    refine ⟨fun h => ?_, rot_listed _ _ _ _⟩
    have h2 := rot_listed _ _ _ _ (rot_listed _ _ _ _ h)
    have e : ∀ v : Ray, rot (rot (rot v)) = v := by rintro ⟨k, i⟩; simp only [rot]; congr 1; revert i; decide
    exact e v ▸ e w ▸ h2

/-- `F` has one real embedding; the graph has a number of automorphisms divisible by 3 that divides 24. -/
theorem consequences : NumberField (cosField ray) ∧ (∀ σ : cosField ray →+* ℝ, σ = (cosField ray).subtype) ∧
    3 ∣ Nat.card (orthGraph ray ≃g orthGraph ray) ∧ Nat.card (orthGraph ray ≃g orthGraph ray) ∣ 24 := by
  refine ⟨rigid.numberField isKS, rigid.unique_embedding isKS, ?_, rigid.card_aut isKS⟩
  have o : orderOf rotAut = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime ?_ ?_
    · ext v : 1
      show rot (rot (rot v)) = v
      obtain ⟨k, i⟩ := v; simp only [rot]; congr 1; revert i; decide
    · intro h
      have : rot (e 0) = e 0 := congrArg (fun f : orthGraph ray ≃g orthGraph ray => f (e 0)) h
      exact absurd this (by decide)
  exact o ▸ orderOf_dvd_natCard _

/-- **No whole-number coordinates**: a rigid system need not have them; its field is not totally real. -/
theorem no_integer_coordinates (z : Ray → Fin 3 → ℤ) : ¬Fields.IntegerCoordinates ray z := by
  rintro ⟨L, h⟩
  have rat : cosField ray ≤ (algebraMap ℚ ℝ).fieldRange := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨v, w, rfl⟩
    have c : Congruent ray fun v => Fields.intRay (z v) := ⟨L, fun v => by
      obtain ⟨-, r, hr, e⟩ := h v
      exact ⟨r⁻¹, inv_ne_zero hr, by rw [e, smul_smul, inv_mul_cancel₀ hr, one_smul]⟩⟩
    rw [← c.cosSq v w]
    unfold cosSq
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, Fields.inner_intRay, Fields.inner_intRay, Fields.inner_intRay]
    exact div_mem (pow_mem (intCast_mem _ _) 2) (mul_mem (intCast_mem _ _) (intCast_mem _ _))
  have ht : t ∈ cosField ray := by rw [field_eq]; exact Subfield.subset_closure rfl
  obtain ⟨a, ha⟩ := rat ht
  have : (a : ℝ) ^ 3 = 2 := by rw [← t_cube, ← ha]; rfl
  exact (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_three).1 irr a (by exact_mod_cast this)

end CubicSystem
