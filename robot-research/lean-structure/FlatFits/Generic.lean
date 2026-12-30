import FlatFits.Loose
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Algebra.Polynomial.Roots

/-!
# Vectors, planes and rotations in general position

For finitely many nonzero vectors: a vector orthogonal to none and parallel to none; a base through
a given ray whose two other rays meet no old ray at a right angle; a rotation that brings no vector
of one finite family orthogonal or parallel to one of another.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FlatFits

theorem exists_perp (u : E) (_ : u ≠ 0) : ∃ v : E, v ≠ 0 ∧ ⟪v, u⟫_ℝ = 0 := by
  by_cases h : u 0 = 0 ∧ u 1 = 0
  · refine ⟨!₂[1, 0, 0], fun q => ?_, by rw [inner_eq]; simp [h.1]⟩
    simpa using congrArg (fun z : E => z 0) q
  · refine ⟨!₂[-u 1, u 0, 0], fun q => h ⟨?_, ?_⟩, by rw [inner_eq]; simp; ring⟩
    · simpa using congrArg (fun z : E => z 1) q
    · simpa using congrArg (fun z : E => z 0) q

/-- If `u` is a multiple of `w` then what is orthogonal to `w` is orthogonal to `u`. -/
theorem orth_of_mul {u v w : E} {r : ℝ} (h : u = r • w) (hv : ⟪v, w⟫_ℝ = 0) : ⟪v, u⟫_ℝ = 0 := by
  rw [h, inner_smul_right, hv, mul_zero]

theorem par_symm {u v : E} (hv : v ≠ 0) (h : ∀ r : ℝ, u ≠ r • v) (r : ℝ) : v ≠ r • u := by
  intro e
  have hr : r ≠ 0 := by rintro rfl; exact hv (by simpa using e)
  exact h r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ hr, one_smul])

open Polynomial in
/-- A polynomial without a term `t⁵` that vanishes at infinitely many places is zero. -/
theorem coeffs_zero {a0 a1 a2 a3 a4 a6 : ℝ}
    (h : {t : ℝ | a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4 + a6 * t ^ 6 = 0}.Infinite) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a6 = 0 := by
  let p : ℝ[X] := C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a6 * X ^ 6
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (h.mono fun t ht => ?_)
    simpa [p, IsRoot] using ht
  have c := fun n => congrArg (fun q : ℝ[X] => q.coeff n) hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p, coeff_X, coeff_X_pow, coeff_C] using c 0
  · simpa [p, coeff_X, coeff_X_pow, coeff_C] using c 1
  · simpa [p, coeff_X, coeff_X_pow, coeff_C] using c 2
  · simpa [p, coeff_X, coeff_X_pow, coeff_C] using c 3
  · simpa [p, coeff_X, coeff_X_pow, coeff_C] using c 4
  · simpa [p, coeff_X, coeff_X_pow, coeff_C] using c 6

/-- Finitely many finite sets of forbidden numbers leave a number. -/
theorem exists_avoid {ι : Type*} (S : Set ι) (hS : S.Finite) (P : ι → ℝ → Prop)
    (h : ∀ i ∈ S, ¬{t | P i t}.Infinite) : ∃ t, ∀ i ∈ S, ¬P i t := by
  have hf : (⋃ i ∈ S, {t | P i t}).Finite := hS.biUnion fun i hi => Set.not_infinite.1 (h i hi)
  obtain ⟨t, ht⟩ := hf.exists_notMem
  refine ⟨t, fun i hi hP => ht ?_⟩
  exact Set.mem_biUnion hi hP

/-- A vector orthogonal to none of finitely many nonzero vectors and parallel to none. -/
theorem exists_generic (S : Set E) (hS : S.Finite) (h0 : ∀ u ∈ S, u ≠ 0) :
    ∃ a : E, a ≠ 0 ∧ ∀ u ∈ S, ⟪a, u⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, u ≠ r • a := by
  -- for each vector add one orthogonal to it
  have hp : ∀ u : E, ∃ v : E, u ≠ 0 → v ≠ 0 ∧ ⟪v, u⟫_ℝ = 0 := fun u => by
    by_cases hu : u = 0
    · exact ⟨0, fun k => absurd hu k⟩
    · exact (exists_perp u hu).imp fun v hv _ => hv
  choose g hg using hp
  let S' : Set E := insert !₂[1, 0, 0] (S ∪ g '' S)
  have h0' : ∀ u ∈ S', u ≠ 0 := by
    rintro u (rfl | hu | ⟨w, hw, rfl⟩)
    · intro q; simpa using congrArg (fun z : E => z 0) q
    · exact h0 u hu
    · exact (hg w (h0 w hw)).1
  obtain ⟨t, ht⟩ := exists_avoid S' ((hS.union (hS.image g)).insert _)
    (fun u t => ⟪(!₂[1, t, t ^ 2] : E), u⟫_ℝ = 0) (fun u hu hinf => by
      refine h0' u hu ?_
      have := coeffs_zero (a0 := u 0) (a1 := u 1) (a2 := u 2) (a3 := 0) (a4 := 0) (a6 := 0)
        (hinf.mono fun t ht => by
          simp only [Set.mem_ofPred_eq, inner_eq] at ht ⊢
          simp at ht; linear_combination ht)
      exact ext3 (by simp [this.1]) (by simp [this.2.1]) (by simp [this.2.2.1]))
  refine ⟨!₂[1, t, t ^ 2], fun q => by simpa using congrArg (fun z : E => z 0) q, fun u hu => ?_⟩
  refine ⟨ht u (Or.inr (Or.inl hu)), fun r e => ?_⟩
  have h1 := ht (g u) (Or.inr (Or.inr ⟨u, hu, rfl⟩))
  have h2 := (hg u (h0 u hu)).2
  rw [e, inner_smul_right, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact h0 u hu (by rw [e, h2, zero_smul])
  · exact h1 (by rw [real_inner_comm]; rwa [← e] at h2)

/-- **A base through a given ray in general position** (math-model 022, "Sufficiency"): the two new
rays are orthogonal to none of the finitely many old vectors that are no multiple of `a`. -/
theorem exists_base (a : E) (ha : a ≠ 0) (S : Set E) (hS : S.Finite)
    (h : ∀ u ∈ S, ∀ r : ℝ, u ≠ r • a) :
    ∃ p q : E, p ≠ 0 ∧ q ≠ 0 ∧ ⟪p, a⟫_ℝ = 0 ∧ ⟪q, a⟫_ℝ = 0 ∧ ⟪p, q⟫_ℝ = 0 ∧
      ∀ u ∈ S, ⟪p, u⟫_ℝ ≠ 0 ∧ ⟪q, u⟫_ℝ ≠ 0 := by
  obtain ⟨b, hb, hba⟩ := exists_perp a ha
  let c : E := !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
  have hca : ⟪c, a⟫_ℝ = 0 := by rw [inner_eq]; simp [c]; ring
  have hcb : ⟪c, b⟫_ℝ = 0 := by rw [inner_eq]; simp [c]; ring
  have hc : c ≠ 0 := by
    intro q
    have c0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [c] using congrArg (fun z : E => z 0) q
    have c1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [c] using congrArg (fun z : E => z 1) q
    have c2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [c] using congrArg (fun z : E => z 2) q
    rw [inner_eq] at hba
    have hn : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 ≠ 0 := fun k => by
      obtain ⟨x, y, z⟩ := sq3 k
      exact ha (ext3 (by simp [x]) (by simp [y]) (by simp [z]))
    refine hb (ext3 ?_ ?_ ?_)
    · refine (mul_eq_zero.1 (?_ : (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * b 0 = 0)).resolve_left hn
      linear_combination a 0 * hba + a 2 * c1 - a 1 * c2
    · refine (mul_eq_zero.1 (?_ : (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * b 1 = 0)).resolve_left hn
      linear_combination a 1 * hba + a 0 * c2 - a 2 * c0
    · refine (mul_eq_zero.1 (?_ : (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * b 2 = 0)).resolve_left hn
      linear_combination a 2 * hba + a 1 * c0 - a 0 * c1
  have hab : ⟪a, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact hba
  have hbc : ⟪b, c⟫_ℝ = 0 := by rw [real_inner_comm]; exact hcb
  have nb : ⟪b, b⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hb
  have nc : ⟪c, c⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hc
  have key : ∀ u ∈ S, ¬(⟪b, u⟫_ℝ = 0 ∧ ⟪c, u⟫_ℝ = 0) := by
    rintro u hu ⟨h1, h2⟩
    obtain ⟨r, hr⟩ := third_line hb hc ha hbc hba hca (w := u) (by rw [real_inner_comm]; exact h1)
      (by rw [real_inner_comm]; exact h2)
    exact h u hu r hr
  obtain ⟨t, ht⟩ := exists_avoid (insert a S) (hS.insert a)
    (fun u t => u ∈ S ∧ (⟪b, u⟫_ℝ + t * ⟪c, u⟫_ℝ) * (⟪b, b⟫_ℝ * ⟪c, u⟫_ℝ - t * (⟪c, c⟫_ℝ * ⟪b, u⟫_ℝ)) = 0)
    (fun u _ hinf => by
      obtain ⟨t0, hu, -⟩ := hinf.nonempty
      have := coeffs_zero (a0 := ⟪b, u⟫_ℝ * (⟪b, b⟫_ℝ * ⟪c, u⟫_ℝ))
        (a1 := ⟪b, b⟫_ℝ * ⟪c, u⟫_ℝ ^ 2 - ⟪c, c⟫_ℝ * ⟪b, u⟫_ℝ ^ 2)
        (a2 := -(⟪c, u⟫_ℝ * (⟪c, c⟫_ℝ * ⟪b, u⟫_ℝ))) (a3 := 0) (a4 := 0) (a6 := 0)
        (hinf.mono fun t ht => by
          simp only [Set.mem_ofPred_eq] at ht ⊢; linear_combination ht.2)
      obtain ⟨z0, z1, -⟩ := this
      refine key u hu ?_
      rcases mul_eq_zero.1 z0 with e | e
      · rw [e] at z1
        refine ⟨e, ?_⟩
        have : ⟪b, b⟫_ℝ * ⟪c, u⟫_ℝ ^ 2 = 0 := by linear_combination z1
        exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left nb)
      · have e := (mul_eq_zero.1 e).resolve_left nb
        rw [e] at z1
        refine ⟨?_, e⟩
        have : ⟪c, c⟫_ℝ * ⟪b, u⟫_ℝ ^ 2 = 0 := by linear_combination -z1
        exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left nc))
  refine ⟨b + t • c, ⟪b, b⟫_ℝ • c - (t * ⟪c, c⟫_ℝ) • b, fun q => ?_, fun q => ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun z => ⟪b, z⟫_ℝ) q
    simp only [inner_add_right, inner_smul_right, hbc, inner_zero_right] at this
    exact nb (by linear_combination this)
  · have := congrArg (fun z => ⟪c, z⟫_ℝ) q
    simp only [inner_sub_right, inner_smul_right, hcb, inner_zero_right] at this
    exact mul_ne_zero nb nc (by linear_combination this)
  · simp [inner_add_left, inner_smul_left, hba, hca]
  · simp [inner_sub_left, inner_smul_left, hba, hca]
  · simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, hbc, hcb]
    simp; ring
  · intro u hu
    have := ht u (Set.mem_insert_of_mem _ hu)
    simp only [hu, true_and, mul_eq_zero, not_or] at this
    refine ⟨?_, ?_⟩
    · simpa [inner_add_left, inner_smul_left] using this.1
    · intro q
      refine this.2 ?_
      simp only [inner_sub_left, inner_smul_left] at q
      simp only [real_inner_self_eq_norm_sq]
      simp at q; linear_combination q

/-- **A rotation in general position**: a half turn `f` such that `f v` is neither orthogonal nor
parallel to `u`, for finitely many nonzero `u` and `v`. -/
theorem exists_rotation (S S' : Set E) (hS : S.Finite) (hS' : S'.Finite) (h0 : ∀ u ∈ S, u ≠ 0)
    (h0' : ∀ v ∈ S', v ≠ 0) :
    ∃ f : E ≃ₗᵢ[ℝ] E, ∀ u ∈ S, ∀ v ∈ S', ⟪u, f v⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, f v ≠ r • u := by
  have hp : ∀ u : E, ∃ v : E, u ≠ 0 → v ≠ 0 ∧ ⟪v, u⟫_ℝ = 0 := fun u => by
    by_cases hu : u = 0
    · exact ⟨0, fun k => absurd hu k⟩
    · exact (exists_perp u hu).imp fun v hv _ => hv
  choose g hg using hp
  let X : Set E := S ∪ g '' S
  have hX : ∀ u ∈ X, u ≠ 0 := by
    rintro u (hu | ⟨w, hw, rfl⟩)
    · exact h0 u hu
    · exact (hg w (h0 w hw)).1
  let w : ℝ → E := fun t => !₂[1, t, t ^ 3]
  obtain ⟨t, ht⟩ := exists_avoid (X ×ˢ S') ((hS.union (hS.image g)).prod hS')
    (fun p t => 2 * (⟪w t, p.2⟫_ℝ * ⟪p.1, w t⟫_ℝ) - ⟪p.1, p.2⟫_ℝ * ⟪w t, w t⟫_ℝ = 0)
    (fun p hp hinf => by
      obtain ⟨u, v⟩ := p
      obtain ⟨hu, hv⟩ := hp
      simp only at hu hv
      obtain ⟨z0, z1, z2, z3, z4, z6⟩ := coeffs_zero
        (a0 := 2 * (u 0 * v 0) - ⟪u, v⟫_ℝ) (a1 := 2 * (u 0 * v 1 + u 1 * v 0))
        (a2 := 2 * (u 1 * v 1) - ⟪u, v⟫_ℝ) (a3 := 2 * (u 0 * v 2 + u 2 * v 0))
        (a4 := 2 * (u 1 * v 2 + u 2 * v 1)) (a6 := 2 * (u 2 * v 2) - ⟪u, v⟫_ℝ)
        (hinf.mono fun t ht => by
          simp only [Set.mem_ofPred_eq, inner_eq, w] at ht ⊢
          simp at ht; linear_combination ht)
      have e := inner_eq u v
      have hs : ⟪u, v⟫_ℝ = 0 := by linear_combination -z0 - z2 - z6 - 2 * e
      rw [hs] at z0 z2 z6
      by_cases u0 : u 0 = 0
      · by_cases u1 : u 1 = 0
        · by_cases u2 : u 2 = 0
          · exact hX u hu (ext3 (by simp [u0]) (by simp [u1]) (by simp [u2]))
          · have v2 : v 2 = 0 := (mul_eq_zero.1 (by linarith : u 2 * v 2 = 0)).resolve_left u2
            rw [u0, v2] at z3; rw [u1, v2] at z4
            exact h0' v hv (ext3 (by simpa [u2] using z3) (by simpa [u2] using z4) (by simp [v2]))
        · have v1 : v 1 = 0 := (mul_eq_zero.1 (by linarith : u 1 * v 1 = 0)).resolve_left u1
          rw [u0, v1] at z1; rw [v1] at z4
          exact h0' v hv (ext3 (by simpa [u1] using z1) (by simp [v1]) (by simpa [u1] using z4))
      · have v0 : v 0 = 0 := (mul_eq_zero.1 (by linarith : u 0 * v 0 = 0)).resolve_left u0
        rw [v0] at z1 z3
        exact h0' v hv (ext3 (by simp [v0]) (by simpa [u0] using z1) (by simpa [u0] using z3)))
  have hw : w t ≠ 0 := fun q => by simpa [w] using congrArg (fun z : E => z 0) q
  have hn : ⟪w t, w t⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hw
  let f : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ {w t}).reflection
  have key : ∀ u ∈ X, ∀ v ∈ S', ⟪u, f v⟫_ℝ ≠ 0 := by
    intro u hu v hv q
    refine ht (u, v) ⟨hu, hv⟩ ?_
    simp only [f, Submodule.reflection_singleton_apply, inner_sub_right, inner_smul_right,
      two_smul, inner_add_right] at q
    have hn' : ‖w t‖ ≠ 0 := norm_ne_zero_iff.2 hw
    simp only [RCLike.ofReal_real_eq_id, id] at q
    field_simp at q
    simp only [real_inner_self_eq_norm_sq]
    linear_combination q
  refine ⟨f, fun u hu v hv => ⟨key u (Or.inl hu) v hv, fun r e => ?_⟩⟩
  exact key (g u) (Or.inr ⟨u, hu, rfl⟩) v hv (orth_of_mul e (hg u (h0 u hu)).2)

end FlatFits
