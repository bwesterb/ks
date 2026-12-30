import CosineField.Statement

/-! # Coordinates, and the rescaling to inner products in `F` -/

open scoped InnerProductSpace
open TriangleRules

namespace CosineField

variable {V : Type}

/-! ### Pure algebra: any number of coordinates, any field `L` of characteristic not 2 -/

section Algebra
variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L] {F : Subfield L} {X : V → ι → L}

/-- Products of two coordinates, compared with those of a ray `u`. -/
theorem prod_mem (h2 : (2 : L) ≠ 0) (hsq : ∀ v j, X v j ^ 2 ∈ F)
    (hin : ∀ v w, (∑ i, X v i * X w i) ^ 2 ∈ F)
    (hp : ∀ j k, j ≠ k → ∃ h, X h j ≠ 0 ∧ X h k ≠ 0 ∧ ∀ i, i ≠ j → i ≠ k → X h i = 0)
    (u v : V) (j k : ι) : (X v j * X u j) * (X v k * X u k) ∈ F := by
  by_cases hjk : j = k
  · subst hjk
    have := F.mul_mem (hsq v j) (hsq u j)
    convert this using 1; ring
  obtain ⟨h, h1, h2', h3⟩ := hp j k hjk
  have two : (2 : L) ∈ F := by simp
  have key : ∀ w, X w j * X w k * (X h j * X h k) ∈ F := by
    intro w
    have e : ∑ i, X w i * X h i = X w j * X h j + X w k * X h k := by
      rw [← Finset.sum_pair (f := fun i => X w i * X h i) hjk]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [h3 i hi.1 hi.2, mul_zero]
    have m := hin w h
    rw [e] at m
    have m' := F.div_mem (F.sub_mem (F.sub_mem m (F.mul_mem (hsq w j) (hsq h j)))
      (F.mul_mem (hsq w k) (hsq h k))) two
    convert m' using 1
    field_simp; ring
  have m := F.div_mem (F.mul_mem (key v) (key u)) (F.mul_mem (hsq h j) (hsq h k))
  convert m using 1
  field_simp

/-- **Rescaling.**  All inner products lie in `F` after a change of lengths. -/
theorem scale_exists (h2 : (2 : L) ≠ 0) (hsq : ∀ v j, X v j ^ 2 ∈ F)
    (hin : ∀ v w, (∑ i, X v i * X w i) ^ 2 ∈ F)
    (hp : ∀ j k, j ≠ k → ∃ h, X h j ≠ 0 ∧ X h k ≠ 0 ∧ ∀ i, i ≠ j → i ≠ k → X h i = 0)
    (u : V) (hu : ∀ i, X u i ≠ 0) (h0 : ∀ v, ∃ i, X v i ≠ 0) :
    ∃ l : V → L, (∀ v, l v ≠ 0) ∧ ∀ v w, l v * l w * ∑ i, X v i * X w i ∈ F := by
  choose k hk using h0
  refine ⟨fun v => X v (k v) * X u (k v), fun v => mul_ne_zero (hk v) (hu _), fun v w => ?_⟩
  rw [Finset.mul_sum]
  refine F.sum_mem fun i _ => ?_
  have m := F.div_mem (F.mul_mem (prod_mem h2 hsq hin hp u v i (k v))
    (prod_mem h2 hsq hin hp u w i (k w))) (hsq u i)
  convert m using 1
  have := hu i
  field_simp

end Algebra

/-! ### Coordinates in an orthogonal frame -/

theorem IsAxes.orthonormal {e : Fin 3 → E} (he : IsAxes e) :
    Orthonormal ℝ (fun i => ‖e i‖⁻¹ • e i) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (he.ne_zero i))]
  · simp only [real_inner_smul_left, real_inner_smul_right, he.orth i j hij, mul_zero]

/-- The orthonormal basis of a frame. -/
theorem IsAxes.basis {e : Fin 3 → E} (he : IsAxes e) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, ∀ i, b i = ‖e i‖⁻¹ • e i := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E)
    (ι := Fin 3) (by simp) (v := fun i => ‖e i‖⁻¹ • e i) (s := Set.univ)
    (he.orthonormal.comp _ Subtype.val_injective)
  exact ⟨b, fun i => hb i (Set.mem_univ i)⟩

theorem coord_eq {e : Fin 3 → E} {b : OrthonormalBasis (Fin 3) ℝ E}
    (hb : ∀ i, b i = ‖e i‖⁻¹ • e i) (p : E) (i : Fin 3) : coord e p i = ⟪p, b i⟫_ℝ := by
  rw [hb, real_inner_smul_right, coord, div_eq_inv_mul]

theorem IsAxes.inner {e : Fin 3 → E} (he : IsAxes e) (p q : E) :
    ⟪p, q⟫_ℝ = ∑ i, coord e p i * coord e q i := by
  obtain ⟨b, hb⟩ := he.basis
  simp only [coord_eq hb]
  rw [← b.sum_inner_mul_inner p q]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm q]

theorem IsAxes.exists_ne {e : Fin 3 → E} (he : IsAxes e) {p : E} (hp : p ≠ 0) :
    ∃ i, coord e p i ≠ 0 := by
  by_contra h
  push Not at h
  apply hp
  rw [← inner_self_eq_zero (𝕜 := ℝ), he.inner]
  simp [h]

/-- A vector with one nonzero coordinate only is a multiple of that axis. -/
theorem IsAxes.eq_smul {e : Fin 3 → E} (he : IsAxes e) {p : E} {l : Fin 3}
    (h : ∀ n, n ≠ l → coord e p n = 0) : ∃ r : ℝ, p = r • e l := by
  obtain ⟨B, hB⟩ := he.basis
  refine ⟨coord e p l * ‖e l‖⁻¹, ?_⟩
  have := B.sum_repr p
  rw [Finset.sum_eq_single l] at this
  · rw [B.repr_apply_apply, real_inner_comm, ← coord_eq hB, hB, smul_smul] at this
    exact this.symm
  · intro n _ hn
    rw [B.repr_apply_apply, real_inner_comm, ← coord_eq hB, h n hn, zero_smul]
  · simp

theorem coord_sq {e : Fin 3 → E} (p : E) (i : Fin 3) :
    (coord e p i / ‖p‖) ^ 2 = cosSq p (e i) := by
  unfold coord cosSq; rw [div_div, div_pow, mul_pow, mul_comm (‖e i‖ ^ 2)]

theorem cosSq_mem (x : V → E) (v w : V) : cosSq (x v) (x w) ∈ cosField x :=
  Subfield.subset_closure ⟨v, w, rfl⟩

/-! ### The rescaling theorem -/

/-- After a change of lengths all inner products of `x` lie in `F`. -/
def Scaled (x : V → E) (F : Subfield ℝ) : Prop :=
  ∃ l : V → ℝ, (∀ v, l v ≠ 0) ∧ ∀ v w, l v * l w * ⟪x v, x w⟫_ℝ ∈ F

theorem fin3_third : ∀ j k : Fin 3, j ≠ k → ∃ i, j ≠ i ∧ k ≠ i ∧ ∀ m, m ≠ j → m ≠ k → m = i := by
  decide

theorem Skeleton.scaled {x : V → E} (s : Skeleton x) (h0 : ∀ v, x v ≠ 0) :
    Scaled x (cosField x) := by
  have n0 : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (h0 v)
  have gram : ∀ v w, ∑ i, coord (x ∘ s.a) (x v) i / ‖x v‖ * (coord (x ∘ s.a) (x w) i / ‖x w‖) =
      ⟪x v, x w⟫_ℝ / (‖x v‖ * ‖x w‖) := by
    intro v w
    rw [s.axes.inner, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [div_mul_div_comm]
  obtain ⟨l, hl, hF⟩ := scale_exists (F := cosField x)
    (X := fun v i => coord (x ∘ s.a) (x v) i / ‖x v‖) two_ne_zero
    (fun v j => by rw [coord_sq]; exact cosSq_mem x v (s.a j))
    (fun v w => by rw [gram, div_pow, mul_pow]; exact cosSq_mem x v w)
    (fun j k hjk => by
      obtain ⟨i, h1, h2, h3⟩ := fin3_third j k hjk
      exact ⟨s.h i, div_ne_zero (s.ne i j h1) (n0 _), div_ne_zero (s.ne i k h2) (n0 _),
        fun m m1 m2 => by rw [h3 m m1 m2, s.zero, zero_div]⟩)
    s.u (fun i => div_ne_zero (s.inter i) (n0 _))
    (fun v => (s.axes.exists_ne (h0 v)).imp fun i hi => div_ne_zero hi (n0 _))
  refine ⟨fun v => l v / ‖x v‖, fun v => div_ne_zero (hl v) (n0 v), fun v w => ?_⟩
  have := hF v w
  rw [gram] at this
  convert this using 1
  field_simp

end CosineField
