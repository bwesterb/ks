import Hinges.Statement

/-! # Vectors in three-space over an ordered field, and a derivation on their coordinates -/

open Matrix

namespace Hinges

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- `a × (b × c) = (a·c) b - (a·b) c`. -/
theorem bac (a b c : Fin 3 → F) : a ⨯₃ (b ⨯₃ c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

theorem cross_dot (p a b : Fin 3 → F) : (p ⨯₃ a) ⬝ᵥ b = p ⬝ᵥ (a ⨯₃ b) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

theorem dot_cross (p a b : Fin 3 → F) : a ⬝ᵥ (p ⨯₃ b) = -(p ⬝ᵥ (a ⨯₃ b)) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

theorem cross_swap (a b : Fin 3 → F) : a ⨯₃ b = -(b ⨯₃ a) := by
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

theorem cross_norm (a b : Fin 3 → F) : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- Only the zero vector has length zero. -/
theorem eq_zero_of_dot_self {a : Fin 3 → F} (h : a ⬝ᵥ a = 0) : a = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  have h0 : a 0 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]
  have h1 : a 1 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]
  have h2 : a 2 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]
  ext i; fin_cases i <;> simpa

/-- A vector parallel to a unit vector is a multiple of it. -/
theorem eq_smul_of_cross {a q : Fin 3 → F} (ha : a ⬝ᵥ a = 1) (h : a ⨯₃ q = 0) : q = (a ⬝ᵥ q) • a := by
  have := bac a a q
  rw [h, ha, one_smul] at this
  have h0 : a ⨯₃ (0 : Fin 3 → F) = 0 := by simp
  rw [h0] at this
  exact (sub_eq_zero.1 this.symm).symm

/-- A vector parallel to two vectors that are not parallel is zero. -/
theorem eq_zero_of_cross {a b q : Fin 3 → F} (h1 : q ⨯₃ a = 0) (h2 : q ⨯₃ b = 0) (hab : a ⨯₃ b ≠ 0) : q = 0 := by
  by_contra hq
  have hqq : q ⬝ᵥ q ≠ 0 := fun h => hq (eq_zero_of_dot_self h)
  have e1 := bac q q a
  have e2 := bac q q b
  have h0 : q ⨯₃ (0 : Fin 3 → F) = 0 := by simp
  rw [h1, h0] at e1
  rw [h2, h0] at e2
  have ea : a = ((q ⬝ᵥ a) / (q ⬝ᵥ q)) • q := by
    have : (q ⬝ᵥ q) • a = (q ⬝ᵥ a) • q := (sub_eq_zero.1 e1.symm).symm
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hqq, one_smul]
  have eb : b = ((q ⬝ᵥ b) / (q ⬝ᵥ q)) • q := by
    have : (q ⬝ᵥ q) • b = (q ⬝ᵥ b) • q := (sub_eq_zero.1 e2.symm).symm
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hqq, one_smul]
  apply hab
  rw [ea, eb]
  simp [cross_self]

/-- Expansion in an orthonormal frame `a`, `b`, `a × b`. -/
theorem frame {a b : Fin 3 → F} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) (v : Fin 3 → F) :
    v = (v ⬝ᵥ a) • a + (v ⬝ᵥ b) • b + (v ⬝ᵥ (a ⨯₃ b)) • (a ⨯₃ b) := by
  have hz : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = 1 := by rw [cross_norm, ha, hb, hab]; ring
  have e1 := bac (a ⨯₃ b) v (a ⨯₃ b)
  have e2 := bac v a b
  have e3 : (a ⨯₃ b) ⨯₃ a = b := by
    rw [cross_swap, bac, ha, hab]; simp
  have e4 : (a ⨯₃ b) ⨯₃ b = -a := by
    rw [cross_swap, bac, hb, dotProduct_comm b a, hab]; simp
  rw [hz, one_smul, e2, map_sub, map_smul, map_smul, e3, e4, dotProduct_comm (a ⨯₃ b) v, smul_neg,
    sub_neg_eq_add] at e1
  have h3 : v = ((v ⬝ᵥ b) • b + (v ⬝ᵥ a) • a) + (v ⬝ᵥ (a ⨯₃ b)) • (a ⨯₃ b) := by rw [e1]; abel
  calc v = ((v ⬝ᵥ b) • b + (v ⬝ᵥ a) • a) + (v ⬝ᵥ (a ⨯₃ b)) • (a ⨯₃ b) := h3
    _ = _ := by abel

/-- A rotation moving two orthonormal vectors as prescribed. -/
theorem rot_exists {a b a' b' : Fin 3 → F} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0)
    (haa : a ⬝ᵥ a' = 0) (hbb : b ⬝ᵥ b' = 0) (h : a' ⬝ᵥ b + a ⬝ᵥ b' = 0) :
    (a ⨯₃ a' + (b' ⬝ᵥ (a ⨯₃ b)) • a) ⨯₃ a = a' ∧ (a ⨯₃ a' + (b' ⬝ᵥ (a ⨯₃ b)) • a) ⨯₃ b = b' := by
  have e1 : (a ⨯₃ a') ⨯₃ a = a' := by
    rw [cross_swap, bac, ha, haa]; simp
  have e2 : (a ⨯₃ a') ⨯₃ b = (a ⬝ᵥ b') • a := by
    rw [cross_swap, bac, dotProduct_comm b a, hab, dotProduct_comm b a']
    have : a' ⬝ᵥ b = -(a ⬝ᵥ b') := by linear_combination h
    rw [this]; simp
  constructor
  · rw [map_add, LinearMap.add_apply, e1, map_smul, LinearMap.smul_apply, cross_self]; simp
  · rw [map_add, LinearMap.add_apply, e2, map_smul, LinearMap.smul_apply]
    have := frame ha hb hab b'
    rw [dotProduct_comm b' b, hbb, zero_smul, add_zero, dotProduct_comm b' a] at this
    exact this.symm

/-! ### The derivation -/

variable (D : Derivation ℤ F F)

theorem D_dot (a b : Fin 3 → F) : D (a ⬝ᵥ b) = Dv D a ⬝ᵥ b + a ⬝ᵥ Dv D b := by
  simp only [dotProduct, Fin.sum_univ_three, map_add, Derivation.leibniz, Dv, smul_eq_mul]; ring

theorem Dv_cross (a b : Fin 3 → F) : Dv D (a ⨯₃ b) = Dv D a ⨯₃ b + a ⨯₃ Dv D b := by
  ext i; fin_cases i <;> simp [cross_apply, Dv, Derivation.leibniz] <;> ring

theorem Dv_smul (s : F) (a : Fin 3 → F) : Dv D (s • a) = D s • a + s • Dv D a := by
  ext i; simp [Dv, Derivation.leibniz]; ring

theorem Dv_add (a b : Fin 3 → F) : Dv D (a + b) = Dv D a + Dv D b := by
  ext i; simp [Dv]

/-- The derivative of a unit vector is orthogonal to it. -/
theorem dot_Dv_self {a : Fin 3 → F} (ha : a ⬝ᵥ a = 1) : a ⬝ᵥ Dv D a = 0 := by
  have := D_dot D a a
  rw [ha, dotProduct_comm (Dv D a) a] at this
  have h1 : D (1 : F) = 0 := by simp
  rw [h1] at this
  linarith

/-- Two vectors moved by the same rotation keep their inner product. -/
theorem D_dot_rot {a b p : Fin 3 → F} (ha : Dv D a = p ⨯₃ a) (hb : Dv D b = p ⨯₃ b) : D (a ⬝ᵥ b) = 0 := by
  rw [D_dot, ha, hb, cross_dot, dot_cross]; ring

end Hinges
