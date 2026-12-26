import Mathlib.Tactic
import Mathlib.LinearAlgebra.CrossProduct
import Ring.Statement

/-! Orthonormal frames in ℝ³ and the coordinates they give. -/

open Matrix

namespace Ring

theorem dot_self_pos {v : V} (h : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have h0 : v ⬝ᵥ v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [h0]
  by_contra hc
  apply h
  have e0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have e1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have e2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  ext i; fin_cases i <;> simp [e0, e1, e2]

/-- A positive multiple of unit length. -/
theorem exists_unit {v : V} (h : v ≠ 0) : ∃ t : ℝ, 0 < t ∧ (t • v) ⬝ᵥ (t • v) = 1 := by
  have hp := dot_self_pos h
  refine ⟨1 / Real.sqrt (v ⬝ᵥ v), by positivity, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have := Real.mul_self_sqrt hp.le
  have hs : Real.sqrt (v ⬝ᵥ v) ≠ 0 := by positivity
  field_simp
  nlinarith

/-- Three orthonormal vectors. -/
structure Frame where
  r : V
  a : V
  e : V
  rr : r ⬝ᵥ r = 1
  aa : a ⬝ᵥ a = 1
  ee : e ⬝ᵥ e = 1
  ra : r ⬝ᵥ a = 0
  re : r ⬝ᵥ e = 0
  ae : a ⬝ᵥ e = 0

namespace Frame
variable (F : Frame)

/-- Every vector is the sum of its three components. -/
theorem expand (v : V) : v = (v ⬝ᵥ F.r) • F.r + (v ⬝ᵥ F.a) • F.a + (v ⬝ᵥ F.e) • F.e := by
  obtain ⟨r, a, e, rr, aa, ee, ra, re, ae⟩ := F
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![r, a, e]
  have h1 : M * Mᵀ = 1 := by
    ext i j
    have : (M * Mᵀ) i j = M i ⬝ᵥ M j := by
      simp [Matrix.mul_apply, dotProduct]
    rw [this]
    fin_cases i <;> fin_cases j <;> simp [M] <;>
      first
        | exact rr | exact aa | exact ee | exact ra | exact re | exact ae
        | exact (dotProduct_comm _ _).trans ra | exact (dotProduct_comm _ _).trans re
        | exact (dotProduct_comm _ _).trans ae
  have h2 : Mᵀ * M = 1 := mul_eq_one_comm.mp h1
  have key : ∀ i j, r i * r j + a i * a j + e i * e j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    rw [← h2]
    simp [Matrix.mul_apply, Fin.sum_univ_three, M]
  have k00 := key 0 0; have k01 := key 0 1; have k02 := key 0 2
  have k10 := key 1 0; have k11 := key 1 1; have k12 := key 1 2
  have k20 := key 2 0; have k21 := key 2 1; have k22 := key 2 2
  simp at k00 k01 k02 k10 k11 k12 k20 k21 k22
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
  · linear_combination (-(v 0)) * k00 - (v 1) * k01 - (v 2) * k02
  · linear_combination (-(v 0)) * k10 - (v 1) * k11 - (v 2) * k12
  · linear_combination (-(v 0)) * k20 - (v 1) * k21 - (v 2) * k22

/-- The inner product in the coordinates of the frame. -/
theorem parseval (v w : V) :
    v ⬝ᵥ w = (v ⬝ᵥ F.r) * (w ⬝ᵥ F.r) + (v ⬝ᵥ F.a) * (w ⬝ᵥ F.a) + (v ⬝ᵥ F.e) * (w ⬝ᵥ F.e) := by
  conv_lhs => rw [F.expand v]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm F.r w,
    dotProduct_comm F.a w, dotProduct_comm F.e w]

/-- The same frame with the third vector reversed. -/
def flip : Frame where
  r := F.r
  a := F.a
  e := -F.e
  rr := F.rr
  aa := F.aa
  ee := by simp [F.ee]
  ra := F.ra
  re := by simp [F.re]
  ae := by simp [F.ae]

end Frame

/-- Two orthogonal nonzero vectors can be scaled by positive factors to the first two
vectors of a frame. -/
theorem exists_frame {r a : V} (hr : r ≠ 0) (ha : a ≠ 0) (h : r ⬝ᵥ a = 0) :
    ∃ (F : Frame) (s t : ℝ), 0 < s ∧ 0 < t ∧ F.r = s • r ∧ F.a = t • a := by
  obtain ⟨s, hs, h1⟩ := exists_unit hr
  obtain ⟨t, ht, h2⟩ := exists_unit ha
  have h3 : (s • r) ⬝ᵥ (t • a) = 0 := by simp [h]
  refine ⟨⟨s • r, t • a, crossProduct (s • r) (t • a), h1, h2, ?_, h3, ?_, ?_⟩, s, t, hs, ht, rfl, rfl⟩
  · rw [cross_dot_cross, h1, h2, h3, dotProduct_comm, h3]; ring
  · exact dot_self_cross _ _
  · exact dot_cross_self _ _

end Ring
