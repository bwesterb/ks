import ThreeContacts.Statement
import Mathlib.Tactic

/-! Small facts on the cross product over a field. -/

open Matrix

namespace ThreeContacts

variable {K : Type*} [Field K]

theorem dot3 (v w : Fin 3 → K) : v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [dotProduct, Fin.sum_univ_three]

theorem ext3 {v w : Fin 3 → K} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  funext i; fin_cases i <;> assumption

/-- Parallel vectors. -/
theorem of_cross {x u : Fin 3 → K} (hx : x ≠ 0) (h : x ⨯₃ u = 0) : ∃ r : K, u = r • x := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [cross_apply] at h0 h1 h2
  by_cases a : x 0 = 0
  · by_cases b : x 1 = 0
    · have c : x 2 ≠ 0 := fun c => hx (ext3 a b c)
      refine ⟨u 2 / x 2, ext3 ?_ ?_ ?_⟩ <;> simp <;> field_simp
      · linear_combination h1
      · linear_combination -h0
    · refine ⟨u 1 / x 1, ext3 ?_ ?_ ?_⟩ <;> simp <;> field_simp
      · linear_combination -h2
      · linear_combination h0
  · refine ⟨u 0 / x 0, ext3 ?_ ?_ ?_⟩ <;> simp <;> field_simp
    · linear_combination h2
    · linear_combination -h1

theorem cross_smul_self (r : K) (x : Fin 3 → K) : x ⨯₃ (r • x) = 0 := by simp

/-- A vector orthogonal to `x` and `y` is parallel to `x × y`. -/
theorem perp2 {x y u : Fin 3 → K} (h : x ⨯₃ y ≠ 0) (hx : u ⬝ᵥ x = 0) (hy : u ⬝ᵥ y = 0) :
    ∃ r : K, u = r • (x ⨯₃ y) := by
  refine of_cross h ?_
  rw [dot3] at hx hy
  refine ext3 ?_ ?_ ?_ <;> simp [cross_apply]
  · linear_combination y 0 * hx - x 0 * hy
  · linear_combination y 1 * hx - x 1 * hy
  · linear_combination y 2 * hx - x 2 * hy

/-- Two nonzero vectors orthogonal to `x` and `y` are parallel. -/
theorem perp2' {x y u v : Fin 3 → K} (h : x ⨯₃ y ≠ 0) (hx : u ⬝ᵥ x = 0) (hy : u ⬝ᵥ y = 0)
    (vx : v ⬝ᵥ x = 0) (vy : v ⬝ᵥ y = 0) : u ⨯₃ v = 0 := by
  obtain ⟨r, rfl⟩ := perp2 h hx hy
  obtain ⟨s, rfl⟩ := perp2 h vx vy
  simp

/-- `x` and `y` not parallel, both orthogonal to `w`: every vector orthogonal to `w` is a
combination of them. -/
theorem comb {x y w u : Fin 3 → K} (h : x ⨯₃ y ≠ 0) (hw : w ≠ 0) (hx : x ⬝ᵥ w = 0) (hy : y ⬝ᵥ w = 0)
    (hu : u ⬝ᵥ w = 0) : ∃ r s : K, u = r • x + s • y := by
  have key : ∀ p q : Fin 3 → K, p ⬝ᵥ w = 0 → q ⬝ᵥ w = 0 → ∃ k : K, p ⨯₃ q = k • w := fun p q hp hq => by
    refine of_cross hw ?_
    rw [dot3] at hp hq
    refine ext3 ?_ ?_ ?_ <;> simp [cross_apply]
    · linear_combination p 0 * hq - q 0 * hp
    · linear_combination p 1 * hq - q 1 * hp
    · linear_combination p 2 * hq - q 2 * hp
  obtain ⟨k, hk⟩ := key x y hx hy
  obtain ⟨m, hm⟩ := key u y hu hy
  obtain ⟨n, hn⟩ := key x u hx hu
  have k0 : k ≠ 0 := by rintro rfl; exact h (by simpa using hk)
  have x0 : x ≠ 0 := by rintro rfl; simp at h
  have e1 : x ⨯₃ (k • u - m • x - n • y) = 0 := by
    simp only [map_sub, map_smul, hn, hk, cross_self]; module
  have e2 : y ⨯₃ (k • u - m • x - n • y) = 0 := by
    have hm' : y ⨯₃ u = -(m • w) := by rw [← hm, cross_anticomm]
    have hk' : y ⨯₃ x = -(k • w) := by rw [← hk, cross_anticomm]
    simp only [map_sub, map_smul, hm', hk', cross_self]; module
  obtain ⟨r, hr⟩ := of_cross x0 e1
  have r0 : r = 0 := by
    by_contra r0
    rw [hr, map_smul] at e2
    have := (smul_eq_zero.1 e2).resolve_left r0
    exact h (by rw [← cross_anticomm, this, neg_zero])
  rw [r0, zero_smul] at hr
  refine ⟨m / k, n / k, ?_⟩
  have : k • u = m • x + n • y := by linear_combination (exp := 1) hr
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← this, smul_smul,
    inv_mul_cancel₀ k0, one_smul]

end ThreeContacts
