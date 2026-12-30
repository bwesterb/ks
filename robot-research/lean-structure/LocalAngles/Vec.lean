import LocalAngles.Statement

/-! # Vectors in coordinates; from `E` to coordinates in a frame -/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField CriticalFields

namespace LocalAngles

/-- Squared cosine in coordinates. -/
noncomputable def cs (a b : R3) : ℝ := (a ⬝ᵥ b) ^ 2 / ((a ⬝ᵥ a) * (b ⬝ᵥ b))

theorem cs_comm (a b : R3) : cs a b = cs b a := by
  unfold cs; rw [dotProduct_comm a b, mul_comm]

theorem cs_smul_left {r : ℝ} (hr : r ≠ 0) (a b : R3) : cs (r • a) b = cs a b := by
  unfold cs
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [show (r * (a ⬝ᵥ b)) ^ 2 = r ^ 2 * (a ⬝ᵥ b) ^ 2 by ring,
    show r * (r * (a ⬝ᵥ a)) * (b ⬝ᵥ b) = r ^ 2 * ((a ⬝ᵥ a) * (b ⬝ᵥ b)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

theorem cs_smul_right {r : ℝ} (hr : r ≠ 0) (a b : R3) : cs a (r • b) = cs a b := by
  rw [cs_comm, cs_smul_left hr, cs_comm]

theorem self_ne {a : R3} (h : a ≠ 0) : a ⬝ᵥ a ≠ 0 := fun e => h (dotProduct_self_eq_zero.1 e)

theorem cs_self {a : R3} (h : a ≠ 0) : cs a a = 1 := by
  unfold cs; rw [← sq]; exact div_self (pow_ne_zero 2 (self_ne h))

theorem ne_of_cross {a b : R3} (h : a ⨯₃ b ≠ 0) : a ≠ 0 ∧ b ≠ 0 :=
  ⟨fun e => h (by simp [e]), fun e => h (by simp [e])⟩

theorem expand3 (a b c : R3) : a ⨯₃ (b ⨯₃ c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- Vectors on one line. -/
theorem smul_of_cross {a b : R3} (ha : a ≠ 0) (h : a ⨯₃ b = 0) : b = ((a ⬝ᵥ b) / (a ⬝ᵥ a)) • a := by
  have := expand3 a a b
  rw [h, map_zero] at this
  rw [div_eq_inv_mul, mul_smul, sub_eq_zero.1 this.symm, smul_smul, inv_mul_cancel₀ (self_ne ha), one_smul]

/-- The common perpendicular of two lines. -/
theorem perp_two {a b w : R3} (hab : a ⨯₃ b ≠ 0) (hw : w ≠ 0) (h1 : w ⬝ᵥ a = 0) (h2 : w ⬝ᵥ b = 0) :
    ∃ r : ℝ, r ≠ 0 ∧ w = r • (a ⨯₃ b) := by
  have : (a ⨯₃ b) ⨯₃ w = 0 := by
    rw [← cross_anticomm, expand3, h1, h2]; simp
  have e := smul_of_cross hab this
  exact ⟨_, fun h => hw (by rw [e, h, zero_smul]), e⟩

/-! ### From `E` to coordinates -/

theorem cosSq_coord {e : Fin 3 → E} (he : IsAxes e) (p q : E) : cosSq p q = cs (coord e p) (coord e q) := by
  unfold cosSq cs
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, he.inner p q, he.inner p p, he.inner q q]
  rfl

theorem inner_coord {e : Fin 3 → E} (he : IsAxes e) (p q : E) : ⟪p, q⟫_ℝ = coord e p ⬝ᵥ coord e q := he.inner p q

theorem coord_ne {e : Fin 3 → E} (he : IsAxes e) {p : E} (hp : p ≠ 0) : coord e p ≠ 0 := fun h => by
  obtain ⟨i, hi⟩ := he.exists_ne hp
  exact hi (congrFun h i)

theorem coord_smul (e : Fin 3 → E) (r : ℝ) (p : E) : coord e (r • p) = r • coord e p := by
  ext i; simp [coord, real_inner_smul_left, mul_div_assoc]

theorem coord_sub (e : Fin 3 → E) (p q : E) : coord e (p - q) = coord e p - coord e q := by
  ext i; simp [coord, inner_sub_left, sub_div]

theorem coord_cross {e : Fin 3 → E} (he : IsAxes e) {p q : E} (hp : p ≠ 0) (h : ∀ r : ℝ, q ≠ r • p) :
    coord e p ⨯₃ coord e q ≠ 0 := by
  intro h0
  have := smul_of_cross (coord_ne he hp) h0
  refine h ((coord e p ⬝ᵥ coord e q) / (coord e p ⬝ᵥ coord e p)) (sub_eq_zero.1 ?_)
  by_contra hn
  exact coord_ne he hn (by rw [coord_sub, coord_smul, ← this, sub_self])

/-- An orthonormal pair of coordinates from any edge: there is a frame that starts with two given
orthogonal vectors. -/
theorem exists_axes {p q : E} (hp : p ≠ 0) (hq : q ≠ 0) (h : ⟪p, q⟫_ℝ = 0) :
    ∃ e : Fin 3 → E, IsAxes e ∧ e 0 = p ∧ e 1 = q := by
  set n : E := Fields.toE ((p : Fin 3 → ℝ) ⨯₃ (q : Fin 3 → ℝ)) with hn
  have i1 : ∀ a b : E, ⟪a, b⟫_ℝ = (a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ) := fun a b => by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have pn : ⟪p, n⟫_ℝ = 0 := by rw [i1]; exact dot_self_cross _ _
  have qn : ⟪q, n⟫_ℝ = 0 := by rw [i1]; exact dot_cross_self _ _
  have n0 : n ≠ 0 := by
    intro h0
    have h1 : ⟪n, n⟫_ℝ = ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ := by
      have := cross_dot_cross (p : Fin 3 → ℝ) (q : Fin 3 → ℝ) (p : Fin 3 → ℝ) (q : Fin 3 → ℝ)
      rw [i1, i1 p p, i1 q q]
      rw [i1] at h
      rw [show (n : Fin 3 → ℝ) = (p : Fin 3 → ℝ) ⨯₃ (q : Fin 3 → ℝ) from rfl, this, h]; ring
    rw [h0, inner_zero_left] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact hp (inner_self_eq_zero.1 h)
    · exact hq (inner_self_eq_zero.1 h)
  refine ⟨![p, q, n], ⟨?_, ?_⟩, rfl, rfl⟩
  · intro i; fin_cases i
    · exact hp
    · exact hq
    · exact n0
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact h
      | exact pn
      | exact qn
      | (rw [real_inner_comm]; first | exact h | exact pn | exact qn)

theorem div_self_mem (F : Subfield ℝ) (r : ℝ) : r / r ∈ F := by
  by_cases h : r = 0
  · rw [h, div_zero]; exact zero_mem _
  · rw [div_self h]; exact one_mem _

theorem localField_le (V : Type) (x : V → E) : localField x ≤ cosField x :=
  Subfield.closure_mono (by rintro _ ⟨-, v, w, -, -, rfl⟩; exact ⟨v, w, rfl⟩)

end LocalAngles
