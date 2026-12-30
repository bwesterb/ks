import ThreeOnAPlane.Table
import ThreeOnAPlane.Statement

/-! # Squared cosines of copies; √2 and √5 -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive CosineField

namespace ThreeOnAPlane

theorem cosSq_eq (p q : E) : cosSq p q = ⟪p, q⟫_ℝ ^ 2 / (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ) := by
  rw [cosSq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Squared cosines do not depend on lengths and orthogonal maps. -/
theorem cosSq_copy (L : E ≃ₗᵢ[ℝ] E) {p q a b : E} (hp : Dir p (L a)) (hq : Dir q (L b)) : cosSq p q = cosSq a b := by
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨s, hs, rfl⟩ := hq
  rw [cosSq_eq, cosSq_eq]
  simp only [real_inner_smul_left, real_inner_smul_right, L.inner_map_map]
  rw [show (s * (r * ⟪a, b⟫_ℝ)) ^ 2 = (r ^ 2 * s ^ 2) * ⟪a, b⟫_ℝ ^ 2 by ring,
    show r * (r * ⟪a, a⟫_ℝ) * (s * (s * ⟪b, b⟫_ℝ)) = (r ^ 2 * s ^ 2) * (⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ) by ring,
    mul_div_mul_left _ _ (by positivity)]

theorem cosSq_mem {Y : Type} (y : Y → E) (v w : Y) : cosSq (y v) (y w) ∈ cosField y :=
  Subfield.subset_closure ⟨v, w, rfl⟩

/-- The rational numbers as a subfield of the real numbers. -/
noncomputable def ratField : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange

theorem mem_ratField {r : ℝ} : r ∈ ratField ↔ ∃ q : ℚ, (q : ℝ) = r := Iff.rfl

/-- **Rational representatives, in any orthonormal frame, have rational squared cosines.** -/
theorem cosField_rational {Y : Type} {y : Y → E} (h : RationalUpToRotation y) : cosField y ≤ ratField := by
  obtain ⟨L, h⟩ := h
  rw [cosField, Subfield.closure_le]
  rintro _ ⟨v, w, rfl⟩
  obtain ⟨r, q, e⟩ := h v
  obtain ⟨s, q', e'⟩ := h w
  have hd : ∀ (r : ℝ) (a : E), r ≠ 0 → Dir (r • a) a := fun r a hr => ⟨r, hr, rfl⟩
  by_cases hr : r = 0
  · refine ⟨0, ?_⟩; rw [e, hr]; simp [cosSq]
  by_cases hs : s = 0
  · refine ⟨0, ?_⟩; rw [e', hs]; simp [cosSq]
  rw [e, e', cosSq_copy L (hd r _ hr) (hd s _ hs), cosSq_eq]
  refine ⟨(q 0 * q' 0 + q 1 * q' 1 + q 2 * q' 2) ^ 2 /
    ((q 0 * q 0 + q 1 * q 1 + q 2 * q 2) * (q' 0 * q' 0 + q' 1 * q' 1 + q' 2 * q' 2)), ?_⟩
  simp only [inner_eq_dot, dot]
  simp

theorem sqrt2_not_rat : Real.sqrt 2 ∉ ratField := irrational_sqrt_two

theorem sqrt5_not_rat : Real.sqrt 5 ∉ ratField := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)

/-! ### The pointed fifteen -/

/-- **The squared cosine of the rays 0 and 7 of the pointed fifteen is `(5 - 3 √2)/7`.** -/
theorem cos_ex : cosSq (ex 0) (ex 7) = (5 - 3 * Real.sqrt 2) / 7 := by
  have h2 := root_sq
  have h4 := root_four
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1 := sqrt2_gt
  have i0 : ⟪ex 0, ex 0⟫_ℝ = 1 := by rw [inner_eq_dot]; simp [dot, ex, exZ, Z4.val]
  have i1 : ⟪ex 0, ex 7⟫_ℝ = root ^ 2 := by rw [inner_eq_dot]; simp [dot, ex, exZ, Z4.val]
  have i7 : ⟪ex 7, ex 7⟫_ℝ = root ^ 4 + root ^ 2 + 1 := by
    rw [inner_eq_dot]; simp [dot, ex, exZ, Z4.val]; ring
  rw [cosSq_eq, i0, i1, i7, ← pow_mul, h4, h2]
  have h3 : Real.sqrt 2 < 3 := by nlinarith
  rw [div_eq_div_iff (by nlinarith) (by norm_num)]
  nlinarith

/-- A set of rays that contains the rays 0 and 7 of the pointed fifteen has √2 in the field of its squared cosines. -/
theorem sqrt2_mem {Y : Type} {y : Y → E} {l : ℕ → Y} {n : ℕ} (hn : 8 ≤ n) (h : HasCopy y n ex l) :
    Real.sqrt 2 ∈ cosField y := by
  obtain ⟨-, L, hL⟩ := h
  have e := cosSq_copy L (hL 0 (by omega)) (hL 7 (by omega))
  rw [cos_ex] at e
  have h := cosSq_mem y (l 0) (l 7)
  rw [e] at h
  have k : ∀ n : ℕ, (n : ℝ) ∈ cosField y := fun n => natCast_mem _ n
  have : Real.sqrt 2 = ((5 : ℕ) - (7 : ℕ) * ((5 - 3 * Real.sqrt 2) / 7)) / (3 : ℕ) := by push_cast; ring
  rw [this]
  exact div_mem (sub_mem (k 5) (mul_mem (k 7) h)) (k 3)

end ThreeOnAPlane
