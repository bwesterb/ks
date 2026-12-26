import Sines.Statement
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic

/-! The relation `cos²(p,t) = sin²(p,r) sin²(q,t)` for a path `p-q-r-t` of orthogonal
vectors in ℝ³, the inequality for an orthogonal pair, and strictness. -/

open scoped InnerProductSpace
open InnerProductGeometry

namespace Sines

theorem inner_eq (x y : E) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem normSq_pos {x : E} (h : x ≠ 0) : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.2 h

theorem cosSq (x y : E) : Real.cos (angle x y) ^ 2 = ⟪x, y⟫_ℝ ^ 2 / (⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ) := by
  rw [cos_angle, div_pow, mul_pow, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Polynomial form of the path relation. -/
theorem path_poly {p q r t : E} (hq : q ≠ 0) (hr : r ≠ 0)
    (h1 : ⟪p, q⟫_ℝ = 0) (h2 : ⟪q, r⟫_ℝ = 0) (h3 : ⟪r, t⟫_ℝ = 0) :
    ⟪p, t⟫_ℝ ^ 2 * (⟪q, q⟫_ℝ * ⟪r, r⟫_ℝ) =
      (⟪p, p⟫_ℝ * ⟪r, r⟫_ℝ - ⟪p, r⟫_ℝ ^ 2) * (⟪q, q⟫_ℝ * ⟪t, t⟫_ℝ - ⟪q, t⟫_ℝ ^ 2) := by
  have hQ := (normSq_pos hq).ne'
  have hR := (normSq_pos hr).ne'
  rw [inner_eq] at *
  simp only [inner_eq] at *
  generalize p 0 = p0 at *; generalize p 1 = p1 at *; generalize p 2 = p2 at *
  generalize q 0 = q0 at *; generalize q 1 = q1 at *; generalize q 2 = q2 at *
  generalize r 0 = r0 at *; generalize r 1 = r1 at *; generalize r 2 = r2 at *
  generalize t 0 = t0 at *; generalize t 1 = t1 at *; generalize t 2 = t2 at *
  -- `p × r = α q` and `q × t = β r`
  obtain ⟨α, a0, a1, a2⟩ : ∃ α, p1 * r2 - p2 * r1 = α * q0 ∧ p2 * r0 - p0 * r2 = α * q1 ∧
      p0 * r1 - p1 * r0 = α * q2 := by
    refine ⟨(q0 * (p1 * r2 - p2 * r1) + q1 * (p2 * r0 - p0 * r2) + q2 * (p0 * r1 - p1 * r0)) /
      (q0 * q0 + q1 * q1 + q2 * q2), ?_, ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, eq_div_iff hQ]
    · linear_combination (p1 * q2 - p2 * q1) * h2 - (r1 * q2 - r2 * q1) * h1
    · linear_combination (p2 * q0 - p0 * q2) * h2 - (r2 * q0 - r0 * q2) * h1
    · linear_combination (p0 * q1 - p1 * q0) * h2 - (r0 * q1 - r1 * q0) * h1
  obtain ⟨β, b0, b1, b2⟩ : ∃ β, q1 * t2 - q2 * t1 = β * r0 ∧ q2 * t0 - q0 * t2 = β * r1 ∧
      q0 * t1 - q1 * t0 = β * r2 := by
    refine ⟨(r0 * (q1 * t2 - q2 * t1) + r1 * (q2 * t0 - q0 * t2) + r2 * (q0 * t1 - q1 * t0)) /
      (r0 * r0 + r1 * r1 + r2 * r2), ?_, ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, eq_div_iff hR]
    · linear_combination (q1 * r2 - q2 * r1) * h3 - (t1 * r2 - t2 * r1) * h2
    · linear_combination (q2 * r0 - q0 * r2) * h3 - (t2 * r0 - t0 * r2) * h2
    · linear_combination (q0 * r1 - q1 * r0) * h3 - (t0 * r1 - t1 * r0) * h2
  have key : p0 * t0 + p1 * t1 + p2 * t2 = α * β := by
    apply mul_right_cancel₀ hQ
    linear_combination (q0 * t0 + q1 * t1 + q2 * t2) * h1
      + (p0 * q2 - p2 * q0) * b1 - (p0 * q1 - p1 * q0) * b2 + (p2 * q1 - p1 * q2) * b0
      + β * q0 * a0 + β * q1 * a1 + β * q2 * a2
  have hA : (p0 * p0 + p1 * p1 + p2 * p2) * (r0 * r0 + r1 * r1 + r2 * r2)
      - (p0 * r0 + p1 * r1 + p2 * r2) ^ 2 = α ^ 2 * (q0 * q0 + q1 * q1 + q2 * q2) := by
    have : (p0 * p0 + p1 * p1 + p2 * p2) * (r0 * r0 + r1 * r1 + r2 * r2)
      - (p0 * r0 + p1 * r1 + p2 * r2) ^ 2 = (p1 * r2 - p2 * r1) ^ 2 + (p2 * r0 - p0 * r2) ^ 2
        + (p0 * r1 - p1 * r0) ^ 2 := by ring
    rw [this, a0, a1, a2]; ring
  have hB : (q0 * q0 + q1 * q1 + q2 * q2) * (t0 * t0 + t1 * t1 + t2 * t2)
      - (q0 * t0 + q1 * t1 + q2 * t2) ^ 2 = β ^ 2 * (r0 * r0 + r1 * r1 + r2 * r2) := by
    have : (q0 * q0 + q1 * q1 + q2 * q2) * (t0 * t0 + t1 * t1 + t2 * t2)
      - (q0 * t0 + q1 * t1 + q2 * t2) ^ 2 = (q1 * t2 - q2 * t1) ^ 2 + (q2 * t0 - q0 * t2) ^ 2
        + (q0 * t1 - q1 * t0) ^ 2 := by ring
    rw [this, b0, b1, b2]; ring
  rw [hA, hB, key]; ring

theorem sinSq {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) : Real.sin (angle x y) ^ 2 =
    (⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ ^ 2) / (⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ) := by
  have h1 := (normSq_pos hx).ne'
  have h2 := (normSq_pos hy).ne'
  rw [Real.sin_sq, cosSq]; field_simp

/-- **Products of sines.**  If `p ⊥ q ⊥ r ⊥ t` are nonzero vectors of ℝ³, then
`cos²(p,t) = sin²(p,r) sin²(q,t)`. -/
theorem cosSq_eq_sinSq_mul_sinSq {p q r t : E} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (ht : t ≠ 0)
    (h1 : ⟪p, q⟫_ℝ = 0) (h2 : ⟪q, r⟫_ℝ = 0) (h3 : ⟪r, t⟫_ℝ = 0) :
    Real.cos (angle p t) ^ 2 = Real.sin (angle p r) ^ 2 * Real.sin (angle q t) ^ 2 := by
  have h := path_poly hq hr h1 h2 h3
  have hP := (normSq_pos hp).ne'
  have hQ := (normSq_pos hq).ne'
  have hR := (normSq_pos hr).ne'
  have hT := (normSq_pos ht).ne'
  rw [cosSq, sinSq hp hr, sinSq hq ht, div_mul_div_comm, ← h]
  field_simp

/-- For orthogonal nonzero `a, b` and any nonzero `w`: `cos²(w,a) ≤ sin²(w,b)`. -/
theorem cosSq_le_sinSq {w a b : E} (hw : w ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : ⟪a, b⟫_ℝ = 0) :
    Real.cos (angle w a) ^ 2 ≤ Real.sin (angle w b) ^ 2 := by
  have hW := normSq_pos hw
  have hA := normSq_pos ha
  have hB := normSq_pos hb
  rw [cosSq, sinSq hw hb, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : 0 ≤ ⟪w, w⟫_ℝ * ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ - ⟪w, a⟫_ℝ ^ 2 * ⟪b, b⟫_ℝ
      - ⟪w, b⟫_ℝ ^ 2 * ⟪a, a⟫_ℝ := by
    have e : ⟪w, w⟫_ℝ * ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ - ⟪w, a⟫_ℝ ^ 2 * ⟪b, b⟫_ℝ
      - ⟪w, b⟫_ℝ ^ 2 * ⟪a, a⟫_ℝ = (w 0 * (a 1 * b 2 - a 2 * b 1) + w 1 * (a 2 * b 0 - a 0 * b 2)
        + w 2 * (a 0 * b 1 - a 1 * b 0)) ^ 2 := by
      have h' := h
      simp only [inner_eq] at *
      linear_combination ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2)
        - 2 * (w 0 * a 0 + w 1 * a 1 + w 2 * a 2) * (w 0 * b 0 + w 1 * b 1 + w 2 * b 2)) * h'
    rw [e]; positivity
  nlinarith [mul_nonneg hW.le key]

/-- Strictness: the sine of the angle between two different rays is not 0. -/
theorem sinSq_pos {x y : E} (h : ∀ r : ℝ, y ≠ r • x) :
    0 < Real.sin (angle x y) ^ 2 := by
  apply sq_pos_of_ne_zero
  intro h0
  rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with h1 | h1
  · obtain ⟨-, r, -, hr⟩ := angle_eq_zero_iff.1 (cos_eq_one_iff_angle_eq_zero.1 h1)
    exact h r hr
  · obtain ⟨-, r, -, hr⟩ := angle_eq_pi_iff.1 (cos_eq_neg_one_iff_angle_eq_pi.1 h1)
    exact h r hr

/-- Strictness: the squared cosine between two different rays is less than 1. -/
theorem cosSq_lt_one {x y : E} (h : ∀ r : ℝ, y ≠ r • x) :
    Real.cos (angle x y) ^ 2 < 1 := by
  have := sinSq_pos h
  have := Real.sin_sq_add_cos_sq (angle x y)
  linarith

end Sines
