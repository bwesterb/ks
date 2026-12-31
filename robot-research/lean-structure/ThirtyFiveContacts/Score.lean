import ThirtyFiveContacts.Statement

/-! # The score: rays, isometries, coordinates, measurability -/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open Classical TriangleRules

namespace ThirtyFiveContacts
open Polygon (Frame)

lemma ε_pos : 0 < ε := by unfold ε; norm_num

lemma cos_six_flip (x : ℝ) : Real.cos (6 * (Real.pi - x)) = Real.cos (6 * x) := by
  rw [show 6 * (Real.pi - x) = -(6 * x) + (3:ℤ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]

lemma cos_angle_smul_left {c : ℝ} (hc : c ≠ 0) (a b : E) :
    Real.cos (6 * InnerProductGeometry.angle (c • a) b) = Real.cos (6 * InnerProductGeometry.angle a b) := by
  rcases lt_or_gt_of_ne hc with h | h
  · rw [InnerProductGeometry.angle_smul_left_of_neg _ _ h, InnerProductGeometry.angle_neg_left, cos_six_flip]
  · rw [InnerProductGeometry.angle_smul_left_of_pos _ _ h]

lemma cos_angle_smul_right {c : ℝ} (hc : c ≠ 0) (a b : E) :
    Real.cos (6 * InnerProductGeometry.angle a (c • b)) = Real.cos (6 * InnerProductGeometry.angle a b) := by
  rw [InnerProductGeometry.angle_comm, cos_angle_smul_left hc, InnerProductGeometry.angle_comm]

lemma perp_smul (p u : E) (c : ℝ) : perp p (c • u) = c • perp p u := by
  unfold perp; rw [inner_smul_right, smul_sub, smul_smul, mul_div_assoc]

lemma perp_smul_pole {c : ℝ} (hc : c ≠ 0) (p u : E) : perp (c • p) u = perp p u := by
  unfold perp
  rw [real_inner_smul_left, norm_smul, smul_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 2
  by_cases h : ‖p‖ = 0
  · simp [h]
  · field_simp

/-- **The score belongs to the ray.** -/
theorem score_smul {c : ℝ} (hc : c ≠ 0) (p q u : E) : score p q (c • u) = score p q u := by
  unfold score
  rw [perp_smul, cos_angle_smul_left hc, inner_smul_right, abs_mul, norm_smul, Real.norm_eq_abs]
  congr 1
  rw [show ‖p‖ * (|c| * ‖u‖) = |c| * (‖p‖ * ‖u‖) by ring, mul_div_mul_left _ _ (abs_ne_zero.2 hc)]

/-- Only the line of the pole matters. -/
theorem score_smul_pole {c : ℝ} (hc : c ≠ 0) (p q u : E) : score (c • p) q u = score p q u := by
  unfold score
  rw [perp_smul_pole hc, perp_smul_pole hc, real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs]
  congr 1
  rw [mul_assoc, mul_div_mul_left _ _ (abs_ne_zero.2 hc)]

/-- Only the line of the second vector matters. -/
theorem score_smul_ref {c : ℝ} (hc : c ≠ 0) (p q u : E) : score p (c • q) u = score p q u := by
  unfold score
  rw [perp_smul, cos_angle_smul_right hc]

lemma score_neg (p q u : E) : score p q (-u) = score p q u := by
  rw [← neg_one_smul ℝ, score_smul (by norm_num)]
lemma score_neg_pole (p q u : E) : score (-p) q u = score p q u := by
  rw [← neg_one_smul ℝ p, score_smul_pole (by norm_num)]
lemma score_neg_ref (p q u : E) : score p (-q) u = score p q u := by
  rw [← neg_one_smul ℝ q, score_smul_ref (by norm_num)]

lemma perp_map (L : E ≃ₗᵢ[ℝ] E) (p u : E) : perp (L p) (L u) = L (perp p u) := by
  unfold perp; rw [L.inner_map_map, L.norm_map, map_sub, map_smul]

/-- **The score does not change when frame and ray are moved together.** -/
theorem score_map (L : E ≃ₗᵢ[ℝ] E) (p q u : E) : score (L p) (L q) (L u) = score p q u := by
  unfold score
  rw [perp_map, perp_map, L.inner_map_map, L.norm_map, L.norm_map]
  congr 4
  exact L.toLinearIsometry.angle_map _ _

lemma measurable_score (u : E) : Measurable fun f : E × E => score f.1 f.2 u := by
  unfold score perp InnerProductGeometry.angle; fun_prop

lemma cos_six_arccos (x : ℝ) : Real.cos (6 * Real.arccos (Real.cos x)) = Real.cos (6 * x) := by
  have h : ∀ y, Real.cos (6 * y) = (Polynomial.Chebyshev.T ℝ 6).eval (Real.cos y) := fun y => by
    rw [Polynomial.Chebyshev.T_real_cos]; norm_num
  rw [h, h, Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]

lemma frame_expand {a b c : E} (h : Frame a b c) (p : E) : p = ⟪p, a⟫_ℝ • a + ⟪p, b⟫_ℝ • b + ⟪p, c⟫_ℝ • c := by
  refine sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ?_))
  have aa := Polygon.inner_self_one h.na
  have bb := Polygon.inner_self_one h.nb
  have cc := Polygon.inner_self_one h.nc
  have ba := (real_inner_comm a b).trans h.ab
  have ca := (real_inner_comm a c).trans h.ac
  have cb := (real_inner_comm b c).trans h.bc
  rw [h.norm_sq]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, aa, bb, cc, ba, ca, cb, h.ab, h.ac, h.bc]
  ring

/-- **The score in coordinates**: pole `p`, axes `b`, `c`; the ray `u` has azimuth `δ`, the second vector azimuth `θ`. -/
lemma score_planar {p b c : E} (h : Frame p b c) {u q : E} (nu : ‖u‖ = 1) {R r δ θ : ℝ} (hR : 0 < R) (hr : 0 < r)
    (ub : ⟪u, b⟫_ℝ = R * Real.cos δ) (uc : ⟪u, c⟫_ℝ = R * Real.sin δ)
    (qb : ⟪q, b⟫_ℝ = r * Real.cos θ) (qc : ⟪q, c⟫_ℝ = r * Real.sin θ) :
    score p q u = |⟪p, u⟫_ℝ| + ε * Real.cos (6 * (δ - θ)) := by
  have bb := Polygon.inner_self_one h.nb
  have cc := Polygon.inner_self_one h.nc
  have cb := (real_inner_comm b c).trans h.bc
  have e : ∀ {w : E} {s η : ℝ}, ⟪w, b⟫_ℝ = s * Real.cos η → ⟪w, c⟫_ℝ = s * Real.sin η →
      perp p w = (s * Real.cos η) • b + (s * Real.sin η) • c := by
    intro w s η h1 h2
    unfold perp
    nth_rw 1 [frame_expand h w]
    rw [h.na, h1, h2, real_inner_comm w p]; simp only [one_pow, div_one]; abel
  have i : ∀ s s' η η' : ℝ, ⟪(s * Real.cos η) • b + (s * Real.sin η) • c, (s' * Real.cos η') • b + (s' * Real.sin η') • c⟫_ℝ =
      s * s' * Real.cos (η - η') := by
    intro s s' η η'
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, bb, cc, cb, h.bc]
    rw [Real.cos_sub]; ring
  have n : ∀ {s : ℝ} (η : ℝ), 0 < s → ‖(s * Real.cos η) • b + (s * Real.sin η) • c‖ = s := by
    intro s η hs
    rw [← sq_eq_sq₀ (norm_nonneg _) hs.le, ← real_inner_self_eq_norm_sq, i, sub_self, Real.cos_zero]; ring
  unfold score InnerProductGeometry.angle
  rw [e ub uc, e qb qc, i, n _ hR, n _ hr, h.na, nu, mul_div_cancel_left₀ _ (mul_pos hR hr).ne', cos_six_arccos]
  simp

end ThirtyFiveContacts
