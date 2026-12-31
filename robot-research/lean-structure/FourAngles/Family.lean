import FourAngles.Statement
import ThreeSquares.General

/-! # The family of inequalities (057zzq, section 1) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace FourAngles

variable {p q s t : E} {f g : Fin 3 → E}

theorem perp_nz {a u : E} (h : ⟪a, u⟫_ℝ = 0) : ⟪a, nz u⟫_ℝ = 0 := by rw [nz, real_inner_smul_right, h, mul_zero]

theorem base_frame (h0 : ∀ i, f i ≠ 0) (h : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) : IsFrame (nz (f 0)) (nz (f 1)) (nz (f 2)) :=
  IsBase.frame ⟨h0 0, h0 1, h0 2, h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩

/-- `p ⟂ u`, `q ⟂ v`: `p · q = (p · x)(q · x)`. -/
theorem split {x u v p q : E} (F : IsFrame x u v) (hp : ⟪p, u⟫_ℝ = 0) (hq : ⟪q, v⟫_ℝ = 0) : ⟪p, q⟫_ℝ = ⟪p, x⟫_ℝ * ⟪q, x⟫_ℝ := by
  rw [F.inner p q, hp, hq]; ring

/-- **Section 1.**  The matrix `Q` is positive semidefinite for every `λ` in `[0,1]`.  Different rays are not needed. -/
theorem family (h : TwoBases p q s t f g) (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (ns : ‖s‖ = 1) (nt : ‖t‖ = 1) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (a b c d : ℝ) : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 * (1 - 2 * l ^ 2) * (a * b * ⟪p, q⟫_ℝ + c * d * ⟪s, t⟫_ℝ)
      - 2 * l * (a * c * ⟪p, s⟫_ℝ + a * d * ⟪p, t⟫_ℝ + b * c * ⟪q, s⟫_ℝ + b * d * ⟪q, t⟫_ℝ) := by
  have e1 := split (base_frame h.f_ne h.f_orth) (perp_nz h.pu) (perp_nz h.qv)
  have e2 := split (base_frame h.g_ne h.g_orth) (perp_nz h.sw) (perp_nz h.tz)
  have F := frame_cr (norm_nz (h.f_ne 0)) (norm_nz (h.g_ne 0)) (inner_nz_zero h.xy)
  generalize nz (f 0) = x at *
  generalize nz (g 0) = y at *
  generalize cr x y = z at *
  have i1 := unit_sq F np; have i2 := unit_sq F nq; have i3 := unit_sq F ns; have i4 := unit_sq F nt
  have j1 := F.inner p q; have j2 := F.inner s t
  rw [F.inner p s, F.inner p t, F.inner q s, F.inner q t]
  generalize ⟪p, q⟫_ℝ = A at *
  generalize ⟪s, t⟫_ℝ = B at *
  generalize ⟪p, x⟫_ℝ = p1 at *; generalize ⟪p, y⟫_ℝ = p2 at *; generalize ⟪p, z⟫_ℝ = p3 at *
  generalize ⟪q, x⟫_ℝ = q1 at *; generalize ⟪q, y⟫_ℝ = q2 at *; generalize ⟪q, z⟫_ℝ = q3 at *
  generalize ⟪s, x⟫_ℝ = s1 at *; generalize ⟪s, y⟫_ℝ = s2 at *; generalize ⟪s, z⟫_ℝ = s3 at *
  generalize ⟪t, x⟫_ℝ = t1 at *; generalize ⟪t, y⟫_ℝ = t2 at *; generalize ⟪t, z⟫_ℝ = t3 at *
  have k1 : 0 ≤ 1 - l ^ 2 := by nlinarith
  have n1 := mul_nonneg k1 (sq_nonneg (a * p1 - b * q1))
  have n2 := mul_nonneg k1 (sq_nonneg (c * s2 - d * t2))
  have n3 := sq_nonneg (l * (a * p1 + b * q1) - (c * s1 + d * t1))
  have n4 := sq_nonneg ((a * p2 + b * q2) - l * (c * s2 + d * t2))
  have n5 := sq_nonneg ((a * p3 + b * q3) - l * (c * s3 + d * t3))
  have n6 := mul_nonneg k1 (sq_nonneg (c * s3 + d * t3))
  have key : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 * (1 - 2 * l ^ 2) * (a * b * A + c * d * B)
      - 2 * l * (a * c * (p1 * s1 + p2 * s2 + p3 * s3) + a * d * (p1 * t1 + p2 * t2 + p3 * t3) + b * c * (q1 * s1 + q2 * s2 + q3 * s3)
        + b * d * (q1 * t1 + q2 * t2 + q3 * t3)) =
      (1 - l ^ 2) * (a * p1 - b * q1) ^ 2 + (1 - l ^ 2) * (c * s2 - d * t2) ^ 2 + (l * (a * p1 + b * q1) - (c * s1 + d * t1)) ^ 2
      + ((a * p2 + b * q2) - l * (c * s2 + d * t2)) ^ 2 + ((a * p3 + b * q3) - l * (c * s3 + d * t3)) ^ 2
      + (1 - l ^ 2) * (c * s3 + d * t3) ^ 2 := by
    linear_combination (-a ^ 2) * i1 - b ^ 2 * i2 - c ^ 2 * i3 - d ^ 2 * i4 + 2 * a * b * j1 + 2 * c * d * j2
      - 4 * (1 - l ^ 2) * a * b * e1 - 4 * (1 - l ^ 2) * c * d * e2
  rw [key]; positivity

/-- `G ≤ 3 I`: for every unit vector `h` the four squares add up to at most 3. -/
theorem sum_squares (h : TwoBases p q s t f g) (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (ns : ‖s‖ = 1) (nt : ‖t‖ = 1) {e : E} (ne : ‖e‖ = 1) :
    ⟪p, e⟫_ℝ ^ 2 + ⟪q, e⟫_ℝ ^ 2 + ⟪s, e⟫_ℝ ^ 2 + ⟪t, e⟫_ℝ ^ 2 ≤ 3 := by
  set a := ⟪p, e⟫_ℝ with ha; set b := ⟪q, e⟫_ℝ with hb; set c := ⟪s, e⟫_ℝ with hc; set d := ⟪t, e⟫_ℝ with hd
  have F := family h np nq ns nt (l := 1 / 2) (by norm_num) (by norm_num) a b c d
  set P := a • p + b • q + c • s + d • t with hP
  have PP : ⟪P, P⟫_ℝ = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2 * (a * b * ⟪p, q⟫_ℝ + c * d * ⟪s, t⟫_ℝ + a * c * ⟪p, s⟫_ℝ + a * d * ⟪p, t⟫_ℝ
      + b * c * ⟪q, s⟫_ℝ + b * d * ⟪q, t⟫_ℝ) := by
    simp only [hP, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_self_one np, inner_self_one nq,
      inner_self_one ns, inner_self_one nt, real_inner_comm p q, real_inner_comm p s, real_inner_comm p t, real_inner_comm q s,
      real_inner_comm q t, real_inner_comm s t]
    ring
  have Pe : ⟪P, e⟫_ℝ = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    simp only [hP, inner_add_left, real_inner_smul_left, ← ha, ← hb, ← hc, ← hd]; ring
  have cs := real_inner_mul_inner_self_le P e
  rw [Pe, PP, inner_self_one ne] at cs
  have n0 : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by positivity
  nlinarith

end FourAngles
