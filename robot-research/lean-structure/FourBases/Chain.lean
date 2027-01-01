import TwoUses.Main
import SevenApart.Small

/-! # The chain followed by three contacts (088e, section 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles ThreeBases

namespace FourBases

/-- The quadratic form of section 3 in one coordinate: pivots 14, 115/14, 694/115, 1289/694, 9222/1289, then the diagonal (4488, 2604, 2899)/9222. -/
theorem form_scalar (A a b c d U V W : ℝ) :
    2 * (340 / 1537 * (U * V) + 3247 / 1537 * (U * W) - 620 / 1537 * (V * W)) ≤
    14 * (A * A) + 14 * (a * a) + 12 * (b * b) + 8 * (c * c) + 12 * (d * d) - 18 * (A * a) + 14 * (a * b) - 14 * (a * c) - 14 * (b * c) + 6 * (c * d)
      - 16 * (A * U) + 4 * (a * U) - 8 * (a * V) + 4 * (a * W) - 12 * (b * V) + 6 * (c * U) + 6 * (c * V) - 8 * (c * W) - 14 * (d * W)
      + 8 * (U * U) + 4 * (V * V) + 6 * (W * W) := by
  have e : 14 * (A * A) + 14 * (a * a) + 12 * (b * b) + 8 * (c * c) + 12 * (d * d) - 18 * (A * a) + 14 * (a * b) - 14 * (a * c) - 14 * (b * c) + 6 * (c * d)
      - 16 * (A * U) + 4 * (a * U) - 8 * (a * V) + 4 * (a * W) - 12 * (b * V) + 6 * (c * U) + 6 * (c * V) - 8 * (c * W) - 14 * (d * W)
      + 8 * (U * U) + 4 * (V * V) + 6 * (W * W) - 2 * (340 / 1537 * (U * V) + 3247 / 1537 * (U * W) - 620 / 1537 * (V * W)) =
      14 * (A - 9 / 14 * a - 4 / 7 * U) ^ 2 + 115 / 14 * (a + 98 / 115 * b - 98 / 115 * c - 44 / 115 * U - 56 / 115 * V + 28 / 115 * W) ^ 2
      + 694 / 115 * (b - 119 / 694 * c + 154 / 347 * U - 149 / 347 * V - 98 / 347 * W) ^ 2
      + 1289 / 694 * (c + 2082 / 1289 * d + 542 / 1289 * U - 592 / 1289 * V - 1796 / 1289 * W) ^ 2
      + 9222 / 1289 * (d - 271 / 1537 * U + 296 / 1537 * V - 3635 / 9222 * W) ^ 2
      + 748 / 1537 * U ^ 2 + 434 / 1537 * V ^ 2 + 2899 / 9222 * W ^ 2 := by ring
  have : 0 ≤ 14 * (A - 9 / 14 * a - 4 / 7 * U) ^ 2 + 115 / 14 * (a + 98 / 115 * b - 98 / 115 * c - 44 / 115 * U - 56 / 115 * V + 28 / 115 * W) ^ 2
      + 694 / 115 * (b - 119 / 694 * c + 154 / 347 * U - 149 / 347 * V - 98 / 347 * W) ^ 2
      + 1289 / 694 * (c + 2082 / 1289 * d + 542 / 1289 * U - 592 / 1289 * V - 1796 / 1289 * W) ^ 2
      + 9222 / 1289 * (d - 271 / 1537 * U + 296 / 1537 * V - 3635 / 9222 * W) ^ 2
      + 748 / 1537 * U ^ 2 + 434 / 1537 * V ^ 2 + 2899 / 9222 * W ^ 2 := by positivity
  linarith

/-- **Inequality (1) of 088e**, `8h² ≤ 14A² + 12b² + 12d²`, from the identities of the text. -/
theorem form_vector {h A a b c d U V W : E} (sum : h = U + V + W) (uv : ⟪U, V⟫_ℝ = 0) (uw : ⟪U, W⟫_ℝ = 0) (vw : ⟪V, W⟫_ℝ = 0)
    (a1 : ⟪a, a⟫_ℝ = ⟪A, a⟫_ℝ) (a2 : ⟪a, a⟫_ℝ = ⟪a, h⟫_ℝ) (c1 : ⟪c, c⟫_ℝ = ⟪a, c⟫_ℝ + ⟪b, c⟫_ℝ) (c2 : ⟪c, c⟫_ℝ = ⟪c, h⟫_ℝ) (ab : ⟪a, b⟫_ℝ = 0) (cd : ⟪c, d⟫_ℝ = 0)
    (u1 : ⟪U, U⟫_ℝ = ⟪A, U⟫_ℝ) (v1 : ⟪V, V⟫_ℝ = ⟪a, V⟫_ℝ + ⟪b, V⟫_ℝ) (w1 : ⟪W, W⟫_ℝ = ⟪c, W⟫_ℝ + ⟪d, W⟫_ℝ) :
    8 * ⟪h, h⟫_ℝ ≤ 14 * ⟪A, A⟫_ℝ + 12 * ⟪b, b⟫_ℝ + 12 * ⟪d, d⟫_ℝ := by
  have hh : ⟪h, h⟫_ℝ = ⟪U, U⟫_ℝ + ⟪V, V⟫_ℝ + ⟪W, W⟫_ℝ := by
    rw [sum]; simp only [inner_add_left, inner_add_right, uv, uw, vw, real_inner_comm U V, real_inner_comm U W, real_inner_comm V W]; ring
  rw [sum, inner_add_right, inner_add_right] at a2 c2
  have k := fun i => form_scalar (A i) (a i) (b i) (c i) (d i) (U i) (V i) (W i)
  have s := add_le_add (add_le_add (k 0) (k 1)) (k 2)
  have t : 0 ≤ 14 * ⟪A, A⟫_ℝ + 14 * ⟪a, a⟫_ℝ + 12 * ⟪b, b⟫_ℝ + 8 * ⟪c, c⟫_ℝ + 12 * ⟪d, d⟫_ℝ - 18 * ⟪A, a⟫_ℝ + 14 * ⟪a, b⟫_ℝ - 14 * ⟪a, c⟫_ℝ - 14 * ⟪b, c⟫_ℝ + 6 * ⟪c, d⟫_ℝ
      - 16 * ⟪A, U⟫_ℝ + 4 * ⟪a, U⟫_ℝ - 8 * ⟪a, V⟫_ℝ + 4 * ⟪a, W⟫_ℝ - 12 * ⟪b, V⟫_ℝ + 6 * ⟪c, U⟫_ℝ + 6 * ⟪c, V⟫_ℝ - 8 * ⟪c, W⟫_ℝ - 14 * ⟪d, W⟫_ℝ
      + 8 * ⟪U, U⟫_ℝ + 4 * ⟪V, V⟫_ℝ + 6 * ⟪W, W⟫_ℝ - 2 * (340 / 1537 * ⟪U, V⟫_ℝ + 3247 / 1537 * ⟪U, W⟫_ℝ - 620 / 1537 * ⟪V, W⟫_ℝ) := by
    simp only [inner_eq]; linarith
  rw [uv, uw, vw] at t
  linarith

/-- **The chain**: `y = e 0` is forced by `x` (at `e 1`) and a low slot `e 2`, `z = f 0` by `y` (at `f 1`) and a low slot `f 2`, and `z`, `x`, `y` block the base `g`. -/
theorem chain {h x : E} {e f g : Fin 3 → E} (nh : ‖h‖ = 1) (nx : ‖x‖ = 1) (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g)
    (xe : ⟪x, e 1⟫_ℝ = 0) (yf : ⟪e 0, f 1⟫_ℝ = 0) (zg : ⟪f 0, g 0⟫_ℝ = 0) (xg : ⟪x, g 1⟫_ℝ = 0) (yg : ⟪e 0, g 2⟫_ℝ = 0) :
    8 ≤ 14 * (1 - ⟪h, x⟫_ℝ ^ 2) + 12 * ⟪h, e 2⟫_ℝ ^ 2 + 12 * ⟪h, f 2⟫_ℝ ^ 2 := by
  have hh := inner_self_one nh; have xx := inner_self_one nx
  have e1 := inner_self_one (he.1 1); have e2 := inner_self_one (he.1 2); have f1 := inner_self_one (hf.1 1); have f2 := inner_self_one (hf.1 2)
  have g0 := inner_self_one (hg.1 0); have g1 := inner_self_one (hg.1 1); have g2 := inner_self_one (hg.1 2)
  have e12 : ⟪e 1, e 2⟫_ℝ = 0 := he.2 (by decide)
  have f12 : ⟪f 1, f 2⟫_ℝ = 0 := hf.2 (by decide)
  have g12 : ⟪g 1, g 2⟫_ℝ = 0 := hg.2 (by decide)
  have g10 : ⟪g 1, g 0⟫_ℝ = 0 := hg.2 (by decide)
  have g20 : ⟪g 2, g 0⟫_ℝ = 0 := hg.2 (by decide)
  -- `v ⟂ q 0`: the inner product of `h` with `v` by the two other axes
  have two : ∀ {q : Fin 3 → E}, Orthonormal ℝ q → ∀ v, ⟪q 0, v⟫_ℝ = 0 → ⟪h, v⟫_ℝ = ⟪h, q 1⟫_ℝ * ⟪q 1, v⟫_ℝ + ⟪h, q 2⟫_ℝ * ⟪q 2, v⟫_ℝ := by
    intro q hq v o
    have := (frame_of hq).inner h v
    rw [real_inner_comm (q 0) v, real_inner_comm (q 1) v, real_inner_comm (q 2) v, o] at this
    linarith
  have t1 := two he _ yf; have t2 := two he _ yg; have t3 := two hf _ zg
  have hc := fun v => real_inner_comm h v
  have R := (frame_of hg).repr h
  have := form_vector (h := h) (A := h - ⟪h, x⟫_ℝ • x) (a := ⟪h, e 1⟫_ℝ • e 1) (b := ⟪h, e 2⟫_ℝ • e 2) (c := ⟪h, f 1⟫_ℝ • f 1) (d := ⟪h, f 2⟫_ℝ • f 2)
    (U := ⟪h, g 1⟫_ℝ • g 1) (V := ⟪h, g 2⟫_ℝ • g 2) (W := ⟪h, g 0⟫_ℝ • g 0) (by nth_rw 1 [R]; abel)
    (by simp only [real_inner_smul_left, real_inner_smul_right, g12, mul_zero]) (by simp only [real_inner_smul_left, real_inner_smul_right, g10, mul_zero])
    (by simp only [real_inner_smul_left, real_inner_smul_right, g20, mul_zero])
    (by simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, e1, xe]; ring)
    (by simp only [real_inner_smul_left, real_inner_smul_right, e1, hc]; ring)
    (by simp only [real_inner_smul_left, real_inner_smul_right, f1]; linear_combination ⟪h, f 1⟫_ℝ * t1)
    (by simp only [real_inner_smul_left, real_inner_smul_right, f1, hc]; ring)
    (by simp only [real_inner_smul_left, real_inner_smul_right, e12, mul_zero]) (by simp only [real_inner_smul_left, real_inner_smul_right, f12, mul_zero])
    (by simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, g1, xg]; ring)
    (by simp only [real_inner_smul_left, real_inner_smul_right, g2]; linear_combination ⟪h, g 2⟫_ℝ * t2)
    (by simp only [real_inner_smul_left, real_inner_smul_right, g0]; linear_combination ⟪h, g 0⟫_ℝ * t3)
  have AA : ⟪h - ⟪h, x⟫_ℝ • x, h - ⟪h, x⟫_ℝ • x⟫_ℝ = 1 - ⟪h, x⟫_ℝ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hh, xx, hc x]; ring
  rw [AA, hh] at this
  simp only [real_inner_smul_left, real_inner_smul_right, e2, f2] at this
  linarith

end FourBases
