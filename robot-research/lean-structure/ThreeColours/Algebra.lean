import ThreeColours.Seventeen
import ThreeColours.Statement18

/-! Five rows for 18 rays without the poles (073c, section 2): vectors with polynomial coordinates in a scaled frame. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

/-- The vector with the coordinates `p` in axes scaled by `√x`, `√y`, `1`. -/
noncomputable def vec (x y : ℝ) (p : Fin 3 → ℝ) : E := !₂[√x * p 0, √y * p 1, p 2]

/-- The form `Q = diag(x, y, 1)`. -/
def qd (x y : ℝ) (p q : Fin 3 → ℝ) : ℝ := x * p 0 * q 0 + y * p 1 * q 1 + p 2 * q 2

/-- The vector at right angles to `p` and `q` for this form. -/
def qc (x y : ℝ) (p q : Fin 3 → ℝ) : Fin 3 → ℝ := ![y * (p 1 * q 2 - p 2 * q 1), x * (p 2 * q 0 - p 0 * q 2), x * y * (p 0 * q 1 - p 1 * q 0)]

variable {x y : ℝ}

theorem inner_vec (hx : 0 < x) (hy : 0 < y) (p q : Fin 3 → ℝ) : ⟪vec x y p, vec x y q⟫_ℝ = qd x y p q := by
  rw [inner_eq]
  have h1 := Real.mul_self_sqrt hx.le
  have h2 := Real.mul_self_sqrt hy.le
  simp only [vec, qd]
  simp
  linear_combination p 0 * q 0 * h1 + p 1 * q 1 * h2

theorem cr_vec (hx : 0 < x) (hy : 0 < y) (p q : Fin 3 → ℝ) : (√x * √y) • cr (vec x y p) (vec x y q) = vec x y (qc x y p q) := by
  have h1 := Real.mul_self_sqrt hx.le
  have h2 := Real.mul_self_sqrt hy.le
  ext i; fin_cases i <;> simp [cr, vec, qc]
  · linear_combination √x * (p 1 * q 2 - p 2 * q 1) * h2
  · linear_combination √y * (p 2 * q 0 - p 0 * q 2) * h1
  · linear_combination y * (p 0 * q 1 - p 1 * q 0) * h1 + √x * √x * (p 0 * q 1 - p 1 * q 0) * h2

theorem vec_smul (c : ℝ) (p : Fin 3 → ℝ) : vec x y (c • p) = c • vec x y p := by
  ext i; fin_cases i <;> simp [vec] <;> ring

/-- `v` is on the line of `p` after the isometry `U`. -/
def On (U : E ≃ₗᵢ[ℝ] E) (x y : ℝ) (v : E) (p : Fin 3 → ℝ) : Prop := ∃ r : ℝ, v = r • U (vec x y p)

/-- **One step**: `w` at right angles to `u` and `v`. -/
theorem On.step (hx : 0 < x) (hy : 0 < y) {U : E ≃ₗᵢ[ℝ] E} {u v w : E} {p q t : Fin 3 → ℝ} {c : ℝ} (hu : On U x y u p) (hv : On U x y v q) (u0 : u ≠ 0) (huv : ∀ r : ℝ, v ≠ r • u)
    (wu : ⟪w, u⟫_ℝ = 0) (wv : ⟪w, v⟫_ℝ = 0) (hc : qc x y p q = c • t) : On U x y w t := by
  obtain ⟨r, hu⟩ := hu
  obtain ⟨s, hv⟩ := hv
  have r0 : r ≠ 0 := by rintro rfl; exact u0 (by rw [hu, zero_smul])
  have s0 : s ≠ 0 := by rintro rfl; exact huv 0 (by rw [hv, zero_smul, zero_smul])
  have hne : cr (vec x y p) (vec x y q) ≠ 0 := cr_ne (fun h => u0 (by rw [hu, h, map_zero, smul_zero])) fun k hk => huv (s * k * r⁻¹) (by
    rw [hv, hk, hu, map_smul, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one])
  rw [hu, real_inner_smul_right] at wu
  rw [hv, real_inner_smul_right] at wv
  have h1 : ⟪U.symm w, vec x y p⟫_ℝ = 0 := by rw [← U.inner_map_map, U.apply_symm_apply]; exact (mul_eq_zero.1 wu).resolve_left r0
  have h2 : ⟪U.symm w, vec x y q⟫_ℝ = 0 := by rw [← U.inner_map_map, U.apply_symm_apply]; exact (mul_eq_zero.1 wv).resolve_left s0
  obtain ⟨k, hk⟩ := parallel_cr hne h1 h2
  have hs : √x * √y ≠ 0 := (mul_pos (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hy)).ne'
  have e : cr (vec x y p) (vec x y q) = ((√x * √y)⁻¹ * c) • vec x y t := by
    rw [mul_smul, eq_inv_smul_iff₀ hs, cr_vec hx hy, hc, vec_smul]
  refine ⟨k * ((√x * √y)⁻¹ * c), ?_⟩
  rw [← U.apply_symm_apply w, hk, e, map_smul, map_smul, smul_smul]

/-- A right angle between two known vectors is an equation. -/
theorem On.contact (hx : 0 < x) (hy : 0 < y) {U : E ≃ₗᵢ[ℝ] E} {u v : E} {p q : Fin 3 → ℝ} (hu : On U x y u p) (hv : On U x y v q) (u0 : u ≠ 0) (v0 : v ≠ 0) : ⟪u, v⟫_ℝ = 0 ↔ qd x y p q = 0 := by
  obtain ⟨r, hu⟩ := hu
  obtain ⟨s, hv⟩ := hv
  rw [orth_smul hu hv u0 v0, inner_vec hx hy]

/-- **The four seeds**: `a ⟂ b, r` and `b ⟂ s`, while `a, s` and `b, r` are not at right angles. -/
theorem seeds {a b r s : E} (a0 : a ≠ 0) (b0 : b ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ar : ⟪a, r⟫_ℝ = 0) (bs : ⟪b, s⟫_ℝ = 0) (as : ⟪a, s⟫_ℝ ≠ 0) (br : ⟪b, r⟫_ℝ ≠ 0)
    (hr : ∀ t : ℝ, r ≠ t • b) (hs : ∀ t : ℝ, s ≠ t • a) :
    ∃ (x y : ℝ) (U : E ≃ₗᵢ[ℝ] E), 0 < x ∧ 0 < y ∧ On U x y a ![1, 0, 0] ∧ On U x y b ![0, 1, 0] ∧ On U x y r ![0, 1, 1] ∧ On U x y s ![1, 0, 1] := by
  have F := frame_cr (norm_nz a0) (norm_nz b0) (inner_nz_zero ab)
  set c := cr (nz a) (nz b)
  have R := F.repr r
  have S := F.repr s
  have ra : ⟪r, nz a⟫_ℝ = 0 := inner_nz_right (by rw [real_inner_comm]; exact ar)
  have sb : ⟪s, nz b⟫_ℝ = 0 := inner_nz_right (by rw [real_inner_comm]; exact bs)
  have ne : ∀ {u v : E}, u ≠ 0 → ⟪u, v⟫_ℝ ≠ 0 → ⟪v, nz u⟫_ℝ ≠ 0 := fun hu h => by
    rw [nz, real_inner_smul_right, real_inner_comm]; exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hu)) h
  have sa := ne a0 as
  have rb := ne b0 br
  rw [ra, zero_smul, zero_add] at R
  rw [sb, zero_smul, add_zero] at S
  have rc : ⟪r, c⟫_ℝ ≠ 0 := fun h => hr (⟪r, nz b⟫_ℝ * ‖b‖⁻¹) (by rw [mul_smul]; exact R.trans (by rw [h, zero_smul, add_zero]; rfl))
  have sc : ⟪s, c⟫_ℝ ≠ 0 := fun h => hs (⟪s, nz a⟫_ℝ * ‖a‖⁻¹) (by rw [mul_smul]; exact S.trans (by rw [h, zero_smul, add_zero]; rfl))
  set α := ⟪s, nz a⟫_ℝ / ⟪s, c⟫_ℝ with hα
  set β := ⟪r, nz b⟫_ℝ / ⟪r, c⟫_ℝ with hβ
  have α0 : α ≠ 0 := div_ne_zero sa sc
  have β0 : β ≠ 0 := div_ne_zero rb rc
  have sg : ∀ {t : ℝ}, t ≠ 0 → ‖t / |t|‖ = 1 ∧ √(t ^ 2) * (t / |t|) = t := fun {t} h => by
    have := abs_ne_zero.2 h
    refine ⟨by rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, div_self this], by rw [Real.sqrt_sq_eq_abs]; field_simp⟩
  obtain ⟨n1, n2, n3, i1, i2, i3⟩ := F
  have F' : IsFrame ((α / |α|) • nz a) ((β / |β|) • nz b) c :=
    ⟨by rw [norm_smul, (sg α0).1, n1, mul_one], by rw [norm_smul, (sg β0).1, n2, mul_one], n3, by rw [real_inner_smul_left, real_inner_smul_right, i1, mul_zero, mul_zero],
      by rw [real_inner_smul_left, i2, mul_zero], by rw [real_inner_smul_left, i3, mul_zero]⟩
  obtain ⟨U, hU⟩ := ofFrame' F'
  have hU' : ∀ p, U (vec (α ^ 2) (β ^ 2) p) = (α * p 0) • nz a + (β * p 1) • nz b + p 2 • c := fun p => by
    rw [hU]
    simp only [vec]
    simp only [smul_smul]
    congr 2
    · congr 1
      change √(α ^ 2) * p 0 * (α / |α|) = _
      linear_combination p 0 * (sg α0).2
    · congr 1
      change √(β ^ 2) * p 1 * (β / |β|) = _
      linear_combination p 1 * (sg β0).2
  have ax : ∀ {u : E}, u ≠ 0 → u = ‖u‖ • nz u := fun h => by rw [nz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  refine ⟨α ^ 2, β ^ 2, U, by positivity, by positivity, ⟨‖a‖ * α⁻¹, ?_⟩, ⟨‖b‖ * β⁻¹, ?_⟩, ⟨⟪r, c⟫_ℝ, ?_⟩, ⟨⟪s, c⟫_ℝ, ?_⟩⟩
  · rw [hU']; conv_lhs => rw [ax a0]
    simp [smul_smul, mul_assoc, α0]
  · rw [hU']; conv_lhs => rw [ax b0]
    simp [smul_smul, mul_assoc, β0]
  · rw [hU']; conv_lhs => rw [R]
    simp [smul_smul, hβ, mul_div_cancel₀ _ rc]
  · rw [hU']; conv_lhs => rw [S]
    simp [smul_smul, hα, mul_div_cancel₀ _ sc]

end ThreeColours
