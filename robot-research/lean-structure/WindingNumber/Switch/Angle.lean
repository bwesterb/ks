/- Copied from the library SwitchCycles (M175, math-model 051m); only the namespace and the imports are changed. -/
import WindingNumber.Switch.Statement
import QuadrantSwitches.Groups

/-! The turn between the projections of two perpendicular rays: formula (1), and the formula with the arc sine. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches Real

namespace WindingNumber

variable {p a b y z : E}

theorem quad_polar {X Y : ℝ} (h : ¬(X = 0 ∧ Y = 0)) : ∃ r : ℝ, 0 < r ∧ 0 ≤ QuadrantSwitches.residue X Y ∧
    X = r * cos (π / 2 * (quad X Y).val + arctan (QuadrantSwitches.residue X Y)) ∧
    Y = r * sin (π / 2 * (quad X Y).val + arctan (QuadrantSwitches.residue X Y)) := by
  obtain ⟨P, R, hP, hR, e, c⟩ := quad_form h
  have q : 0 < √(1 + (R / P) ^ 2) := sqrt_pos.2 (by positivity)
  have hc : P = (P * √(1 + (R / P) ^ 2)) * cos (arctan (R / P)) := by rw [cos_arctan]; field_simp
  have hs : R = (P * √(1 + (R / P) ^ 2)) * sin (arctan (R / P)) := by rw [sin_arctan]; field_simp
  refine ⟨P * √(1 + (R / P) ^ 2), by positivity, by rw [e]; positivity, ?_⟩
  rw [e]
  have v1 : ((1 : ZMod 4).val : ℝ) = 1 := by norm_num [show (1 : ZMod 4).val = 1 from rfl]
  have v2 : ((2 : ZMod 4).val : ℝ) = 2 := by norm_num [show (2 : ZMod 4).val = 2 from rfl]
  have v3 : ((3 : ZMod 4).val : ℝ) = 3 := by norm_num [show (3 : ZMod 4).val = 3 from rfl]
  generalize arctan (R / P) = α at *
  generalize P * √(1 + (R / P) ^ 2) = r at *
  rcases c with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> rw [h]
  · simpa [h1, h2] using ⟨hc, hs⟩
  · rw [v1, show π / 2 * 1 + α = α + π / 2 by ring, cos_add_pi_div_two, sin_add_pi_div_two]
    exact ⟨by linarith, by linarith⟩
  · rw [v2, show π / 2 * 2 + α = α + π by ring, cos_add_pi, sin_add_pi]
    exact ⟨by linarith, by linarith⟩
  · rw [v3, show π / 2 * 3 + α = α + π / 2 + π by ring, cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two]
    exact ⟨by linarith, by linarith⟩

/-- Perpendicular to a ray that is not horizontal: not on the line of the pole. -/
theorem off_of_orth (hz : ⟪p, z⟫_ℝ ≠ 0) (o : ⟪y, z⟫_ℝ = 0) (hy : ⟪p, y⟫_ℝ ≠ 0) (r : ℝ) : y ≠ r • p := by
  rintro rfl
  rw [real_inner_smul_left] at o
  rcases mul_eq_zero.1 o with h | h
  · exact hy (by rw [h]; simp)
  · exact hz h

theorem phase_mem (p a b y : E) (hp : p ≠ 0) (X : Axes p a b) (hy : ∀ r : ℝ, y ≠ r • p) :
    0 ≤ phase p a b y ∧ phase p a b y < 1 := by
  obtain ⟨-, -, h, -⟩ := quad_polar (X.plane' hp hy)
  have h1 := pi_pos
  unfold phase
  constructor
  · exact div_nonneg (arctan_nonneg.2 h) (by linarith)
  · rw [div_lt_one (by linarith)]; exact arctan_lt_pi_div_two _

theorem proj_polar (hp : p ≠ 0) (X : Axes p a b) (hy : ∀ r : ℝ, y ≠ r • p) :
    ∃ r : ℝ, 0 < r ∧ proj p a b y =
      r * (((cos (π / 2 * ((quadrant p a b y).val + phase p a b y)) : ℝ) : ℂ) +
        ((sin (π / 2 * ((quadrant p a b y).val + phase p a b y)) : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨r, h0, -, h1, h2⟩ := quad_polar (X.plane' hp hy)
  have e : π / 2 * ((quadrant p a b y).val + phase p a b y) =
      π / 2 * (quadrant p a b y).val + arctan (angle p a b y) := by
    have := pi_pos
    unfold phase; field_simp
  refine ⟨r, h0, ?_⟩
  rw [e]
  change _ = r * cos (π / 2 * (quadrant p a b y).val + arctan (angle p a b y)) at h1
  change _ = r * sin (π / 2 * (quadrant p a b y).val + arctan (angle p a b y)) at h2
  generalize cos (π / 2 * (quadrant p a b y).val + arctan (angle p a b y)) = c at *
  generalize sin (π / 2 * (quadrant p a b y).val + arctan (angle p a b y)) = s at *
  apply Complex.ext
  · simpa [proj] using h1
  · simpa [proj] using h2

theorem proj_dot (hp : p ≠ 0) (X : Axes p a b) (hy : ⟪p, y⟫_ℝ ≠ 0) (hz : ⟪p, z⟫_ℝ ≠ 0) (o : ⟪y, z⟫_ℝ = 0) :
    (proj p a b y).re * (proj p a b z).re + (proj p a b y).im * (proj p a b z).im = -(|⟪p, y⟫_ℝ| / ‖p‖ * (|⟪p, z⟫_ℝ| / ‖p‖)) := by
  have s : ∀ y : E, ⟪p, y⟫_ℝ ≠ 0 → QuadrantSwitches.side p y * ⟪p, y⟫_ℝ = |⟪p, y⟫_ℝ| := by
    intro y _
    unfold QuadrantSwitches.side; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.1 h)]; ring
  rw [X.inner hp] at o
  rw [← s y hy, ← s z hz]
  simp only [proj]
  rw [div_mul_div_comm, div_eq_mul_inv, mul_inv]
  linear_combination QuadrantSwitches.side p y * QuadrantSwitches.side p z * o

/-- **Formula (1).**  For perpendicular `y`, `z`, not horizontal: the turn is `D + φ(z) - φ(y)` quarter turns, with `D` the
difference of the quadrants, and it is strictly between 90 and 270 degrees. -/
theorem turn_eq (hp : p ≠ 0) (X : Axes p a b) (hy : ⟪p, y⟫_ℝ ≠ 0) (hz : ⟪p, z⟫_ℝ ≠ 0) (o : ⟪y, z⟫_ℝ = 0) :
    turn p a b y z = π / 2 * ((quadrant p a b z - quadrant p a b y).val + phase p a b z - phase p a b y) ∧
      π / 2 < turn p a b y z ∧ turn p a b y z < 3 * (π / 2) ∧
      cos (turn p a b y z) = -(slope p a b y * slope p a b z) := by
  have oy := off_of_orth hz o hy
  have oz := off_of_orth hy (by rwa [real_inner_comm]) hz
  obtain ⟨r, r0, hr⟩ := proj_polar hp X oy
  obtain ⟨q, q0, hq⟩ := proj_polar hp X oz
  obtain ⟨f0, f1⟩ := phase_mem p a b y hp X oy
  obtain ⟨g0, g1⟩ := phase_mem p a b z hp X oz
  have dot := proj_dot hp X hy hz o
  have ny : ‖proj p a b y‖ = r := by
    rw [hr, norm_mul, Complex.ofReal_cos, Complex.ofReal_sin, Complex.norm_cos_add_sin_mul_I]; simp [abs_of_pos r0]
  have nz : ‖proj p a b z‖ = q := by
    rw [hq, norm_mul, Complex.ofReal_cos, Complex.ofReal_sin, Complex.norm_cos_add_sin_mul_I]; simp [abs_of_pos q0]
  have hy' : 0 < |⟪p, y⟫_ℝ| / ‖p‖ := div_pos (abs_pos.2 hy) (norm_pos_iff.2 hp)
  have hz' : 0 < |⟪p, z⟫_ℝ| / ‖p‖ := div_pos (abs_pos.2 hz) (norm_pos_iff.2 hp)
  have ey : slope p a b y = |⟪p, y⟫_ℝ| / ‖p‖ / r := by unfold slope; rw [ny]
  have ez : slope p a b z = |⟪p, z⟫_ℝ| / ‖p‖ / q := by unfold slope; rw [nz]
  have ay : ((Complex.arg (proj p a b y) : ℝ) : Real.Angle) = (π / 2 * ((quadrant p a b y).val + phase p a b y) : ℝ) := by
    have := Complex.arg_mul_cos_add_sin_mul_I_coe_angle r0 ((π / 2 * ((quadrant p a b y).val + phase p a b y) : ℝ) : Real.Angle)
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe] at this
    rw [hr]; exact this
  have az : ((Complex.arg (proj p a b z) : ℝ) : Real.Angle) = (π / 2 * ((quadrant p a b z).val + phase p a b z) : ℝ) := by
    have := Complex.arg_mul_cos_add_sin_mul_I_coe_angle q0 ((π / 2 * ((quadrant p a b z).val + phase p a b z) : ℝ) : Real.Angle)
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe] at this
    rw [hq]; exact this
  have D : ∃ n : ℤ, ((quadrant p a b z - quadrant p a b y).val : ℝ) = (quadrant p a b z).val - (quadrant p a b y).val + 4 * n := by
    have : ∀ i j : ZMod 4, ∃ n ∈ [(0 : ℤ), 1], ((i - j).val : ℤ) = i.val - j.val + 4 * n := by decide
    obtain ⟨n, -, h⟩ := this (quadrant p a b z) (quadrant p a b y)
    exact ⟨n, by exact_mod_cast h⟩
  obtain ⟨n, hn⟩ := D
  have D0 : (0 : ℝ) ≤ (quadrant p a b z - quadrant p a b y).val := Nat.cast_nonneg _
  have D3 : ((quadrant p a b z - quadrant p a b y).val : ℝ) ≤ 3 := by
    exact_mod_cast Nat.le_of_lt_succ (ZMod.val_lt (quadrant p a b z - quadrant p a b y))
  generalize ((quadrant p a b z - quadrant p a b y).val : ℝ) = d at *
  generalize ((quadrant p a b z).val : ℝ) = kz at *
  generalize ((quadrant p a b y).val : ℝ) = ky at *
  generalize phase p a b y = φ at *
  generalize phase p a b z = ψ at *
  have pp := pi_pos
  have cs : cos (π / 2 * (d + ψ - φ)) = cos (π / 2 * (kz + ψ) - π / 2 * (ky + φ)) := by
    rw [← cos_add_int_mul_two_pi (π / 2 * (kz + ψ) - π / 2 * (ky + φ)) n, hn]; congr 1; ring
  have cd : r * q * cos (π / 2 * (d + ψ - φ)) = -(|⟪p, y⟫_ℝ| / ‖p‖ * (|⟪p, z⟫_ℝ| / ‖p‖)) := by
    rw [← dot, cs, cos_sub, hr, hq]
    generalize cos (π / 2 * (kz + ψ)) = c₁
    generalize sin (π / 2 * (kz + ψ)) = c₂
    generalize cos (π / 2 * (ky + φ)) = c₃
    generalize sin (π / 2 * (ky + φ)) = c₄
    simp; ring
  have cn : cos (π / 2 * (d + ψ - φ)) < 0 := by
    by_contra! hc
    have := mul_nonneg (mul_pos r0 q0).le hc
    have := mul_pos hy' hz'
    linarith
  have l1 : π / 2 < π / 2 * (d + ψ - φ) := by
    by_contra! hc
    exact absurd (cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) hc) (not_le.2 cn)
  have l2 : π / 2 * (d + ψ - φ) < 3 * (π / 2) := by
    by_contra! hc
    have := cos_nonneg_of_neg_pi_div_two_le_of_le (x := π / 2 * (d + ψ - φ) - 2 * π) (by linarith) (by nlinarith)
    rw [cos_sub_two_pi] at this
    exact absurd this (not_le.2 cn)
  have te : turn p a b y z = π / 2 * (d + ψ - φ) := by
    unfold turn
    rw [toIcoMod_eq_iff]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have e : ((Complex.arg (proj p a b z) - Complex.arg (proj p a b y) : ℝ) : Real.Angle) = (π / 2 * (d + ψ - φ) : ℝ) := by
      rw [Real.Angle.coe_sub, ay, az, ← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      exact ⟨-n, by rw [hn]; push_cast; ring⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 e
    exact ⟨k, by rw [zsmul_eq_mul]; linarith⟩
  rw [te]
  refine ⟨rfl, l1, l2, ?_⟩
  rw [ey, ez]
  have := r0.ne'; have := q0.ne'
  field_simp
  field_simp at cd
  linarith

/-- The price of a step, and that of the opposite step, which is two minus this. -/
theorem edgePrice_eq (hp : p ≠ 0) (X : Axes p a b) (hy : ⟪p, y⟫_ℝ ≠ 0) (hz : ⟪p, z⟫_ℝ ≠ 0) (o : ⟪y, z⟫_ℝ = 0) :
    edgePrice p a b y z = ((quadrant p a b z - quadrant p a b y).val : ℝ) - 1 + phase p a b z - phase p a b y ∧
      0 < edgePrice p a b y z ∧ edgePrice p a b y z < 2 ∧ edgePrice p a b z y = 2 - edgePrice p a b y z := by
  obtain ⟨h1, h2, h3, -⟩ := turn_eq hp X hy hz o
  obtain ⟨g1, g2, g3, -⟩ := turn_eq hp X hz hy (by rwa [real_inner_comm])
  have pp := pi_pos
  have e : ∀ y z, edgePrice p a b y z = turn p a b y z / (π / 2) - 1 := fun y z => by unfold edgePrice; field_simp
  have k1 : turn p a b y z / (π / 2) = (quadrant p a b z - quadrant p a b y).val + phase p a b z - phase p a b y := by
    rw [h1]; field_simp
  have k2 : turn p a b z y / (π / 2) = (quadrant p a b y - quadrant p a b z).val + phase p a b y - phase p a b z := by
    rw [g1]; field_simp
  have l1 : 1 < turn p a b y z / (π / 2) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have l2 : turn p a b y z / (π / 2) < 3 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have n : quadrant p a b z - quadrant p a b y ≠ 0 := by
    intro h
    have oy := off_of_orth hz o hy
    have oz := off_of_orth hy (by rwa [real_inner_comm]) hz
    obtain ⟨f0, f1⟩ := phase_mem p a b y hp X oy
    obtain ⟨g0, g1⟩ := phase_mem p a b z hp X oz
    rw [k1, h] at l1; simp at l1; linarith
  have v : ∀ i : ZMod 4, i ≠ 0 → (-i).val + i.val = 4 := by decide
  have v' := v _ n
  rw [neg_sub] at v'
  have v'' : ((quadrant p a b y - quadrant p a b z).val : ℝ) + (quadrant p a b z - quadrant p a b y).val = 4 := by exact_mod_cast v'
  rw [e, e, k2, k1]
  rw [k1] at l1 l2
  exact ⟨by ring, by linarith, by linarith, by linarith⟩

/-- **The price in terms of the heights**: the smaller of the two prices of a perpendicular pair is `asin (ρ ρ') / 90°`. -/
theorem min_price (hp : p ≠ 0) (X : Axes p a b) (hy : ⟪p, y⟫_ℝ ≠ 0) (hz : ⟪p, z⟫_ℝ ≠ 0) (o : ⟪y, z⟫_ℝ = 0) :
    min (edgePrice p a b y z) (edgePrice p a b z y) = arcsin (slope p a b y * slope p a b z) / (π / 2) := by
  obtain ⟨-, h2, h3, h4⟩ := turn_eq hp X hy hz o
  obtain ⟨-, -, -, h5⟩ := edgePrice_eq hp X hy hz o
  have pp := pi_pos
  rw [h5]
  unfold edgePrice
  rcases le_total (turn p a b y z) π with c | c
  · have : arcsin (slope p a b y * slope p a b z) = turn p a b y z - π / 2 := by
      rw [← neg_neg (slope p a b y * _), ← h4, ← sin_sub_pi_div_two, arcsin_sin (by linarith) (by linarith)]
    rw [this, min_eq_left]
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (by linarith)]; linarith
  · have : arcsin (slope p a b y * slope p a b z) = 3 * (π / 2) - turn p a b y z := by
      rw [← neg_neg (slope p a b y * _), ← h4, ← cos_two_pi_sub, ← sin_sub_pi_div_two, arcsin_sin (by linarith) (by linarith)]; ring
    rw [this, min_eq_right]
    · field_simp; ring
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by linarith)]; linarith

end WindingNumber
