import AngularCost.Price

/-! One step of a ring of right angles, seen from the pole: the turn on the circle of projected lines. -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches

namespace AngularCost

variable {p a b v w : E}

/-- The projected line of `v`, in half turns. -/
noncomputable def place (a b v : E) : ℝ := (flat a b v).arg / Real.pi

/-- The longitude of the vector of the line of `v` that points to the side of the pole. -/
noncomputable def up (p a b v : E) : Real.Angle := (((flat a b v).arg + (if ⟪p, v⟫_ℝ < 0 then 1 else 0 : ℤ) * Real.pi : ℝ) : Real.Angle)

/-- What is used of an unmarked ray of a base: it is less than 45 degrees above the horizontal plane. -/
structure Flat (p v : E) : Prop where
  ne : v ≠ 0
  low : ⟪p, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 < 1 / 2

theorem Flat.height_lt (hp : ‖p‖ = 1) (X : Axes p a b) (F : Flat p v) : ⟪p, v⟫_ℝ ^ 2 < ‖flat a b v‖ ^ 2 := by
  have hn : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 F.ne; positivity
  have h := F.low
  rw [div_lt_iff₀ hn, frame_norm hp X v] at h; linarith

theorem Flat.flat_pos (hp : ‖p‖ = 1) (X : Axes p a b) (F : Flat p v) : 0 < ‖flat a b v‖ := by
  have h := lt_of_le_of_lt (sq_nonneg _) (F.height_lt hp X)
  by_contra c
  have : ‖flat a b v‖ = 0 := le_antisymm (not_lt.1 c) (norm_nonneg _)
  rw [this] at h; norm_num at h

theorem Flat.sin_tilt (hp : ‖p‖ = 1) (X : Axes p a b) (F : Flat p v) : Real.sin (tilt p v) = ⟪p, v⟫_ℝ ^ 2 / ‖flat a b v‖ ^ 2 := by
  have h := F.height_lt hp X
  have h0 := F.flat_pos hp X
  have k : 0 ≤ ⟪p, v⟫_ℝ ^ 2 / ‖flat a b v‖ ^ 2 := by positivity
  rw [tilt_eq hp X F.ne, ite_eq_left h, Real.sin_arcsin (by linarith) ((div_le_one (by positivity)).2 h.le)]

theorem Flat.tilt_lt (hp : ‖p‖ = 1) (F : Flat p v) : tilt p v < Real.pi / 2 := by
  obtain ⟨a, b, X⟩ := exists_axes (unit_ne hp)
  have h := F.height_lt hp X
  have h0 := F.flat_pos hp X
  rw [tilt_eq hp X F.ne, ite_eq_left h, Real.arcsin_lt_pi_div_two]
  exact (div_lt_one (by positivity)).2 h

theorem Flat.tilt_pos (hp : ‖p‖ = 1) (F : Flat p v) : 0 < tilt p v ↔ ⟪p, v⟫_ℝ ≠ 0 := by
  obtain ⟨a, b, X⟩ := exists_axes (unit_ne hp)
  have h := F.height_lt hp X
  have h0 := F.flat_pos hp X
  rw [tilt_eq hp X F.ne, ite_eq_left h, Real.arcsin_pos]
  constructor
  · rintro h e; rw [e] at h; norm_num at h
  · intro n; positivity

theorem flat_inner (a b v w : E) : ⟪v, a⟫_ℝ * ⟪w, a⟫_ℝ + ⟪v, b⟫_ℝ * ⟪w, b⟫_ℝ =
    ‖flat a b v‖ * ‖flat a b w‖ * Real.cos ((flat a b w).arg - (flat a b v).arg) := by
  obtain ⟨h1, h2⟩ := flat_arg (flat a b v)
  obtain ⟨h3, h4⟩ := flat_arg (flat a b w)
  rw [Real.cos_sub]
  change (flat a b v).re * (flat a b w).re + (flat a b v).im * (flat a b w).im = _
  rw [← h1, ← h2, ← h3, ← h4]; ring

/-- **One step** between perpendicular flat rays: it is at least a quarter of the circle minus the mean of the two `f`;
at equality the two `f` are equal, and rays that are not horizontal turn by exactly `-(π/2 + f)` around the pole. -/
theorem step_turn (hp : ‖p‖ = 1) (X : Axes p a b) (F : Flat p v) (G : Flat p w) (o : ⟪v, w⟫_ℝ = 0) :
    1 / 2 - (tilt p v + tilt p w) / (2 * Real.pi) ≤ Int.fract (place a b w - place a b v) ∧ Int.fract (place a b w - place a b v) ≠ 0 ∧
      (Int.fract (place a b w - place a b v) = 1 / 2 - (tilt p v + tilt p w) / (2 * Real.pi) → tilt p v = tilt p w ∧
        (0 < tilt p v → up p a b w = up p a b v - ((Real.pi / 2 + tilt p v : ℝ) : Real.Angle))) := by
  have hpi := Real.pi_pos
  set τ := Int.fract (place a b w - place a b v) with hτ
  set q := ⌊place a b w - place a b v⌋ with hq
  set A := tilt p v with hA
  set B := tilt p w with hB
  have A0 := (tilt_mem p v).1
  have B0 := (tilt_mem p w).1
  have A1 := F.tilt_lt hp
  have B1 := G.tilt_lt hp
  have sA := F.sin_tilt hp X
  have sB := G.sin_tilt hp X
  have fv := F.flat_pos hp X
  have fw := G.flat_pos hp X
  rw [← hA] at A0 A1 sA; rw [← hB] at B0 B1 sB
  have t0 : 0 ≤ τ := Int.fract_nonneg _
  have t1 : τ < 1 := Int.fract_lt_one _
  have d : (flat a b w).arg - (flat a b v).arg = Real.pi * τ + q * Real.pi := by
    have := Int.floor_add_fract (place a b w - place a b v)
    rw [← hτ, ← hq] at this
    have e : (flat a b w).arg - (flat a b v).arg = Real.pi * (place a b w - place a b v) := by unfold place; field_simp
    rw [e, ← this]; ring
  have key : ‖flat a b v‖ * ‖flat a b w‖ * Real.cos (Real.pi * τ + q * Real.pi) = -(⟪p, v⟫_ℝ * ⟪p, w⟫_ℝ) := by
    rw [← d, ← flat_inner]; rw [frame_inner hp X] at o; linarith
  have sq1 : ((-1 : ℝ) ^ q) ^ 2 = 1 := by rcases Int.even_or_odd q with h | h <;> simp [h.neg_one_zpow]
  have c2 : Real.cos (Real.pi * τ) ^ 2 = Real.sin A * Real.sin B := by
    have := congrArg (· ^ 2) key
    simp only [Real.cos_add_int_mul_pi, mul_pow, sq1, one_mul, neg_sq] at this
    rw [sA, sB]; field_simp; linarith
  set M := (A + B) / 2 with hM
  have pr : Real.sin M ^ 2 - Real.sin A * Real.sin B = (1 - Real.cos (A - B)) / 2 := by
    have h1 : Real.cos (A + B) = 1 - 2 * Real.sin M ^ 2 := by
      rw [show A + B = 2 * M by rw [hM]; ring, Real.cos_two_mul]; have := Real.sin_sq_add_cos_sq M; linarith
    have h2 := Real.cos_add A B
    have h3 := Real.cos_sub A B
    linarith
  have ys : Real.sin (Real.pi / 2 - Real.pi * τ) = Real.cos (Real.pi * τ) := Real.sin_pi_div_two_sub _
  have sM : 0 ≤ Real.sin M := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have y1 : Real.pi / 2 - Real.pi * τ ≤ M := by
    by_contra! c
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := M) (y := Real.pi / 2 - Real.pi * τ) (by linarith) (by nlinarith) c
    rw [ys] at h
    have := Real.cos_le_one (A - B)
    nlinarith
  have eM : (A + B) / (2 * Real.pi) = M / Real.pi := by rw [hM]; field_simp
  rw [eM]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpi]; linarith
  · rw [h] at y1; linarith
  · have y2 : Real.pi / 2 - Real.pi * τ = M := by rw [h]; field_simp; ring
    rw [← y2, ys, c2, sub_self] at pr
    have AB : A - B = 0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 (by linarith)
    refine ⟨by linarith, fun Apos => ?_⟩
    have MA : M = A := by rw [hM]; linarith
    have sA0 : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi Apos (by linarith)
    have zv : ⟪p, v⟫_ℝ ≠ 0 := (F.tilt_pos hp).1 Apos
    have zw : ⟪p, w⟫_ℝ ≠ 0 := (G.tilt_pos hp).1 (by rw [← hB]; linarith)
    have ct : Real.cos (Real.pi * τ) = Real.sin A := by rw [← ys, y2, MA]
    set j : ℤ := if ⟪p, v⟫_ℝ < 0 then 1 else 0 with hj
    set k : ℤ := if ⟪p, w⟫_ℝ < 0 then 1 else 0 with hk
    have sg : (-1 : ℝ) ^ (k - j) * (⟪p, v⟫_ℝ * ⟪p, w⟫_ℝ) > 0 := by
      rcases lt_or_gt_of_ne zv with h1 | h1 <;> rcases lt_or_gt_of_ne zw with h2 | h2 <;> simp [hj, hk, h1, h2, h1.not_gt, h2.not_gt]
      · exact mul_pos_of_neg_of_neg h1 h2
      · exact mul_neg_of_neg_of_pos h1 h2
      · exact mul_neg_of_pos_of_neg h1 h2
    have odd : Odd (q + (k - j)) := by
      by_contra ev
      rw [Int.not_odd_iff_even] at ev
      have e1 : (-1 : ℝ) ^ q * (-1) ^ (k - j) = 1 := by rw [← zpow_add₀ (by norm_num), ev.neg_one_zpow]
      rw [Real.cos_add_int_mul_pi, ct] at key
      have : ‖flat a b v‖ * ‖flat a b w‖ * Real.sin A * ((-1 : ℝ) ^ q * (-1) ^ (k - j)) = -((-1 : ℝ) ^ (k - j) * (⟪p, v⟫_ℝ * ⟪p, w⟫_ℝ)) := by
        linear_combination (-1 : ℝ) ^ (k - j) * key
      rw [e1] at this
      have : 0 < ‖flat a b v‖ * ‖flat a b w‖ * Real.sin A := by positivity
      linarith
    obtain ⟨n, hn⟩ := odd
    unfold up
    rw [← hj, ← hk, ← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    refine ⟨n + 1, ?_⟩
    have hn' : (q : ℝ) + (k - j) = 2 * n + 1 := by exact_mod_cast hn
    have pt : Real.pi * τ = Real.pi / 2 - A := by linarith
    push_cast
    linear_combination d + pt + Real.pi * hn'

end AngularCost
