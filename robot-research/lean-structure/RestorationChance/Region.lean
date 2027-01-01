import RestorationChance.Statement
import RestoredHoles.Restore

/-! # In the region the event occurs (062d, section 3 and section 7)

`evt_of_region`: if the coordinates of `X`, `Y`, `N` are `x/R`, `y/W` and `x × y/(RW)` with `x = (p, q, 1)`, `y = (-u, -v, 1)`, the frame is in the event. -/

open TriangleRules FrameCover HoleLimits RestoredHoles
open scoped InnerProductSpace

namespace RestorationChance

theorem mx_two {c : Fin 3 → ℝ} (h0 : |c 0| < |c 2|) (h1 : |c 1| < |c 2|) : mx c = |c 2| := by
  unfold mx; rw [max_eq_right h1.le, max_eq_right h0.le]

theorem forall_ne {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j : Fin 3, j ≠ 2 → P j := by
  intro j hj; fin_cases j
  · exact h0
  · exact h1
  · exact absurd rfl hj

/-- Scaling by a positive number. -/
theorem beats_scale {y x : Fin 3 → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : Beats (fun i => r * y i) (fun i => s * x i)) : Beats y x := by
  have m : ∀ {k : ℝ} (_ : 0 < k) (c : Fin 3 → ℝ), mx (fun i => k * c i) = k * mx c := fun {k} hk c => by
    unfold mx; simp only [abs_mul, abs_of_pos hk, mul_max_of_nonneg _ _ hk.le]
  have n : ∀ {k : ℝ} (_ : 0 < k) (c : Fin 3 → ℝ), nn (fun i => k * c i) = k * nn c := fun {k} hk c => by
    unfold nn; simp only [abs_mul, abs_of_pos hk]; ring
  obtain ⟨⟨i, h1, h2⟩, h3⟩ := h
  rw [m hs, abs_mul, abs_of_pos hs] at h1
  rw [m hr, abs_mul, abs_of_pos hr] at h2
  rw [n hr, n hs, m hr, m hs] at h3
  refine ⟨⟨i, mul_left_cancel₀ hs.ne' h1, mul_left_cancel₀ hr.ne' h2⟩, ?_⟩
  have : r * s * (nn y * mx x) ≤ r * s * (nn x * mx y) := by linarith
  exact le_of_mul_le_mul_left this (mul_pos hr hs)

/-- Comparison of two rays with the label 2. -/
theorem beats_two {y x : Fin 3 → ℝ} (x0 : |x 0| < |x 2|) (x1 : |x 1| < |x 2|) (y0 : |y 0| < |y 2|) (y1 : |y 1| < |y 2|)
    (h : (|y 0| + |y 1|) * |x 2| ≤ (|x 0| + |x 1|) * |y 2|) : Beats y x := by
  refine ⟨⟨2, (mx_two x0 x1).symm, (mx_two y0 y1).symm⟩, ?_⟩
  rw [mx_two x0 x1, mx_two y0 y1]; unfold nn; linarith

variable {a b p q u : ℝ}

/-- `tan s < k` in the form `c · sin < k' · cos`. -/
theorem trig {t c d : ℝ} (ht : 0 < Real.cos t) (hd : 0 < d) (h : c / d < Real.tan t) : c * Real.cos t < d * Real.sin t := by
  rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hd ht] at h; linarith

set_option maxHeartbeats 2000000 in
theorem evt_of_region (ha : Real.pi / 18 ≤ a) (ha' : a ≤ Real.pi / 3) (hb : 0 < b) (hb' : b < Real.pi / 3) (H : Region a b p q u) {e : Fin 3 → E} {X Y N : E}
    (x0 : coo e X 0 = (RR p q)⁻¹ * p) (x1 : coo e X 1 = (RR p q)⁻¹ * q) (x2 : coo e X 2 = (RR p q)⁻¹)
    (y0 : coo e Y 0 = (WW p q u)⁻¹ * -u) (y1 : coo e Y 1 = (WW p q u)⁻¹ * -vv p q u) (y2 : coo e Y 2 = (WW p q u)⁻¹)
    (n0 : coo e N 0 = (RR p q)⁻¹ * (WW p q u)⁻¹ * (q + vv p q u)) (n1 : coo e N 1 = (RR p q)⁻¹ * (WW p q u)⁻¹ * -(u + p))
    (n2 : coo e N 2 = (RR p q)⁻¹ * (WW p q u)⁻¹ * (q * u - p * vv p q u)) : e ∈ Evt X Y N a b := by
  have pi := Real.pi_pos
  have R0 : 0 < RR p q := Real.sqrt_pos.2 (by positivity)
  have W0 : 0 < WW p q u := Real.sqrt_pos.2 (by positivity)
  have q0 : 0 < q := H.p0.trans H.pq
  have rel : p * u + q * vv p q u = 1 := by unfold vv; field_simp; ring
  obtain ⟨hp0, hpq, hq1, hv0, hvu, hu1, lose, arcA, arcB, D0, low, high⟩ := H
  unfold DD at D0 low
  generalize vv p q u = v at *
  generalize RR p q = R at *
  generalize WW p q u = W at *
  have u0 : 0 < u := hv0.trans hvu
  have RW : 0 < R * W := mul_pos R0 W0
  have t0 : 0 < q * u - p * v := by
    have := mul_pos hp0 (sub_pos.2 hvu); have := mul_pos u0 (sub_pos.2 hpq); linarith
  have ri : 0 < R⁻¹ := inv_pos.2 R0
  have wi : 0 < W⁻¹ := inv_pos.2 W0
  have ax' : |R⁻¹| = R⁻¹ := abs_of_pos ri
  have aw' : |W⁻¹| = W⁻¹ := abs_of_pos wi
  have cosb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sinb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have cosa : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cosc : 0 < Real.cos (Real.pi / 18) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sina : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sinc : 0 < Real.sin (Real.pi / 18) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- x and y have the label 2
  have hx0 : |coo e X 0| < |coo e X 2| := by rw [x0, x2, abs_mul, ax', abs_of_pos hp0]; exact mul_lt_of_lt_one_right ri (hpq.trans hq1)
  have hx1 : |coo e X 1| < |coo e X 2| := by rw [x1, x2, abs_mul, ax', abs_of_pos q0]; exact mul_lt_of_lt_one_right ri hq1
  have hy0 : |coo e Y 0| < |coo e Y 2| := by rw [y0, y2, abs_mul, aw', abs_neg, abs_of_pos u0]; exact mul_lt_of_lt_one_right wi hu1
  have hy1 : |coo e Y 1| < |coo e Y 2| := by rw [y1, y2, abs_mul, aw', abs_neg, abs_of_pos hv0]; exact mul_lt_of_lt_one_right wi (hvu.trans hu1)
  -- the two inequalities for `b`
  have lo' := trig cosb D0 low
  have den : 0 < q * (1 - u) + v * (1 + p) := by have := mul_pos q0 (sub_pos.2 hu1); have := mul_pos hv0 (by linarith : 0 < 1 + p); linarith
  have hi' : Real.sin b * (q * (1 - u) + v * (1 + p)) < (1 - p) * W * Real.cos b := by
    rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ cosb den] at high; linarith
  -- the two inequalities for the arcs
  have e0 : u - (1 - q) / p = q * (1 - v) / p := by field_simp; linear_combination rel
  have dA : 0 < q * (1 + u * ((1 - q) / p) + v) := mul_pos q0 (by have := mul_pos u0 (div_pos (sub_pos.2 hq1) hp0); linarith)
  have A1 := trig cosa dA arcA
  rw [e0] at A1
  have A2 : R * (1 - v) * Real.cos a < (u + p - (q * u - p * v)) * Real.sin a := by
    have k : 0 < q / p := div_pos q0 hp0
    have l : q * (1 - v) / p * R * Real.cos a = q / p * (R * (1 - v) * Real.cos a) := by ring
    have r : q * (1 + u * ((1 - q) / p) + v) * Real.sin a = q / p * ((u + p - (q * u - p * v)) * Real.sin a) := by field_simp; ring
    rw [l, r] at A1
    exact lt_of_mul_lt_mul_left A1 k.le
  have dB : 0 < q * (1 + u + v * ((1 - p) / q)) := mul_pos q0 (by have := mul_pos hv0 (div_pos (by linarith : 0 < 1 - p) q0); linarith)
  have B1 := trig cosc dB arcB
  have B2 : R * (1 - u) * Real.cos (Real.pi / 18) < (q + v + (q * u - p * v)) * Real.sin (Real.pi / 18) := by
    have r : q * (1 + u + v * ((1 - p) / q)) = q + v + (q * u - p * v) := by field_simp; ring
    rw [r] at B1; linarith
  refine ⟨2, ⟨forall_ne hx0 hx1, forall_ne hy0 hy1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun t ht => ?_⟩
  · rw [x2, n2]; positivity
  · rw [y2, n2]; positivity
  · refine beats_two hx0 hx1 hy0 hy1 ?_
    rw [x0, x1, x2, y0, y1, y2, abs_mul, abs_mul, abs_mul, abs_mul, ax', aw', abs_neg, abs_neg, abs_of_pos hp0, abs_of_pos q0, abs_of_pos u0, abs_of_pos hv0]
    have := mul_lt_mul_of_pos_left lose (mul_pos wi ri)
    linarith
  · -- the other neighbour of `y`
    have z : ∀ i, coo e (Real.cos b • X + Real.sin b • N) i = Real.cos b * coo e X i + Real.sin b * coo e N i := fun i => by
      unfold coo; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have z0 : R * W * coo e (Real.cos b • X + Real.sin b • N) 0 = Real.cos b * (W * p) + Real.sin b * (q + v) := by rw [z, x0, n0]; field_simp
    have z1 : R * W * coo e (Real.cos b • X + Real.sin b • N) 1 = Real.cos b * (W * q) - Real.sin b * (u + p) := by rw [z, x1, n1]; field_simp; ring
    have z2 : R * W * coo e (Real.cos b • X + Real.sin b • N) 2 = Real.cos b * W + Real.sin b * (q * u - p * v) := by rw [z, x2, n2]; field_simp
    have yy : ∀ i, W * coo e Y i = ![-u, -v, 1] i := fun i => by fin_cases i <;> simp [y0, y1, y2, W0.ne']
    refine beats_scale RW W0 ?_
    have p0' : 0 < Real.cos b * (W * p) + Real.sin b * (q + v) := by positivity
    have p2' : 0 < Real.cos b * W + Real.sin b * (q * u - p * v) := by positivity
    have l0 : Real.cos b * (W * p) + Real.sin b * (q + v) < Real.cos b * W + Real.sin b * (q * u - p * v) := by linarith
    have l1 : Real.cos b * (W * q) - Real.sin b * (u + p) < Real.cos b * W + Real.sin b * (q * u - p * v) := by
      have : 0 < Real.cos b * W * (1 - q) := mul_pos (mul_pos cosb W0) (by linarith)
      have : 0 < Real.sin b * (q * u - p * v + u + p) := mul_pos sinb (by linarith)
      linarith
    have p1' : 0 < Real.cos b * (W * q) - Real.sin b * (u + p) := by
      have s : v * (Real.cos b * (W * q) - Real.sin b * (u + p)) = (Real.cos b * W + Real.sin b * (q * u - p * v)) - u * (Real.cos b * (W * p) + Real.sin b * (q + v)) := by
        linear_combination (Real.cos b * W) * rel
      have : 0 < v * (Real.cos b * (W * q) - Real.sin b * (u + p)) := by
        rw [s]; have := mul_pos (sub_pos.2 hu1) p0'; linarith
      exact pos_of_mul_pos_right this hv0.le
    refine beats_two ?_ ?_ ?_ ?_ ?_ <;> simp only [z0, z1, z2, yy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_neg, abs_one, abs_of_pos u0, abs_of_pos hv0, abs_of_pos p0', abs_of_pos p1',
      abs_of_pos p2']
    · exact hu1
    · linarith
    · exact l0
    · exact l1
    · linarith
  · -- no other neighbour of `x` with the label 2
    obtain ⟨t1, t2⟩ := ht
    have st : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have w : ∀ i, coo e (Real.cos t • Y + Real.sin t • N) i = Real.cos t * coo e Y i + Real.sin t * coo e N i := fun i => by
      unfold coo; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have w0 : R * W * coo e (Real.cos t • Y + Real.sin t • N) 0 = -(Real.cos t * R * u) + Real.sin t * (q + v) := by rw [w, y0, n0]; field_simp
    have w1 : R * W * coo e (Real.cos t • Y + Real.sin t • N) 1 = -(Real.cos t * R * v) - Real.sin t * (u + p) := by rw [w, y1, n1]; field_simp; ring
    have w2 : R * W * coo e (Real.cos t • Y + Real.sin t • N) 2 = Real.cos t * R + Real.sin t * (q * u - p * v) := by rw [w, y2, n2]; field_simp
    -- monotone in the angle
    have mA : Real.cos t * Real.sin a ≤ Real.sin t * Real.cos a := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - a) (by linarith) (by linarith)
      rw [Real.sin_sub] at this; linarith
    have mB : 0 ≤ Real.sin t * Real.cos (Real.pi / 18) + Real.cos t * Real.sin (Real.pi / 18) := by
      rw [← Real.sin_add]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have A3 : R * (1 - v) * Real.cos t < (u + p - (q * u - p * v)) * Real.sin t := by
      have g : 0 < R * (1 - v) := mul_pos R0 (by linarith)
      have h1 := mul_le_mul_of_nonneg_left mA g.le
      have h2 := mul_lt_mul_of_pos_left A2 st
      have : Real.sin a * (R * (1 - v) * Real.cos t) < Real.sin a * ((u + p - (q * u - p * v)) * Real.sin t) := by linarith
      exact lt_of_mul_lt_mul_left this sina.le
    have B3 : 0 < (q + v + (q * u - p * v)) * Real.sin t + R * (1 - u) * Real.cos t := by
      have g : 0 < R * (1 - u) := mul_pos R0 (by linarith)
      have h1 := mul_nonneg g.le mB
      have h2 := mul_lt_mul_of_pos_left B2 st
      have : 0 < Real.sin (Real.pi / 18) * ((q + v + (q * u - p * v)) * Real.sin t + R * (1 - u) * Real.cos t) := by linarith
      exact pos_of_mul_pos_right this sinc.le
    have sc : ∀ i, |coo e (Real.cos t • Y + Real.sin t • N) i| = (R * W)⁻¹ * |R * W * coo e (Real.cos t • Y + Real.sin t • N) i| := fun i => by
      rw [abs_mul, abs_of_pos RW, inv_mul_cancel_left₀ RW.ne']
    have iw : 0 < (R * W)⁻¹ := inv_pos.2 RW
    unfold mx
    rcases le_or_gt 0 (Real.cos t * R + Real.sin t * (q * u - p * v)) with s | s
    · refine lt_max_of_lt_right (lt_max_of_lt_left ?_)
      rw [sc, sc 1, w1, w2, abs_of_nonneg s]
      refine mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ (neg_le_abs _)) iw
      linarith
    · refine lt_max_of_lt_left ?_
      rw [sc, sc 0, w0, w2, abs_of_neg s]
      refine mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ (le_abs_self _)) iw
      linarith

end RestorationChance
