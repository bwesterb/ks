import Pentagon.Ring
import Partial.Statement

/-!
# Three rings of five: the cut of math-model 014

`IsRing r`: five nonzero vectors of real 3-space, each orthogonal to the next, cyclically (they may coincide).
`diag r i`: `cos²` of the angle between the two neighbours of `r i`; `defect x = 2 - Σ x i`;
`wt x i = 1 - x (i-1) - x (i+1) - defect x`.  All from the library `Pentagon` (math-model 001, 005).
-/

namespace Partial

open TriangleRules Pentagon

/-! ### Proofs -/

theorem tau_ge {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    2 * (r - 3) ^ 2 / (3 * r) + 3 * (t - 2) ^ 2 / (2 * t) ≤
      6 * (1 / r + 1 / t + 1 / (r * t)) + r + 2 * t - 13 := by
  have key : 0 ≤ 6 / (r * t) + r / 3 + t / 2 - 3 := by
    have e : 6 / (r * t) + r / 3 + t / 2 - 3 = (36 + 2 * r ^ 2 * t + 3 * r * t ^ 2 - 18 * r * t) / (6 * (r * t)) := by
      field_simp; ring
    rw [e]
    have := (amgm3 (u := r / 3) (v := t / 2) (by positivity) (by positivity)).1
    refine div_nonneg ?_ (by positivity)
    nlinarith
  have e : 6 * (1 / r + 1 / t + 1 / (r * t)) + r + 2 * t - 13
      = 2 * (r - 3) ^ 2 / (3 * r) + 3 * (t - 2) ^ 2 / (2 * t) + (6 / (r * t) + r / 3 + t / 2 - 3) := by
    field_simp; ring
  rw [e]; linarith

/-- The moment bound in the coordinates `r = z₂`, `t = z₃`. -/
theorem moment_rt {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (1 + r + t) * (r * t / ((r + 1) * (t + 1)) - 1 / 2) ^ 2 ≤
      6 * (1 / r + 1 / t + 1 / (r * t)) + r + 2 * t - 13 := by
  set x := r * t / ((r + 1) * (t + 1)) with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; nlinarith
  by_cases h : 20 ≤ r + t
  · have : (x - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have : (1 + r + t) * (x - 1 / 2) ^ 2 ≤ (1 + r + t) * (1 / 4) := by gcongr
    have : 0 < 6 * (1 / r + 1 / t + 1 / (r * t)) := by positivity
    linarith
  · refine le_trans ?_ (tau_ge hr ht)
    set P := (r - 3) / (4 * (r + 1)) * (t / (t + 1)) with hP
    set Q := (t - 2) / (4 * (t + 1)) with hQ
    have e : x - 1 / 2 = P + Q := by rw [hx, hP, hQ]; field_simp; ring
    have a : P ^ 2 ≤ 3 / 128 * (2 * (r - 3) ^ 2 / (3 * r)) := by
      have g : (t / (t + 1)) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff₀ (by positivity), div_le_one (by positivity)]; linarith
      have : ((r - 3) / (4 * (r + 1))) ^ 2 ≤ 3 / 128 * (2 * (r - 3) ^ 2 / (3 * r)) := by
        have : 3 / 128 * (2 * (r - 3) ^ 2 / (3 * r)) - ((r - 3) / (4 * (r + 1))) ^ 2
            = (r - 3) ^ 2 * (r - 1) ^ 2 / (64 * r * (r + 1) ^ 2) := by field_simp; ring
        have : 0 ≤ (r - 3) ^ 2 * (r - 1) ^ 2 / (64 * r * (r + 1) ^ 2) := by positivity
        linarith
      rw [hP, mul_pow]
      nlinarith [sq_nonneg ((r - 3) / (4 * (r + 1)))]
    have b : Q ^ 2 ≤ 1 / 96 * (3 * (t - 2) ^ 2 / (2 * t)) := by
      have : 1 / 96 * (3 * (t - 2) ^ 2 / (2 * t)) - Q ^ 2
          = (t - 2) ^ 2 * (t - 1) ^ 2 / (64 * t * (t + 1) ^ 2) := by rw [hQ]; field_simp; ring
      have : 0 ≤ (t - 2) ^ 2 * (t - 1) ^ 2 / (64 * t * (t + 1) ^ 2) := by positivity
      linarith
    have a0 : 0 ≤ 2 * (r - 3) ^ 2 / (3 * r) := by positivity
    have b0 : 0 ≤ 3 * (t - 2) ^ 2 / (2 * t) := by positivity
    generalize 2 * (r - 3) ^ 2 / (3 * r) = α at *
    generalize 3 * (t - 2) ^ 2 / (2 * t) = β at *
    rw [e]
    have c : (P + Q) ^ 2 ≤ 1 / 21 * (α + β) := by nlinarith [sq_nonneg (P - 2 * Q)]
    calc (1 + r + t) * (P + Q) ^ 2 ≤ 21 * (1 / 21 * (α + β)) := by
          apply mul_le_mul (by linarith) c (sq_nonneg _) (by norm_num)
      _ = α + β := by ring

/-- `T / D` and `x₀` in the coordinates `r = w₂ / D`, `t = w₃ / D`. -/
theorem coords {x : Fin 5 → ℝ} (h : Tup x) (hD : 0 < defect x) :
    ∃ r t : ℝ, 0 < r ∧ 0 < t ∧ x 0 = r * t / ((r + 1) * (t + 1)) ∧ x 0 = defect x * (1 + r + t) ∧
      T x = defect x * (6 * (1 / r + 1 / t + 1 / (r * t)) + r + 2 * t - 13) := by
  have a := h.wt_div hD 2
  have b := h.wt_div hD 3
  have r0 := div_pos (h.wt_pos hD 2) hD
  have t0 := div_pos (h.wt_pos hD 3) hD
  have f : wt x 0 / defect x = F (wt x 2 / defect x) (wt x 3 / defect x) := h.F_eq hD 0
  have i : x 0 = defect x + wt x 2 + wt x 3 := inverse x 0
  refine ⟨_, _, r0, t0, ?_, ?_, ?_⟩
  · rw [h.five.1, a, b]
    generalize wt x 2 / defect x = r at *
    generalize wt x 3 / defect x = t at *
    field_simp; ring
  · rw [i]; field_simp
  · unfold F at f; rw [← f]; unfold T; field_simp

theorem T_zero {x : Fin 5 → ℝ} (h : Tup x) (hD : defect x = 0) : x 0 ≤ T x := by
  have i : x 0 = defect x + wt x 2 + wt x 3 := inverse x 0
  have := h.wt_nonneg 0; have := h.wt_nonneg 3
  unfold T; linarith

theorem tup_moment {x : Fin 5 → ℝ} (h : Tup x) : x 0 * (x 0 - 1 / 2) ^ 2 ≤ T x := by
  have x0 := h.nonneg 0
  have x1 := h.le_one 0
  rcases h.defect_nonneg.eq_or_lt with e | hD
  · refine le_trans ?_ (T_zero h e.symm)
    have : (x 0 - 1 / 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · obtain ⟨r, t, hr, ht, e1, e2, e3⟩ := coords h hD
    have m := mul_le_mul_of_nonneg_left (moment_rt hr ht) hD.le
    rw [← e1, ← e3, ← mul_assoc, ← e2] at m
    exact m

theorem moment : Moment := fun _ h => tup_moment h.tup

/-- On the middle ring: `3 D - w₃ ≤ 8 D (|x₀ - 1/2| + |x₁ - 1/2|)`. -/
theorem middle {y : Fin 5 → ℝ} (h : Tup y) :
    3 * defect y - wt y 3 ≤ 8 * defect y * (|y 0 - 1 / 2| + |y 1 - 1 / 2|) := by
  rcases h.defect_nonneg.eq_or_lt with e | hD
  · rw [← e]; have := h.wt_nonneg 3; linarith
  · have p := h.lt_one hD
    have w := h.wt_mul 3
    have x3 : y 3 = (1 - y 0) * (1 - y 1) := h.five.2.2.2.1
    have k0 : 1 - y 0 ≤ 1 / 2 + |y 0 - 1 / 2| := by have := neg_abs_le (y 0 - 1 / 2); linarith
    have k1 : 1 - y 1 ≤ 1 / 2 + |y 1 - 1 / 2| := by have := neg_abs_le (y 1 - 1 / 2); linarith
    have a0 := abs_nonneg (y 0 - 1 / 2)
    have a1 := abs_nonneg (y 1 - 1 / 2)
    generalize |y 0 - 1 / 2| = α at *
    generalize |y 1 - 1 / 2| = β at *
    have x3' : y 3 ≤ (1 / 2 + α) * (1 / 2 + β) := by
      rw [x3]; exact mul_le_mul k0 k1 (by linarith [p 1]) (by linarith)
    have y3 := h.pos hD 3
    -- `(4 - 8α - 8β) y₃ ≤ 1`
    have k : (4 - 8 * (α + β)) * y 3 ≤ 1 := by
      rcases le_total (4 - 8 * (α + β)) 0 with s | s
      · nlinarith
      · calc _ ≤ (4 - 8 * (α + β)) * ((1 / 2 + α) * (1 / 2 + β)) := mul_le_mul_of_nonneg_left x3' s
          _ ≤ 1 := by nlinarith [mul_nonneg a0 a1, mul_nonneg a0 s, mul_nonneg a1 s, sq_nonneg (α - β), sq_nonneg (α + β)]
    have : (3 * defect y - wt y 3 - 8 * defect y * (α + β)) * y 3 ≤ 0 := by
      have : (3 * defect y - wt y 3 - 8 * defect y * (α + β)) * y 3
          = defect y * ((4 - 8 * (α + β)) * y 3 - 1) := by linear_combination -w
      rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith)
    by_contra hc
    have := mul_pos (by linarith : 0 < 3 * defect y - wt y 3 - 8 * defect y * (α + β)) y3
    linarith

theorem defect_le_diag {y : Fin 5 → ℝ} (h : Tup y) (i : Fin 5) : defect y ≤ y i := by
  have := inverse y i; have := h.wt_nonneg (i + 2); have := h.wt_nonneg (i + 3); linarith

/-- Both outer moments against the middle ring. -/
theorem middle_moment {x y z : Fin 5 → ℝ} (hx : Tup x) (hy : Tup y) (hz : Tup z) (e0 : x 0 = y 0)
    (e1 : z 0 = y 1) :
    defect y * ((y 0 - 1 / 2) ^ 2 + (y 1 - 1 / 2) ^ 2) ≤ T x + T z := by
  have a := tup_moment hx
  have b := tup_moment hz
  rw [e0] at a; rw [e1] at b
  have := mul_le_mul_of_nonneg_right (defect_le_diag hy 0) (sq_nonneg (y 0 - 1 / 2))
  have := mul_le_mul_of_nonneg_right (defect_le_diag hy 1) (sq_nonneg (y 1 - 1 / 2))
  linarith

theorem threeRings : ThreeRings := by
  intro a b c ha hb hc e0 e1
  have m := middle_moment ha.tup hb.tup hc.tup e0 e1
  have k := middle hb.tup
  have hD := hb.tup.defect_nonneg
  rw [← sq_abs (diag b 0 - 1 / 2), ← sq_abs (diag b 1 - 1 / 2)] at m
  generalize |diag b 0 - 1 / 2| = α at *
  generalize |diag b 1 - 1 / 2| = β at *
  nlinarith [mul_nonneg hD (sq_nonneg (16 * α - 1)), mul_nonneg hD (sq_nonneg (16 * β - 1))]

end Partial
