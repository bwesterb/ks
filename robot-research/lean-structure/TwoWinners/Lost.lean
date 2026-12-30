import TwoWinners.Corner
import TwoWinners.Tetra

/-! # The part of the sphere that is counted for one end and lost for the contact -/

open MeasureTheory Set
open scoped InnerProductSpace
open TriangleRules (E)

namespace TwoWinners

open Polygon (Frame)
open StarBases (sh sh_mono sh_nonneg)

/-- In the octant `a, b, c > 0`: `a` beats its mates (at the angle `θ` from `b`, and orthogonal to that), `b` is
stronger than `a`, but `b` is beaten by its mate at the angle `φ` from `a`. -/
def Lost (a b c : E) (θ φ : ℝ) : Set E :=
  {p | 0 < ⟪p, a⟫_ℝ ∧ 0 < ⟪p, b⟫_ℝ ∧ 0 < ⟪p, c⟫_ℝ ∧ ⟪p, a⟫_ℝ < ⟪p, b⟫_ℝ ∧
    ⟪p, b⟫_ℝ * Real.cos θ + ⟪p, c⟫_ℝ * Real.sin θ < ⟪p, a⟫_ℝ ∧
    ⟪p, b⟫_ℝ * Real.sin θ - ⟪p, c⟫_ℝ * Real.cos θ < ⟪p, a⟫_ℝ ∧
    ⟪p, c⟫_ℝ * Real.cos θ - ⟪p, b⟫_ℝ * Real.sin θ < ⟪p, a⟫_ℝ ∧
    ⟪p, b⟫_ℝ < ⟪p, a⟫_ℝ * Real.cos φ + ⟪p, c⟫_ℝ * Real.sin φ}

/-- `s = tan ((θ - π/4)/2)`. -/
structure Half (θ s : ℝ) : Prop where
  sin : √2 * rS s * Real.sin θ = rE s
  cos : √2 * rS s * Real.cos θ = rC s
  low : -(√2 - 1) ≤ s
  up : s ≤ √2 - 1

/-- `√m`, with `m = 5 - 2 √2`. -/
noncomputable def rm : ℝ := √(5 - 2 * √2)

theorem rm_pos : 0 < rm := Real.sqrt_pos.2 (by linarith [q_lt])
theorem rm_sq : rm * rm = 5 - 2 * √2 := Real.mul_self_sqrt (by linarith [q_lt])

theorem norm_edge (s : ℝ) : ∑ j, (![1 - (√2 - 1) * s, 1 - (√2 - 1) * s, √2 - 1 + s] : Fin 3 → ℝ) j ^ 2 ≤
    (rY s / (2 * rm)) ^ 2 := by
  have e : ∑ j, (![1 - (√2 - 1) * s, 1 - (√2 - 1) * s, √2 - 1 + s] : Fin 3 → ℝ) j ^ 2 = rY s - rm * rm := by
    rw [Fin.sum_univ_three, rm_sq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    unfold rY; linear_combination (2 * s ^ 2 + 1) * q2
  have := rm_pos
  rw [e, div_pow, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (rY s - 2 * (rm * rm))]

/-- **The lost share** is at least the cubic. -/
theorem lost_ge {a b c : E} (h : Frame a b c) {θ φ s t : ℝ} (hθ : Half θ s) (hφ : Half φ t) (hst : t ≤ s) :
    (s - t) ^ 2 * pc s t / (2 * (Real.pi * rm ^ 3)) ≤ sh (Lost a b c θ φ) := by
  have hπ := Real.pi_pos
  have rm0 := rm_pos
  rcases le_or_gt (pc s t) 0 with hp | hp
  · refine le_trans ?_ (sh_nonneg _)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hp) (by positivity)
  rcases hst.eq_or_lt with rfl | hst
  · simpa using sh_nonneg _
  obtain ⟨ht, hs, x, y, z, G⟩ := exists_corner hφ.low hst hθ.up hp
  have g1 := q_gt; have g2 := q_lt
  have y0 : 0 < y := G.x0.trans_lt G.xy
  have us : 0 < √2 - 1 + s := by linarith
  have ut : 0 < √2 - 1 + t := by linarith
  have es : 0 < 1 - (√2 - 1) * s := by nlinarith
  have et : 0 < 1 - (√2 - 1) * t := by nlinarith
  have Q0 : 0 < rQ x y z := by
    unfold rQ
    have := mul_pos (show 0 < 5 - 2 * √2 by linarith) (mul_pos y0 y0)
    linarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  have Ys := rY_pos s
  have Yt := rY_pos t
  let V : Matrix (Fin 3) (Fin 3) ℝ := ![![1 - (√2 - 1) * t, 1 - (√2 - 1) * t, √2 - 1 + t],
    ![1 - (√2 - 1) * s, 1 - (√2 - 1) * s, √2 - 1 + s], ![x, y, z]]
  let r : Fin 3 → ℝ := ![rY t / (2 * rm), rY s / (2 * rm), rQ x y z / (2 * rm * y)]
  have r0 : ∀ i, 0 < r i := by intro i; fin_cases i <;> simp [r] <;> positivity
  have hr : ∀ i, ∑ j, V i j ^ 2 ≤ r i ^ 2 := by
    intro i
    fin_cases i
    · exact norm_edge t
    · exact norm_edge s
    · change ∑ j, (![x, y, z] : Fin 3 → ℝ) j ^ 2 ≤ (rQ x y z / (2 * rm * y)) ^ 2
      rw [Fin.sum_univ_three, div_pow, le_div_iff₀ (by positivity)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have e : rQ x y z = x ^ 2 + y ^ 2 + z ^ 2 + (rm * y) ^ 2 := by
        unfold rQ; rw [← rm_sq]; ring
      rw [e]; nlinarith [sq_nonneg (x ^ 2 + y ^ 2 + z ^ 2 - (rm * y) ^ 2)]
  have dV : V.det = -((4 - 2 * √2) * (s - t) * (y - x)) := by
    have e : V.det = (1 - (√2 - 1) * t) * (1 - (√2 - 1) * s) * z - (1 - (√2 - 1) * t) * (√2 - 1 + s) * y -
        (1 - (√2 - 1) * t) * (1 - (√2 - 1) * s) * z + (1 - (√2 - 1) * t) * (√2 - 1 + s) * x +
        (√2 - 1 + t) * (1 - (√2 - 1) * s) * y - (√2 - 1 + t) * (1 - (√2 - 1) * s) * x := Matrix.det_fin_three V
    rw [e]
    linear_combination (s * x - s * y - t * x + t * y) * q2
  have key := cone_ge h V r r0 hr
  refine le_trans ?_ (key.trans (sh_mono ?_))
  · have d0 : 0 ≤ (4 - 2 * √2) * (s - t) * (y - x) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith [G.xy])
    rw [dV, abs_neg, abs_of_nonneg d0]
    have er : r 0 * r 1 * r 2 = rY s * rY t * rQ x y z / (8 * rm ^ 3 * y) := by
      simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp; norm_num
    rw [er, div_le_div_iff₀ (by positivity) (by positivity)]
    have big := mul_le_mul_of_nonneg_left G.big (show 0 ≤ s - t by linarith)
    have e6 : rm ^ 3 * rm ^ 3 = 245 - 166 * √2 := by
      rw [show rm ^ 3 * rm ^ 3 = (rm * rm) ^ 3 by ring, rm_sq]
      linear_combination (60 - 8 * √2) * q2
    have e1 : (s - t) ^ 2 * pc s t * (8 * Real.pi * (rY s * rY t * rQ x y z / (8 * rm ^ 3 * y))) =
        Real.pi / (rm ^ 3 * y) * ((s - t) * ((s - t) * pc s t * (rY s * rY t * rQ x y z))) := by
      field_simp
    have e2 : (4 - 2 * √2) * (s - t) * (y - x) * (2 * (Real.pi * rm ^ 3)) =
        Real.pi / (rm ^ 3 * y) * ((s - t) * (4 * (2 - √2) * (245 - 166 * √2) * (y * (y - x)))) := by
      rw [← e6]; field_simp; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left big (by positivity)
  · rintro p ⟨l, l0, hl⟩
    have h0 := hl 0; have h1 := hl 1; have h2 := hl 2
    rw [Fin.sum_univ_three] at h0 h1 h2
    change ⟪p, a⟫_ℝ = l 0 * (1 - (√2 - 1) * t) + l 1 * (1 - (√2 - 1) * s) + l 2 * x at h0
    change ⟪p, b⟫_ℝ = l 0 * (1 - (√2 - 1) * t) + l 1 * (1 - (√2 - 1) * s) + l 2 * y at h1
    change ⟪p, c⟫_ℝ = l 0 * (√2 - 1 + t) + l 1 * (√2 - 1 + s) + l 2 * z at h2
    have k0 := l0 0; have k1 := l0 1; have k2 := l0 2
    have x0 := G.x0; have z0 := G.z0
    have Ss := rS_pos s; have St := rS_pos t
    have q0 : 0 < √2 := by linarith
    have ws : 0 < √2 * rS s := by positivity
    have wt : 0 < √2 * rS t := by positivity
    have st : 0 < s - t := by linarith
    have Es := rE_nonneg hθ.low hθ.up
    have Cs := rC_nonneg hθ.low hθ.up
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0]; positivity
    · rw [h1]; positivity
    · rw [h2]; positivity
    · rw [h0, h1]; have := mul_lt_mul_of_pos_left G.xy k2; linarith
    · -- the mate at the angle `θ`
      refine lt_of_mul_lt_mul_left ?_ ws.le
      have e : √2 * rS s * (⟪p, b⟫_ℝ * Real.cos θ + ⟪p, c⟫_ℝ * Real.sin θ) = ⟪p, b⟫_ℝ * rC s + ⟪p, c⟫_ℝ * rE s := by
        rw [← hθ.sin, ← hθ.cos]; ring
      rw [e, h0, h1, h2]
      have i1 : √2 * rS s * (1 - (√2 - 1) * t) - rC s * (1 - (√2 - 1) * t) - rE s * (√2 - 1 + t) =
          2 * √2 * ((√2 - 1 + s) * (s - t)) := by
        unfold rE rC rS; linear_combination (-s ^ 2 * t - 2 * s + t) * q2
      have i2 : √2 * rS s * (1 - (√2 - 1) * s) - rC s * (1 - (√2 - 1) * s) - rE s * (√2 - 1 + s) = 0 := by
        unfold rE rC rS; linear_combination (-s ^ 3 - s) * q2
      have j1 : 0 < l 0 * (2 * √2 * ((√2 - 1 + s) * (s - t))) := by positivity
      have j3 := mul_nonneg k2.le G.l1
      rw [← i1] at j1
      have j2 : l 1 * (√2 * rS s * (1 - (√2 - 1) * s) - rC s * (1 - (√2 - 1) * s) - rE s * (√2 - 1 + s)) = 0 := by
        rw [i2, mul_zero]
      linarith
    · refine lt_of_mul_lt_mul_left ?_ ws.le
      have e : √2 * rS s * (⟪p, b⟫_ℝ * Real.sin θ - ⟪p, c⟫_ℝ * Real.cos θ) = ⟪p, b⟫_ℝ * rE s - ⟪p, c⟫_ℝ * rC s := by
        rw [← hθ.sin, ← hθ.cos]; ring
      rw [e, h0, h1, h2]
      have i0 : √2 * rS s - rE s = (√2 + 1) * (√2 - 1 - s) ^ 2 := by
        unfold rE rS; linear_combination (-√2 + 2 * s + 1) * q2
      have i1 : 0 < √2 * rS s - rE s := by
        rw [i0]; have : 0 < √2 - 1 - s := by linarith
        positivity
      have j1 : 0 < l 0 * ((√2 * rS s - rE s) * (1 - (√2 - 1) * t) + rC s * (√2 - 1 + t)) :=
        mul_pos k0 (add_pos_of_pos_of_nonneg (mul_pos i1 et) (by positivity))
      have j2 : 0 < l 1 * ((√2 * rS s - rE s) * (1 - (√2 - 1) * s) + rC s * (√2 - 1 + s)) :=
        mul_pos k1 (add_pos_of_pos_of_nonneg (mul_pos i1 es) (by positivity))
      have j3 := mul_nonneg k2.le G.l3
      linarith
    · refine lt_of_mul_lt_mul_left ?_ ws.le
      have e : √2 * rS s * (⟪p, c⟫_ℝ * Real.cos θ - ⟪p, b⟫_ℝ * Real.sin θ) = ⟪p, c⟫_ℝ * rC s - ⟪p, b⟫_ℝ * rE s := by
        rw [← hθ.sin, ← hθ.cos]; ring
      rw [e, h0, h1, h2]
      have cl := rC_le s
      have Es' : 0 < rE s := by
        have e : rE s = (√2 + 1) * (√2 - 1 + s) * (1 - (√2 - 1) * s) := by
          unfold rE; linear_combination (√2 * s + s ^ 2 - s - 1) * q2
        rw [e]; exact mul_pos (mul_pos (by linarith) us) es
      -- `w` is `s` or `t`: `u + w ≤ 1 - u w`
      have half : ∀ w, w ≤ √2 - 1 → 0 < √2 - 1 + w → 0 < 1 - (√2 - 1) * w →
          0 < √2 * rS s * (1 - (√2 - 1) * w) + rE s * (1 - (√2 - 1) * w) - rC s * (√2 - 1 + w) := by
        intro w hw w0 w1
        have i : √2 - 1 + w ≤ 1 - (√2 - 1) * w := by nlinarith [q2]
        have := mul_le_mul cl i w0.le ws.le
        have := mul_pos Es' w1
        linarith
      have j1 := mul_pos k0 (half t hφ.up ut et)
      have j2 := mul_pos k1 (half s hθ.up us es)
      have j3 := mul_nonneg k2.le G.l4
      linarith
    · refine lt_of_mul_lt_mul_left ?_ wt.le
      have e : √2 * rS t * (⟪p, a⟫_ℝ * Real.cos φ + ⟪p, c⟫_ℝ * Real.sin φ) = ⟪p, a⟫_ℝ * rC t + ⟪p, c⟫_ℝ * rE t := by
        rw [← hφ.sin, ← hφ.cos]; ring
      rw [e, h0, h1, h2]
      have i1 : rC t * (1 - (√2 - 1) * t) + rE t * (√2 - 1 + t) - √2 * rS t * (1 - (√2 - 1) * t) = 0 := by
        unfold rE rC rS; linear_combination (t ^ 3 + t) * q2
      have i2 : rC t * (1 - (√2 - 1) * s) + rE t * (√2 - 1 + s) - √2 * rS t * (1 - (√2 - 1) * s) =
          2 * √2 * ((√2 - 1 + t) * (s - t)) := by
        unfold rE rC rS; linear_combination (s * t ^ 2 - s + 2 * t) * q2
      have j2 : 0 < l 1 * (2 * √2 * ((√2 - 1 + t) * (s - t))) := by positivity
      rw [← i2] at j2
      have j1 : l 0 * (rC t * (1 - (√2 - 1) * t) + rE t * (√2 - 1 + t) - √2 * rS t * (1 - (√2 - 1) * t)) = 0 := by
        rw [i1, mul_zero]
      have j3 := mul_nonneg k2.le G.l6
      linarith

end TwoWinners
