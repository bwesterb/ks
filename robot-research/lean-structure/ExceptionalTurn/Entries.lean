import ExceptionalTurn.Normal

/-! # Section 2: the two other entries of the exceptional term, the bound `F`, and at most one entry with `Y < 1/3` -/

open scoped ENNReal
open Matrix

namespace ExceptionalTurn

open Turns

variable {R : Mat}

/-! ### The function `F` -/

theorem F_nonneg {y : ℝ} (h : 0 ≤ y) : 0 ≤ F y := by unfold F; positivity

theorem F_lt {y z : ℝ} (h0 : 0 ≤ y) (h : y < z) (h1 : z ≤ 1) : F z < F y := by
  unfold F
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg h0 (h0.trans h.le), mul_pos (sub_pos.2 h) (sub_pos.2 h),
    mul_nonneg (mul_nonneg h0 (h0.trans h.le)) (sub_nonneg.2 h1)]

theorem F_third : F (1 / 3) = 1 / 3 := by unfold F; norm_num

theorem F_le_one {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : F y ≤ 1 := by
  unfold F; rw [div_le_one (by linarith)]; nlinarith

theorem F_pos {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : 0 < F y := by
  unfold F; have := sub_pos.2 h1; positivity

theorem F_mul {y : ℝ} (h0 : 0 ≤ y) : F y * (1 + y) = (1 - y) ^ 2 := by
  unfold F; exact div_mul_cancel₀ _ (by linarith)

/-- The first estimate of section 2. -/
theorem est_plus {y p q : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    F y * ((1 + y * p) * (1 + y * q)) ≤ (1 - y) * (1 - y ^ 2 * (p * q)) := by
  have a1 : (1 + y * p) * (1 + y * q) ≤ (1 + y) * (1 + y) :=
    mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by linarith)
  have a2 : p * q ≤ 1 := mul_le_one₀ hp1 hq hq1
  have a3 : (1 - y) * (1 - y ^ 2) ≤ (1 - y) * (1 - y ^ 2 * (p * q)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg y]) (by linarith)
  calc _ ≤ F y * ((1 + y) * (1 + y)) := mul_le_mul_of_nonneg_left a1 (F_nonneg h0)
    _ = (1 - y) * (1 - y ^ 2) := by rw [← mul_assoc, F_mul h0]; ring
    _ ≤ _ := a3

/-- The second estimate. -/
theorem est_minus {y p q r : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    F y * ((1 + y) * (1 + y * r)) ≤ (1 - y * p) * (1 - y ^ 2 * q) := by
  have a3 : (1 - y) * (1 - y ^ 2) ≤ (1 - y * p) * (1 - y ^ 2 * q) :=
    mul_le_mul (by nlinarith) (by nlinarith [sq_nonneg y]) (by nlinarith) (by nlinarith)
  calc _ ≤ F y * ((1 + y) * (1 + y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)) (F_nonneg h0)
    _ = (1 - y) * (1 - y ^ 2) := by rw [← mul_assoc, F_mul h0]; ring
    _ ≤ _ := a3

/-- "We may replace either larger-to-smaller ratio by its reciprocal to get a lower bound." -/
theorem ratio_tool {p r1 r2 c1 c2 v : ℝ} (hv : 0 ≤ v) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h3 : c1 ≠ 0) (h4 : c2 ≠ 0)
    (h : v * (|r2| * |c2|) ≤ |p| * |r1| * |c1|) : v ≤ |p| / (ratio r1 r2 * ratio c1 c2) := by
  have a1 := abs_pos.2 h1; have a3 := abs_pos.2 h3
  rw [le_div_iff₀ (mul_pos (ratio_pos_iff.2 ⟨h1, h2⟩) (ratio_pos_iff.2 ⟨h3, h4⟩))]
  calc v * (ratio r1 r2 * ratio c1 c2) ≤ v * (|r2| / |r1| * (|c2| / |c1|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (ratio_le h1 h2) (ratio_le h3 h4) (ratio_nonneg _ _) (by positivity)) hv
    _ = v * (|r2| * |c2|) / (|r1| * |c1|) := by field_simp
    _ ≤ |p| := by rw [div_le_iff₀ (by positivity)]; linarith

variable {S : Mat} {s t u b d k ε : ℝ}

set_option maxHeartbeats 1600000 in
/-- The bound at the two other entries of the exceptional term. -/
theorem NF.bound (h : NF S s t u b d k ε) {i j : Fin 3} (hi : i ≠ 0) (hij : (if ε = 1 then 1 else Equiv.swap 1 2) i = j) :
    F (s / (t * u)) ≤ |S i j| / (rowR S i j * colR S i j) := by
  have ne := h.ne_zero
  obtain ⟨s0, t0, u0, t1, u1, lt, b0, d0, k0, ep, bb, dd, kk, -, e00, e01, e02, e10, e20, e11, e12, e21, e22⟩ := h
  obtain ⟨y, hy⟩ : ∃ y, y = s / (t * u) := ⟨_, rfl⟩
  have tu : 0 < t * u := by positivity
  have hs : s = y * (t * u) := by rw [hy]; field_simp
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have y1 : y < 1 := by rw [hy, div_lt_one tu]; exact lt
  have F0 := F_nonneg y0
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ t0.le t1
  have u2 : u ^ 2 ≤ 1 := pow_le_one₀ u0.le u1
  have q0 : 0 ≤ t ^ 2 * u ^ 2 := by positivity
  have q1 : t ^ 2 * u ^ 2 ≤ 1 := mul_le_one₀ t2 (by positivity) u2
  have m : 0 < k ^ 2 * (t * u) := by positivity
  rw [← hy]
  have yt : 0 ≤ 1 - y * t ^ 2 := by nlinarith [sq_nonneg t]
  have yu : 0 ≤ 1 - y * u ^ 2 := by nlinarith [sq_nonneg u]
  have yq : 0 ≤ 1 - y * (t ^ 2 * u ^ 2) := by nlinarith
  have bd' : b * d = k * (1 - y ^ 2 * (t ^ 2 * u ^ 2)) := by rw [← kk, hs]; ring
  -- the entries, with `y`
  have f1 : t * u - s = t * u * (1 - y) := by rw [hs]; ring
  have f2 : s * t + u = u * (1 + y * t ^ 2) := by rw [hs]; ring
  have f3 : s * u + t = t * (1 + y * u ^ 2) := by rw [hs]; ring
  have f4 : 1 - s * t * u = 1 - y * (t ^ 2 * u ^ 2) := by rw [hs]; ring
  have f5 : -(s * t) + u = u * (1 - y * t ^ 2) := by rw [hs]; ring
  have f6 : -(s * u) + t = t * (1 - y * u ^ 2) := by rw [hs]; ring
  have a01 : |S 0 1| = b := by rw [e01, abs_of_pos b0]
  have a02 : |S 0 2| = t * b := by rw [e02, abs_of_pos (by positivity)]
  have a10 : |S 1 0| = d := by rw [e10, abs_of_pos d0]
  have a20 : |S 2 0| = u * d := by rw [e20, abs_of_pos (by positivity)]
  rcases ep with rfl | rfl
  · rw [ite_eq_left rfl, Equiv.Perm.one_apply] at hij
    subst hij
    have a11 : |S 1 1| = k * (t * u * (1 - y)) := by
      rw [e11, one_mul, f1, abs_of_nonneg]; have := sub_nonneg.2 y1.le; positivity
    have a12 : |S 1 2| = k * (u * (1 + y * t ^ 2)) := by rw [e12, one_mul, f2, abs_neg, abs_of_nonneg (by positivity)]
    have a21 : |S 2 1| = k * (t * (1 + y * u ^ 2)) := by rw [e21, one_mul, f3, abs_neg, abs_of_nonneg (by positivity)]
    have a22 : |S 2 2| = k * (1 - y * (t ^ 2 * u ^ 2)) := by rw [e22, f4, abs_of_nonneg (by positivity)]
    have E := est_plus y0 y1.le (sq_nonneg t) t2 (sq_nonneg u) u2
    have hi' : i = 1 ∨ i = 2 := by revert hi; revert i; decide
    rcases hi' with rfl | rfl
    · rw [rowR, colR, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, ratio_comm (S 1 2),
        ratio_comm (S 2 1)]
      refine ratio_tool F0 (ne _ _) (ne _ _) (ne _ _) (ne _ _) ?_
      rw [a12, a21, a11, a10, a01]
      calc _ = k ^ 2 * (t * u) * (F y * ((1 + y * t ^ 2) * (1 + y * u ^ 2))) := by ring
        _ ≤ k ^ 2 * (t * u) * ((1 - y) * (1 - y ^ 2 * (t ^ 2 * u ^ 2))) := mul_le_mul_of_nonneg_left E m.le
        _ = _ := by linear_combination (-(k * t * u * (1 - y))) * bd'
    · rw [rowR, colR, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
      refine ratio_tool F0 (ne _ _) (ne _ _) (ne _ _) (ne _ _) ?_
      rw [a12, a21, a22, a20, a02]
      have E' : (1 - y) * (1 - y ^ 2 * (t ^ 2 * u ^ 2)) ≤ (1 - y * (t ^ 2 * u ^ 2)) * (1 - y ^ 2 * (t ^ 2 * u ^ 2)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by nlinarith [sq_nonneg y])
      calc _ = k ^ 2 * (t * u) * (F y * ((1 + y * t ^ 2) * (1 + y * u ^ 2))) := by ring
        _ ≤ k ^ 2 * (t * u) * ((1 - y * (t ^ 2 * u ^ 2)) * (1 - y ^ 2 * (t ^ 2 * u ^ 2))) :=
          mul_le_mul_of_nonneg_left (E.trans E') m.le
        _ = _ := by linear_combination (-(k * t * u * (1 - y * (t ^ 2 * u ^ 2)))) * bd'
  · rw [ite_eq_right (by norm_num)] at hij
    subst hij
    have a11 : |S 1 1| = k * (t * u * (1 + y)) := by
      rw [e11, show k * (-1 * t * u - s) = -(k * (t * u * (1 + y))) by rw [hs]; ring, abs_neg,
        abs_of_nonneg (by positivity)]
    have a12 : |S 1 2| = k * (u * (1 - y * t ^ 2)) := by
      rw [e12, show -(k * (s * t + -1 * u)) = k * (-(s * t) + u) by ring, f5, abs_of_nonneg (by positivity)]
    have a21 : |S 2 1| = k * (t * (1 - y * u ^ 2)) := by
      rw [e21, show -(k * (s * u + -1 * t)) = k * (-(s * u) + t) by ring, f6, abs_of_nonneg (by positivity)]
    have a22 : |S 2 2| = k * (1 + y * (t ^ 2 * u ^ 2)) := by
      rw [e22, show k * (-1 - s * t * u) = -(k * (1 + y * (t ^ 2 * u ^ 2))) by rw [hs]; ring, abs_neg,
        abs_of_nonneg (by positivity)]
    have hi' : i = 1 ∨ i = 2 := by revert hi; revert i; decide
    rcases hi' with rfl | rfl
    · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]
      rw [rowR, colR, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl, ratio_comm (S 2 2)]
      refine ratio_tool F0 (ne _ _) (ne _ _) (ne _ _) (ne _ _) ?_
      rw [a12, a11, a22, a10, a02]
      calc _ = k ^ 2 * (t * u) * (F y * ((1 + y) * (1 + y * (t ^ 2 * u ^ 2)))) := by ring
        _ ≤ k ^ 2 * (t * u) * ((1 - y * t ^ 2) * (1 - y ^ 2 * (t ^ 2 * u ^ 2))) :=
          mul_le_mul_of_nonneg_left (est_minus y0 y1.le t2 q0 q1 q0 q1) m.le
        _ = _ := by linear_combination (-(k * t * u * (1 - y * t ^ 2))) * bd'
    · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]
      rw [rowR, colR, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl, ratio_comm (S 2 2)]
      refine ratio_tool F0 (ne _ _) (ne _ _) (ne _ _) (ne _ _) ?_
      rw [a21, a11, a22, a20, a01]
      calc _ = k ^ 2 * (t * u) * (F y * ((1 + y) * (1 + y * (t ^ 2 * u ^ 2)))) := by ring
        _ ≤ k ^ 2 * (t * u) * ((1 - y * u ^ 2) * (1 - y ^ 2 * (t ^ 2 * u ^ 2))) :=
          mul_le_mul_of_nonneg_left (est_minus y0 y1.le u2 q0 q1 q0 q1) m.le
        _ = _ := by linear_combination (-(k * t * u * (1 - y * u ^ 2))) * bd'

/-- Two active entries: the second has `Y' ≥ F(Y)`. -/
theorem active_pair (hR : Orth R) {i j k l : Fin 3} (hA : Active R i j) (hB : Active R k l) (hne : (k, l) ≠ (i, j)) :
    F (Y R i j).toReal ≤ (Y R k l).toReal := by
  obtain ⟨e, f, α, β, hα, hβ, e0, f0, b, d, m, ε, h⟩ := normal hR hA
  have hab : ∀ p q, |sgn α β (R.submatrix e f) p q| = |R.submatrix e f p q| := abs_sgn hα hβ
  have hBS : Active (sgn α β (R.submatrix e f)) (e.symm k) (f.symm l) := by
    rw [active_congr hab, active_perm]; simpa using hB
  have hAS : Active (sgn α β (R.submatrix e f)) 0 0 := by
    rw [active_congr hab, active_perm, e0, f0]; exact hA
  have hSo := orth_sgn (orth_perm hR e f) hα hβ
  -- the entry lies on the exceptional permutation
  obtain ⟨-, π, h1, h2⟩ := exc_of_active hSo hBS
  have h3 := (h.exc π).1 ((h2 π).2 rfl)
  have hk : e.symm k ≠ 0 := by
    intro h0
    have p0 : (if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2) 0 = 0 := by split_ifs <;> decide
    rw [h0, h3, p0] at h1
    apply hne
    rw [Equiv.symm_apply_eq, e0] at h0
    rw [eq_comm, Equiv.symm_apply_eq, f0] at h1
    first | rw [h0, h1] | rw [h0]
  have h4 := h.bound hk (by rw [← h3])
  rw [hA.toReal]
  rw [h1] at h4
  refine h4.trans (le_of_eq ?_)
  rw [← hBS.toReal, Y_congr hab, Y_perm]; simp

theorem partTwo : PartTwo := by
  intro R hR i j hA k l hne
  by_cases hB : Active R k l
  · have := active_pair hR hA hB hne
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt hB.2)]
    exact ENNReal.ofReal_le_ofReal this
  · have h1 : 1 ≤ Y R k l := by
      by_contra h; exact hB ⟨(exc_of_active hR hA).1 k l, not_le.1 h⟩
    refine le_trans ?_ h1
    rw [ENNReal.ofReal_le_one]
    exact F_le_one hA.y_pos.le hA.y_lt.le

theorem lt_third {i j : Fin 3} (h0 : R i j ≠ 0) (h : Y R i j < ENNReal.ofReal (1 / 3)) :
    Active R i j ∧ (Y R i j).toReal < 1 / 3 := by
  have h1 : ENNReal.ofReal (1 / 3) < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
  exact ⟨⟨h0, h.trans h1⟩, by
    have := (ENNReal.toReal_lt_toReal (ne_top_of_lt h) ENNReal.ofReal_ne_top).2 h
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this⟩

theorem partThree : PartThree := by
  intro R hR i j k l h1 h2 h3 h4
  obtain ⟨a1, a2⟩ := lt_third h1 h3
  obtain ⟨b1, b2⟩ := lt_third h2 h4
  by_contra hne
  have := active_pair hR a1 b1 (by rintro h; exact hne ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩)
  have h5 := F_lt a1.y_pos.le a2 (by norm_num)
  rw [F_third] at h5
  linarith

/-! ### The extremal matrices -/

/-- The matrix with `t = u = 1`, `s = y`, `ε = 1`. -/
noncomputable def ext (y : ℝ) : Mat :=
  !![y, √(1 - y ^ 2) / √2, √(1 - y ^ 2) / √2;
     √(1 - y ^ 2) / √2, (1 - y) / 2, -(1 + y) / 2;
     √(1 - y ^ 2) / √2, -(1 + y) / 2, (1 - y) / 2]

theorem ext_orth {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Orth (ext y) := by
  have a : (√(1 - y ^ 2) / √2) ^ 2 = (1 - y ^ 2) / 2 := by
    rw [div_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by norm_num)]
  rw [Orth, mem_orthogonalGroup_iff]
  unfold ext
  generalize √(1 - y ^ 2) / √2 = r at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> first | linear_combination a | linear_combination 2 * a | ring_nf
  all_goals linear_combination a

/-- For every `0 < y ≤ 1/3`: all entries nonzero, `Y = y`, `F(y)`, `F(y)` on the diagonal. -/
theorem partTwoSharp : PartTwoSharp := by
  intro y h0 h3
  have a : (√(1 - y ^ 2) / √2) ^ 2 = (1 - y ^ 2) / 2 := by
    rw [div_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by norm_num)]
  have r0 : 0 < √(1 - y ^ 2) / √2 := div_pos (Real.sqrt_pos.2 (by nlinarith)) (by positivity)
  have hO := ext_orth h0.le (by linarith)
  refine ⟨ext y, hO, ?_⟩
  unfold ext
  generalize √(1 - y ^ 2) / √2 = r at *
  have m1 : (0 : ℝ) < (1 - y) / 2 := by linarith
  have m2 : (0 : ℝ) < (1 + y) / 2 := by linarith
  have m3 : |-(1 + y) / 2| = (1 + y) / 2 := by rw [neg_div, abs_neg, abs_of_pos m2]
  -- `√(1-y²)/√2 ≥ (1+y)/2`
  have le : |-(1 + y) / 2| ≤ |r| := by
    rw [m3, abs_of_pos r0]
    refine le_of_sq_le_sq ?_ r0.le
    rw [a]; nlinarith
  have q : ratio r (-(1 + y) / 2) = (1 + y) / 2 / r := by rw [ratio_of_le le, m3, abs_of_pos r0]
  have v : (1 - y) / 2 / ((1 + y) / 2 / r * ((1 + y) / 2 / r)) = F y := by
    unfold F; field_simp; rw [a]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | exact h0.ne' | exact r0.ne' | (intro h; linarith)
  · rw [Y_of_pos] <;> simp [rowR, colR, ratio, abs_of_pos r0, abs_of_pos h0, r0.ne']
  · have p : ratio r (-(1 + y) / 2) * ratio r (-(1 + y) / 2) = rowR !![y, r, r; r, (1 - y) / 2, -(1 + y) / 2; r, -(1 + y) / 2, (1 - y) / 2] 1 1
        * colR !![y, r, r; r, (1 - y) / 2, -(1 + y) / 2; r, -(1 + y) / 2, (1 - y) / 2] 1 1 := by
      rw [ratio_comm]; rfl
    rw [Y_of_pos (by rw [← p, q]; positivity), ← p, q, ← v]
    congr 2; exact abs_of_pos m1
  · have p : ratio r (-(1 + y) / 2) * ratio r (-(1 + y) / 2) = rowR !![y, r, r; r, (1 - y) / 2, -(1 + y) / 2; r, -(1 + y) / 2, (1 - y) / 2] 2 2
        * colR !![y, r, r; r, (1 - y) / 2, -(1 + y) / 2; r, -(1 + y) / 2, (1 - y) / 2] 2 2 := rfl
    rw [Y_of_pos (by rw [← p, q]; positivity), ← p, q, ← v]
    congr 2; exact abs_of_pos m1

end ExceptionalTurn
