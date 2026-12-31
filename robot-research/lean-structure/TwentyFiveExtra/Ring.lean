import TwentyFiveExtra.Pent
import TwentyFiveExtra.Grid
import TwoAverages.Statement
import PatternRule.Main

/-!
# Five rays in a ring of right angles are all candidates with probability at most `0.00805`

056t, section 4.  `bound4`: the bound (4) of the text for unit vectors.  `five_candidates`: the theorem.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace TwentyFiveExtra

open TriangleRules (E)
open Polygon (Frame)
open PatternRule (dir)
open TwoAverages (Cand)

/-! ### One ray -/

/-- `h(s) = r (√2 s - r) / (s + √2 r)`, `r = √(1 - s²)`: `r` times the tangent of (the angle `acos (1/√3)` minus the angle `acos s`). -/
noncomputable def hh (s : ℝ) : ℝ := √(1 - s ^ 2) * (√2 * s - √(1 - s ^ 2)) / (s + √2 * √(1 - s ^ 2))

/-- The tangent of `h` at the regular ring, a little raised.  (The text: `h` is concave.) -/
lemma hh_le {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : hh s ≤ -0.5198 + 0.908 * s := by
  unfold hh
  have r2 := Real.sq_sqrt (show 0 ≤ 1 - s ^ 2 by nlinarith)
  have r0 := Real.sqrt_nonneg (1 - s ^ 2)
  generalize √(1 - s ^ 2) = r at *
  have q0 : 0 < √2 := by positivity
  have q1 : √2 ≤ 1.41421357 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [div_le_iff₀ (by positivity)]
  have k1 : 0 ≤ r * (0.092 * s + 0.5198) * (1.41421357 - √2) := mul_nonneg (mul_nonneg r0 (by linarith)) (by linarith)
  have sos : 0 ≤ 0.46092 * (s - 0.14113907884 * r - 0.56387225549 * 1) ^ 2 + 0.54373 * (r - 0.7434387213 * 1) ^ 2 := by positivity
  nlinarith [sos, k1, r2]

/-- The half-plane of one ray: `s z - W` is the inner product with the ray, `W` the part orthogonal to the pole. -/
lemma halfplane {s z W a b u v : ℝ} (s0 : 0 < s) (z0 : 0 < z) (hr : s ^ 2 + a ^ 2 + b ^ 2 = 1) (hW : W = -(a * u + b * v)) (hp : 0 < s * z - W)
    (hc : z ^ 2 + u ^ 2 + v ^ 2 < 3 * (s * z - W) ^ 2) : W ≤ hh s * z := by
  have e : 1 - s ^ 2 = a ^ 2 + b ^ 2 := by linarith
  have r2 := Real.sq_sqrt (show 0 ≤ 1 - s ^ 2 by rw [e]; positivity)
  have r0 := Real.sqrt_nonneg (1 - s ^ 2)
  unfold hh
  generalize √(1 - s ^ 2) = r at *
  have CS : W ^ 2 ≤ r ^ 2 * (u ^ 2 + v ^ 2) := by rw [r2, e, hW]; nlinarith [sq_nonneg (a * v - b * u)]
  have q2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have q0 : 0 < √2 := by positivity
  rcases r0.eq_or_lt with h | h
  · rw [← h] at CS ⊢
    have : W = 0 := by nlinarith
    rw [this]; simp
  -- `W = r y`
  obtain ⟨y, rfl⟩ : ∃ y, W = r * y := ⟨W / r, by field_simp⟩
  have hy : y ^ 2 ≤ u ^ 2 + v ^ 2 := by
    rw [mul_pow] at CS; exact le_of_mul_le_mul_left CS (by positivity)
  have k : (r * z + s * y) ^ 2 ≤ (√2 * (s * z - r * y)) ^ 2 := by
    rw [mul_pow, q2]
    have : (z ^ 2 + y ^ 2) * (s ^ 2 + r ^ 2) ≤ 3 * (s * z - r * y) ^ 2 := by rw [r2]; linarith
    nlinarith
  have k' := sq_le k (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left k' h.le
  nlinarith

/-! ### The sum of the inner products -/

/-- The text: `R² ≤ 5 √5`, from `|∑ exp(2πik/5) x k|² ≥ 0`. -/
lemma sum_le {x : Fin 5 → E} {y : Fin 5 → ℝ} (hu : ∀ i, ‖x i‖ = 1) (ho : ∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) (hy : ∀ i, ⟪x i, x (i + 2)⟫_ℝ = y i) :
    ∑ i, y i ≤ 3.090169946 := by
  have uu : ∀ i, ⟪x i, x i⟫_ℝ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have o' : ∀ i, ⟪x (i + 1), x i⟫_ℝ = 0 := fun i => by rw [real_inner_comm]; exact ho i
  have y' : ∀ i, ⟪x (i + 2), x i⟫_ℝ = y i := fun i => by rw [real_inner_comm]; exact hy i
  have key : ∀ i : Fin 5, 0 ≤ ‖x i + (-0.809 : ℝ) • (x (i + 2) + x (i + 3)) + (0.309 : ℝ) • (x (i + 1) + x (i + 4))‖ ^ 2 := fun i => sq_nonneg _
  have S := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => key i
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, Fin.sum_univ_five] at S
  have a0 := ho 0; have a1 := ho 1; have a2 := ho 2; have a3 := ho 3; have a4 := ho 4
  have b0 := o' 0; have b1 := o' 1; have b2 := o' 2; have b3 := o' 3; have b4 := o' 4
  have c0 := hy 0; have c1 := hy 1; have c2 := hy 2; have c3 := hy 3; have c4 := hy 4
  have d0 := y' 0; have d1 := y' 1; have d2 := y' 2; have d3 := y' 3; have d4 := y' 4
  simp only [Fin.isValue, Fin.reduceAdd, zero_add] at S a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 d0 d1 d2 d3 d4
  simp only [uu, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, c0, c1, c2, c3, c4, d0, d1, d2, d3, d4] at S
  rw [Fin.sum_univ_five]
  linarith

/-- `t i + t (i+2) + t (i+3) ≥ 1` for the squares `t` of the inner products, so their sum is at least `5/3`. -/
lemma sum_ge {c : Fin 5 → ℝ} (cp : ∀ i, 0 < c i) (le1 : ∀ i, c i ≤ 1) (r : ∀ i, c i ^ 2 + (c (i + 2) * c (i + 3)) ^ 2 = 1) :
    5 / 3 ≤ c 0 * c 1 + c 1 * c 2 + c 2 * c 3 + c 3 * c 4 + c 4 * c 0 := by
  have r0 : c 0 ^ 2 + (c 2 * c 3) ^ 2 = 1 := r 0
  have r1 : c 1 ^ 2 + (c 3 * c 4) ^ 2 = 1 := r 1
  have r2 : c 2 ^ 2 + (c 4 * c 0) ^ 2 = 1 := r 2
  have r3 : c 3 ^ 2 + (c 0 * c 1) ^ 2 = 1 := r 3
  have r4 : c 4 ^ 2 + (c 1 * c 2) ^ 2 = 1 := r 4
  have w : ∀ a b u v : ℝ, a ^ 2 + u ^ 2 = 1 → b ^ 2 + v ^ 2 = 1 → 1 ≤ (a * b) ^ 2 + u ^ 2 + v ^ 2 := fun a b u v h1 h2 => by
    have e1 : a ^ 2 = 1 - u ^ 2 := by linarith
    have e2 : b ^ 2 = 1 - v ^ 2 := by linarith
    rw [mul_pow, e1, e2]; nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  have sq1 : ∀ i j, (c i * c j) ^ 2 ≤ c i * c j := fun i j =>
    pow_le_of_le_one (mul_pos (cp i) (cp j)).le (mul_le_one₀ (le1 i) (cp j).le (le1 j)) two_ne_zero
  have a0 := w _ _ _ _ r0 r1
  have a1 := w _ _ _ _ r1 r2
  have a2 := w _ _ _ _ r2 r3
  have a3 := w _ _ _ _ r3 r4
  have a4 := w _ _ _ _ r4 r0
  have b0 := sq1 0 1
  have b1 := sq1 1 2
  have b2 := sq1 2 3
  have b3 := sq1 3 4
  have b4 := sq1 4 0
  generalize (c 0 * c 1) ^ 2 = t3 at *
  generalize (c 1 * c 2) ^ 2 = t4 at *
  generalize (c 2 * c 3) ^ 2 = t0 at *
  generalize (c 3 * c 4) ^ 2 = t1 at *
  generalize (c 4 * c 0) ^ 2 = t2 at *
  linarith

/-- The last step, one variable: `R² = 5 + 2 S`. -/
lemma last {H R Q S : ℝ} (H0 : 0 ≤ H) (hH : H ≤ 5 * -0.5198 + 0.908 * R) (R0 : 0 < R) (hR : R ^ 2 = 5 + 2 * S) (S1 : S ≤ 3.090169946) (S0 : 5 / 3 ≤ S)
    (hQ : 4 * S ≤ Q + 6.0367) : H ^ 2 * R ≤ 0.00805 * (4 * Real.pi * Q) := by
  have pi := Real.pi_gt_d4
  have Q0 : 2 * R ^ 2 - 16.0367 ≤ Q := by linarith
  have Rl : 2.88 ≤ R := by nlinarith
  have Ru : R ≤ 3.34370153 := by nlinarith
  have Qp : 0 < 2 * R ^ 2 - 16.0367 := by nlinarith
  have h1 : H ^ 2 * R ≤ (5 * -0.5198 + 0.908 * R) ^ 2 * R := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ H0 hH 2) R0.le
  have h2 : 0.00805 * (4 * 3.1415 * (2 * R ^ 2 - 16.0367)) ≤ 0.00805 * (4 * Real.pi * Q) := by
    have : 3.1415 * (2 * R ^ 2 - 16.0367) ≤ Real.pi * Q := mul_le_mul (by linarith) Q0 Qp.le (by positivity)
    linarith
  have h3 : (5 * -0.5198 + 0.908 * R) ^ 2 * R ≤ 0.00805 * (4 * 3.1415 * (2 * R ^ 2 - 16.0367)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 Rl) (sub_nonneg.2 Ru), mul_nonneg (mul_nonneg (sub_nonneg.2 Rl) (sub_nonneg.2 Ru)) R0.le]
  exact h1.trans (h3.trans h2)

/-! ### The cone of the common candidates -/

/-- The place of the vectors in the order of steps of two. -/
def tw : Fin 5 → Fin 5 := ![0, 2, 4, 1, 3]

set_option maxHeartbeats 2000000 in
/-- **The bound (4)**, with everything put together, in suitable axes. -/
theorem bound4 {c : Fin 5 → ℝ} {x : Fin 5 → E} (P : Pent c x) {A : Set E} (ne : A.Nonempty)
    (hA : ∀ p ∈ A, ‖p‖ < 1 ∧ ∀ i, 0 < ⟪p, x i⟫_ℝ ∧ ‖p‖ ^ 2 < 3 * ⟪p, x i⟫_ℝ ^ 2) : volume A ≤ ENNReal.ofReal (0.00805 * (2 * Real.pi / 3)) := by
  obtain ⟨y0, y1, y2, y3, y4, o0, o1, o2, o3, o4, hu⟩ := P.inner
  have cp := P.pos
  have p0 := cp 0; have p1 := cp 1; have p2 := cp 2; have p3 := cp 3; have p4 := cp 4
  -- the pole
  set S := ∑ i, c i * c (i + 1) with hS
  have eS : S = c 0 * c 1 + c 1 * c 2 + c 2 * c 3 + c 3 * c 4 + c 4 * c 0 := by rw [hS, Fin.sum_univ_five]; rfl
  have S0 : 0 < S := by rw [eS]; positivity
  set R := √(5 + 2 * S) with hR
  have R0 : 0 < R := Real.sqrt_pos.2 (by linarith)
  have R2 : R ^ 2 = 5 + 2 * S := Real.sq_sqrt (by linarith)
  set t := x 0 + x 1 + x 2 + x 3 + x 4 with ht
  have xx : ∀ i, ⟪x i, x i⟫_ℝ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have y0' : ⟪x 2, x 0⟫_ℝ = c 3 * c 4 := by rw [real_inner_comm]; exact y0
  have y1' : ⟪x 3, x 1⟫_ℝ = c 4 * c 0 := by rw [real_inner_comm]; exact y1
  have y2' : ⟪x 4, x 2⟫_ℝ = c 0 * c 1 := by rw [real_inner_comm]; exact y2
  have y3' : ⟪x 0, x 3⟫_ℝ = c 1 * c 2 := by rw [real_inner_comm]; exact y3
  have y4' : ⟪x 1, x 4⟫_ℝ = c 2 * c 3 := by rw [real_inner_comm]; exact y4
  have o0' : ⟪x 1, x 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact o0
  have o1' : ⟪x 2, x 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact o1
  have o2' : ⟪x 3, x 2⟫_ℝ = 0 := by rw [real_inner_comm]; exact o2
  have o3' : ⟪x 4, x 3⟫_ℝ = 0 := by rw [real_inner_comm]; exact o3
  have o4' : ⟪x 0, x 4⟫_ℝ = 0 := by rw [real_inner_comm]; exact o4
  have xt : ⟪x 0, t⟫_ℝ = 1 + c 3 * c 4 + c 1 * c 2 ∧ ⟪x 1, t⟫_ℝ = 1 + c 4 * c 0 + c 2 * c 3 ∧ ⟪x 2, t⟫_ℝ = 1 + c 3 * c 4 + c 0 * c 1 ∧
      ⟪x 3, t⟫_ℝ = 1 + c 4 * c 0 + c 1 * c 2 ∧ ⟪x 4, t⟫_ℝ = 1 + c 0 * c 1 + c 2 * c 3 := by
    simp only [ht, inner_add_right, xx, y0, y1, y2, y3, y4, y0', y1', y2', y3', y4', o0, o1, o2, o3, o4, o0', o1', o2', o3', o4']
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  have tt : ⟪t, t⟫_ℝ = R ^ 2 := by
    show ⟪x 0 + x 1 + x 2 + x 3 + x 4, t⟫_ℝ = _
    simp only [inner_add_left, xt.1, xt.2.1, xt.2.2.1, xt.2.2.2.1, xt.2.2.2.2]; rw [R2, eS]; ring
  set e := R⁻¹ • t with he
  have ne1 : ‖e‖ = 1 := by
    have : ‖t‖ = R := by rw [real_inner_self_eq_norm_sq] at tt; exact (pow_left_inj₀ (norm_nonneg _) R0.le two_ne_zero).1 tt
    rw [he, norm_smul, this, norm_inv, Real.norm_of_nonneg R0.le, inv_mul_cancel₀ R0.ne']
  obtain ⟨f, g, F, hdet⟩ := frame_e ne1
  set X : Fin 5 → ℝ := fun k => -⟪x (tw k), f⟫_ℝ with hX
  set Y : Fin 5 → ℝ := fun k => -⟪x (tw k), g⟫_ℝ with hY
  have ref : ⟪e, f⟫_ℝ = 0 := F.ab
  have reg : ⟪e, g⟫_ℝ = 0 := F.ac
  have tf : ⟪t, f⟫_ℝ = 0 := by rw [he, real_inner_smul_left] at ref; exact (mul_eq_zero.1 ref).resolve_left (inv_ne_zero R0.ne')
  have tg : ⟪t, g⟫_ℝ = 0 := by rw [he, real_inner_smul_left] at reg; exact (mul_eq_zero.1 reg).resolve_left (inv_ne_zero R0.ne')
  have sX : ∑ k, X k = 0 := by
    rw [ht] at tf; simp only [inner_add_left] at tf
    rw [Fin.sum_univ_five]; show -⟪x 0, f⟫_ℝ + -⟪x 2, f⟫_ℝ + -⟪x 4, f⟫_ℝ + -⟪x 1, f⟫_ℝ + -⟪x 3, f⟫_ℝ = 0; linarith
  have sY : ∑ k, Y k = 0 := by
    rw [ht] at tg; simp only [inner_add_left] at tg
    rw [Fin.sum_univ_five]; show -⟪x 0, g⟫_ℝ + -⟪x 2, g⟫_ℝ + -⟪x 4, g⟫_ℝ + -⟪x 1, g⟫_ℝ + -⟪x 3, g⟫_ℝ = 0; linarith
  -- the determinants
  have cc : ∀ i j, cr X Y i j = -(R⁻¹ * (tri (x 0) (x (tw i)) (x (tw j)) + tri (x 1) (x (tw i)) (x (tw j)) + tri (x 2) (x (tw i)) (x (tw j)) +
      tri (x 3) (x (tw i)) (x (tw j)) + tri (x 4) (x (tw i)) (x (tw j)))) := fun i j => by
    have h := hdet (x (tw i)) (x (tw j))
    have l : tri e (x (tw i)) (x (tw j)) = R⁻¹ * (tri (x 0) (x (tw i)) (x (tw j)) + tri (x 1) (x (tw i)) (x (tw j)) + tri (x 2) (x (tw i)) (x (tw j)) +
      tri (x 3) (x (tw i)) (x (tw j)) + tri (x 4) (x (tw i)) (x (tw j))) := by
      have e0 : ∀ j, e j = R⁻¹ * (x 0 j + x 1 j + x 2 j + x 3 j + x 4 j) := fun j => by simp [he, ht]; ring
      simp only [tri, e0]; ring
    have k : cr X Y i j = ⟪x (tw i), f⟫_ℝ * ⟪x (tw j), g⟫_ℝ - ⟪x (tw i), g⟫_ℝ * ⟪x (tw j), f⟫_ℝ := by simp only [cr, hX, hY]; ring
    rw [k, h, l]
  obtain ⟨T012, T013, T014, T023, T024, T034, T123, T124, T134, T234⟩ := P.det
  have m0 : 0 < mm c 0 := mul_pos (mul_pos (cp _) (cp _)) (cp _)
  have m1 : 0 < mm c 1 := mul_pos (mul_pos (cp _) (cp _)) (cp _)
  have m2 : 0 < mm c 2 := mul_pos (mul_pos (cp _) (cp _)) (cp _)
  have m3 : 0 < mm c 3 := mul_pos (mul_pos (cp _) (cp _)) (cp _)
  have m4 : 0 < mm c 4 := mul_pos (mul_pos (cp _) (cp _)) (cp _)
  have D0 : cr X Y 0 1 = R⁻¹ * (c 1 + mm c 0 + mm c 2) := by
    rw [cc]; show -(R⁻¹ * (tri (x 0) (x 0) (x 2) + tri (x 1) (x 0) (x 2) + tri (x 2) (x 0) (x 2) + tri (x 3) (x 0) (x 2) + tri (x 4) (x 0) (x 2))) = _
    unfold tri at *; linear_combination R⁻¹ * (T012 - T023 - T024)
  have D1 : cr X Y 1 2 = R⁻¹ * (c 3 + mm c 2 + mm c 4) := by
    rw [cc]; show -(R⁻¹ * (tri (x 0) (x 2) (x 4) + tri (x 1) (x 2) (x 4) + tri (x 2) (x 2) (x 4) + tri (x 3) (x 2) (x 4) + tri (x 4) (x 2) (x 4))) = _
    unfold tri at *; linear_combination R⁻¹ * (T234 - T124 - T024)
  have D2 : cr X Y 2 3 = R⁻¹ * (c 0 + mm c 4 + mm c 1) := by
    rw [cc]; show -(R⁻¹ * (tri (x 0) (x 4) (x 1) + tri (x 1) (x 4) (x 1) + tri (x 2) (x 4) (x 1) + tri (x 3) (x 4) (x 1) + tri (x 4) (x 4) (x 1))) = _
    unfold tri at *; linear_combination R⁻¹ * (T014 - T124 - T134)
  have D3 : cr X Y 3 4 = R⁻¹ * (c 2 + mm c 1 + mm c 3) := by
    rw [cc]; show -(R⁻¹ * (tri (x 0) (x 1) (x 3) + tri (x 1) (x 1) (x 3) + tri (x 2) (x 1) (x 3) + tri (x 3) (x 1) (x 3) + tri (x 4) (x 1) (x 3))) = _
    unfold tri at *; linear_combination R⁻¹ * (T123 - T013 - T134)
  have D4 : cr X Y 4 0 = R⁻¹ * (c 4 + mm c 3 + mm c 0) := by
    rw [cc]; show -(R⁻¹ * (tri (x 0) (x 3) (x 0) + tri (x 1) (x 3) (x 0) + tri (x 2) (x 3) (x 0) + tri (x 3) (x 3) (x 0) + tri (x 4) (x 3) (x 0))) = _
    unfold tri at *; linear_combination R⁻¹ * (T034 - T013 - T023)
  have Ri : 0 < R⁻¹ := inv_pos.2 R0
  have hD : ∀ k, 0 < cr X Y k (k + 1) := fun k => by
    fin_cases k
    · exact lt_of_lt_of_eq (by positivity) D0.symm
    · exact lt_of_lt_of_eq (by positivity) D1.symm
    · exact lt_of_lt_of_eq (by positivity) D2.symm
    · exact lt_of_lt_of_eq (by positivity) D3.symm
    · exact lt_of_lt_of_eq (by positivity) D4.symm
  have le1 : ∀ i, c i ≤ 1 := fun i => sq_le (by rw [one_pow]; linarith [P.rel i, sq_nonneg (c (i + 2) * c (i + 3))]) zero_le_one
  have mc : ∀ i, mm c i ≤ c i := fun i => by
    unfold mm
    have h1 : c (i - 1) * c i ≤ c i := mul_le_of_le_one_left (cp i).le (le1 _)
    exact (mul_le_of_le_one_right (mul_pos (cp _) (cp _)).le (le1 _)).trans h1
  have hE : ∃ k, 0 ≤ cr X Y k (k + 2) := by
    by_contra hc
    push Not at hc
    have h0 : cr X Y 0 2 < 0 := hc 0
    have h1 : cr X Y 1 3 < 0 := hc 1
    have h2 : cr X Y 2 4 < 0 := hc 2
    have h3 : cr X Y 3 0 < 0 := hc 3
    have h4 : cr X Y 4 1 < 0 := hc 4
    have s : cr X Y 0 2 + cr X Y 1 3 + cr X Y 2 4 + cr X Y 3 0 + cr X Y 4 1 =
        R⁻¹ * (2 * (c 0 + c 1 + c 2 + c 3 + c 4) - (mm c 0 + mm c 1 + mm c 2 + mm c 3 + mm c 4)) := by
      simp only [cc]
      show -(R⁻¹ * (tri (x 0) (x 0) (x 4) + tri (x 1) (x 0) (x 4) + tri (x 2) (x 0) (x 4) + tri (x 3) (x 0) (x 4) + tri (x 4) (x 0) (x 4))) +
        -(R⁻¹ * (tri (x 0) (x 2) (x 1) + tri (x 1) (x 2) (x 1) + tri (x 2) (x 2) (x 1) + tri (x 3) (x 2) (x 1) + tri (x 4) (x 2) (x 1))) +
        -(R⁻¹ * (tri (x 0) (x 4) (x 3) + tri (x 1) (x 4) (x 3) + tri (x 2) (x 4) (x 3) + tri (x 3) (x 4) (x 3) + tri (x 4) (x 4) (x 3))) +
        -(R⁻¹ * (tri (x 0) (x 1) (x 0) + tri (x 1) (x 1) (x 0) + tri (x 2) (x 1) (x 0) + tri (x 3) (x 1) (x 0) + tri (x 4) (x 1) (x 0))) +
        -(R⁻¹ * (tri (x 0) (x 3) (x 2) + tri (x 1) (x 3) (x 2) + tri (x 2) (x 3) (x 2) + tri (x 3) (x 3) (x 2) + tri (x 4) (x 3) (x 2))) = _
      unfold tri at *
      linear_combination R⁻¹ * (2 * T012 + T013 + 2 * T014 + T023 + T024 + 2 * T034 + 2 * T123 + T124 + T134 + 2 * T234)
    have := mul_pos Ri (show 0 < 2 * (c 0 + c 1 + c 2 + c 3 + c 4) - (mm c 0 + mm c 1 + mm c 2 + mm c 3 + mm c 4) by
      linarith [mc 0, mc 1, mc 2, mc 3, mc 4])
    linarith
  -- twice the area of the comparison pentagon
  set Q := ∑ i, c i + ∑ i, c (i - 1) * c i * c (i + 1) with hQ
  have eQ : Q = c 0 + c 1 + c 2 + c 3 + c 4 + (mm c 0 + mm c 1 + mm c 2 + mm c 3 + mm c 4) := by
    rw [hQ, Fin.sum_univ_five, Fin.sum_univ_five]; rfl
  have Q0 : 0 < Q := by rw [eQ]; positivity
  have q : qq X Y = R⁻¹ * Q := by
    unfold qq
    have h02 : cr X Y 0 2 = _ := cc 0 2
    have h03 : cr X Y 0 3 = _ := cc 0 3
    have h13 : cr X Y 1 3 = _ := cc 1 3
    rw [D0, D1, D2, h02, h03, h13, eQ]
    show R⁻¹ * (c 1 + mm c 0 + mm c 2) +
      -(R⁻¹ * (tri (x 0) (x 0) (x 4) + tri (x 1) (x 0) (x 4) + tri (x 2) (x 0) (x 4) + tri (x 3) (x 0) (x 4) + tri (x 4) (x 0) (x 4))) +
      -(R⁻¹ * (tri (x 0) (x 0) (x 1) + tri (x 1) (x 0) (x 1) + tri (x 2) (x 0) (x 1) + tri (x 3) (x 0) (x 1) + tri (x 4) (x 0) (x 1))) +
      R⁻¹ * (c 3 + mm c 2 + mm c 4) +
      -(R⁻¹ * (tri (x 0) (x 2) (x 1) + tri (x 1) (x 2) (x 1) + tri (x 2) (x 2) (x 1) + tri (x 3) (x 2) (x 1) + tri (x 4) (x 2) (x 1))) +
      R⁻¹ * (c 0 + mm c 4 + mm c 1) = _
    unfold tri at *
    linear_combination R⁻¹ * (T014 + T024 + T034 - T012 - T013 - T014 + T012 + T123 + T124)
  have qp : 0 < qq X Y := by rw [q]; positivity
  -- the five half-planes
  let s : Fin 5 → ℝ := fun i => ⟪x i, e⟫_ℝ
  have es : ∀ i, s i = R⁻¹ * ⟪x i, t⟫_ℝ := fun i => by simp only [s]; rw [he, real_inner_smul_right]
  have sp : ∀ i, 0 < s i := fun i => by
    rw [es]; refine mul_pos Ri ?_
    fin_cases i
    · exact lt_of_lt_of_eq (by positivity) xt.1.symm
    · exact lt_of_lt_of_eq (by positivity) xt.2.1.symm
    · exact lt_of_lt_of_eq (by positivity) xt.2.2.1.symm
    · exact lt_of_lt_of_eq (by positivity) xt.2.2.2.1.symm
    · exact lt_of_lt_of_eq (by positivity) xt.2.2.2.2.symm
  have s1 : ∀ i, s i ≤ 1 := fun i => (real_inner_le_norm _ _).trans (by rw [hu, ne1, one_mul])
  have ssum : s 0 + s 2 + s 4 + s 1 + s 3 = R := by
    simp only [es, xt.1, xt.2.1, xt.2.2.1, xt.2.2.2.1, xt.2.2.2.2]
    have h : R⁻¹ * R ^ 2 = R := by field_simp
    refine Eq.trans ?_ h
    rw [R2, eS]; ring
  obtain ⟨B, b0, b1, b2⟩ := BowtieWings.exists_basis F
  have par : ∀ u v : E, ⟪u, v⟫_ℝ = ⟪u, e⟫_ℝ * ⟪v, e⟫_ℝ + ⟪u, f⟫_ℝ * ⟪v, f⟫_ℝ + ⟪u, g⟫_ℝ * ⟪v, g⟫_ℝ := fun u v => by
    rw [← B.sum_inner_mul_inner u v, Fin.sum_univ_three, b0, b1, b2, real_inner_comm v e, real_inner_comm v f, real_inner_comm v g]
  have main := cone_volume (X := X) (Y := Y) F hD sX sY hE qp (fun k => hh (s (tw k))) (A := A) (fun p hp => by
    obtain ⟨n1, hc⟩ := hA p hp
    have pt : ⟪p, t⟫_ℝ = ⟪p, x 0⟫_ℝ + ⟪p, x 1⟫_ℝ + ⟪p, x 2⟫_ℝ + ⟪p, x 3⟫_ℝ + ⟪p, x 4⟫_ℝ := by simp only [ht, inner_add_right]
    have z0 : 0 < ⟪p, e⟫_ℝ := by
      rw [he, real_inner_smul_right, pt]
      exact mul_pos Ri (by linarith [(hc 0).1, (hc 1).1, (hc 2).1, (hc 3).1, (hc 4).1])
    refine ⟨⟨z0, (real_inner_le_norm _ _).trans (by rw [ne1, mul_one]; exact n1.le)⟩, fun k => ?_⟩
    obtain ⟨c1, c2⟩ := hc (tw k)
    have np : ‖p‖ ^ 2 = ⟪p, e⟫_ℝ ^ 2 + ⟪p, f⟫_ℝ ^ 2 + ⟪p, g⟫_ℝ ^ 2 := by rw [← real_inner_self_eq_norm_sq, par p p]; ring
    have nx : s (tw k) ^ 2 + ⟪x (tw k), f⟫_ℝ ^ 2 + ⟪x (tw k), g⟫_ℝ ^ 2 = 1 := by rw [← xx (tw k), par (x (tw k)) (x (tw k))]; ring
    have ip : s (tw k) * ⟪p, e⟫_ℝ - (X k * ⟪p, f⟫_ℝ + Y k * ⟪p, g⟫_ℝ) = ⟪p, x (tw k)⟫_ℝ := by rw [par p (x (tw k))]; simp only [hX, hY, s]; ring
    exact halfplane (a := ⟪x (tw k), f⟫_ℝ) (b := ⟪x (tw k), g⟫_ℝ) (u := ⟪p, f⟫_ℝ) (v := ⟪p, g⟫_ℝ) (sp (tw k)) z0 nx (by simp only [hX, hY]; ring) (by rw [ip]; exact c1) (by rw [ip, ← np]; exact c2)) ne
  obtain ⟨G0, vol⟩ := main
  refine vol.trans (ENNReal.ofReal_le_ofReal ?_)
  have GH : ∑ k, hh (s (tw k)) ≤ 5 * -0.5198 + 0.908 * R := by
    rw [Fin.sum_univ_five]
    have h := fun i => hh_le (sp i) (s1 i)
    show hh (s 0) + hh (s 2) + hh (s 4) + hh (s 1) + hh (s 3) ≤ _
    linarith [h 0, h 1, h 2, h 3, h 4]
  -- the numbers
  have gr := grid cp P.rel
  have Su : S ≤ 3.090169946 := by
    have := sum_le (x := x) (y := ![c 3 * c 4, c 4 * c 0, c 0 * c 1, c 1 * c 2, c 2 * c 3]) hu (fun i => by fin_cases i <;> assumption)
      (fun i => by fin_cases i <;> assumption)
    rw [Fin.sum_univ_five] at this
    have : c 3 * c 4 + c 4 * c 0 + c 0 * c 1 + c 1 * c 2 + c 2 * c 3 ≤ 3.090169946 := this
    rw [eS]; linarith
  have Sl : 5 / 3 ≤ S := by
    rw [eS]; exact sum_ge cp le1 P.rel
  have L := last (Q := Q) G0 GH R0 R2 Su Sl gr
  rw [q, div_le_iff₀ (by positivity)]
  have : 0.00805 * (2 * Real.pi / 3) * (6 * (R⁻¹ * Q)) = R⁻¹ * (0.00805 * (4 * Real.pi * Q)) := by ring
  rw [this]
  calc (∑ k, hh (s (tw k))) ^ 2 = R⁻¹ * ((∑ k, hh (s (tw k))) ^ 2 * R) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left L Ri.le

/-! ### The theorem -/

/-- Three candidates `a`, `b`, `c` with `c` orthogonal to `a` and `b`: the inner products of `p` with `a` and `b` have the same sign as `⟪a, b⟫`. -/
lemma sign_of {p a b c : E} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (nc : ‖c‖ = 1) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (ha : Cand p a) (hb : Cand p b) (hc : Cand p c) :
    0 < ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ * ⟪a, b⟫_ℝ := by
  unfold Cand at ha hb hc
  have h := sq_nonneg ‖p - ⟪p, a⟫_ℝ • a - ⟪p, b⟫_ℝ • b - ⟪p, c⟫_ℝ • c‖
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, na]; norm_num
  have bb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nb]; norm_num
  have cc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nc]; norm_num
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, aa, bb, cc, ac, bc,
    real_inner_comm a c, real_inner_comm b c, real_inner_comm a b, real_inner_comm p a, real_inner_comm p b, real_inner_comm p c] at h
  simp only [← real_inner_self_eq_norm_sq] at ha hb hc
  nlinarith

/-- For unit vectors. -/
theorem five_unit {x : Fin 5 → E} (hu : ∀ i, ‖x i‖ = 1) (ho : ∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) : dir.real {p | ∀ i, Cand p (x i)} ≤ 0.00805 := by
  rcases Set.eq_empty_or_nonempty {p | ∀ i, Cand p (x i)} with h | ⟨p₀, hp₀⟩
  · rw [h, measureReal_empty]; norm_num
  -- turn the five vectors towards `p₀`
  have ne : ∀ {p : E} {a : E}, Cand p a → ⟪p, a⟫_ℝ ≠ 0 := fun {p a} h h0 => by unfold Cand at h; rw [h0] at h; nlinarith [sq_nonneg ‖p‖]
  let ε : Fin 5 → ℝ := fun i => if 0 < ⟪p₀, x i⟫_ℝ then 1 else -1
  have ε1 : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by simp only [ε]; split_ifs <;> simp
  let z : Fin 5 → E := fun i => ε i • x i
  have zu : ∀ i, ‖z i‖ = 1 := fun i => by
    simp only [z]; rw [norm_smul, hu, mul_one]; rcases ε1 i with e | e <;> rw [e] <;> simp
  have zo : ∀ i, ⟪z i, z (i + 1)⟫_ℝ = 0 := fun i => by simp only [z, real_inner_smul_left, real_inner_smul_right, ho]; ring
  have zc : ∀ p i, Cand p (z i) ↔ Cand p (x i) := fun p i => by
    unfold Cand; simp only [z, real_inner_smul_right, mul_pow]; rcases ε1 i with e | e <;> rw [e] <;> norm_num
  have z0 : ∀ i, 0 < ⟪p₀, z i⟫_ℝ := fun i => by
    simp only [z, real_inner_smul_right, ε]
    split_ifs with h
    · linarith
    · have := lt_of_le_of_ne (not_lt.1 h) (ne (hp₀ i)); linarith
  have sg : ∀ p, (∀ i, Cand p (z i)) → ∀ i, 0 < ⟪p, z i⟫_ℝ * ⟪p, z (i + 2)⟫_ℝ * ⟪z i, z (i + 2)⟫_ℝ := fun p hp i =>
    sign_of (zu i) (zu (i + 2)) (zu (i + 1)) (zo i)
      (by have := zo (i + 1); rw [add_assoc, show (1 : Fin 5) + 1 = 2 from rfl] at this; rw [real_inner_comm]; exact this) (hp _) (hp _) (hp _)
  have zp : ∀ i, 0 < ⟪z i, z (i + 2)⟫_ℝ := fun i =>
    pos_of_mul_pos_right (sg p₀ (fun i => (zc _ _).2 (hp₀ i)) i) (mul_pos (z0 _) (z0 _)).le
  obtain ⟨L, c, P⟩ := exists_pent zu zo zp
  -- the event, up to sign
  let A : Set E := {p | ‖p‖ < 1 ∧ ∀ i, 0 < ⟪p, L (z i)⟫_ℝ ∧ ‖p‖ ^ 2 < 3 * ⟪p, L (z i)⟫_ℝ ^ 2}
  have all : ∀ p, (∀ i, Cand p (z i)) → (∀ i, 0 < ⟪p, z i⟫_ℝ) ∨ ∀ i, 0 < ⟪-p, z i⟫_ℝ := fun p hp => by
    have s : ∀ i, 0 < ⟪p, z i⟫_ℝ * ⟪p, z (i + 2)⟫_ℝ := fun i => pos_of_mul_pos_left (sg p hp i) (zp i).le
    have s0 : 0 < ⟪p, z 0⟫_ℝ * ⟪p, z 2⟫_ℝ := s 0
    have s2 : 0 < ⟪p, z 2⟫_ℝ * ⟪p, z 4⟫_ℝ := s 2
    have s4 : 0 < ⟪p, z 4⟫_ℝ * ⟪p, z 1⟫_ℝ := s 4
    have s1 : 0 < ⟪p, z 1⟫_ℝ * ⟪p, z 3⟫_ℝ := s 1
    rcases lt_or_gt_of_ne (ne (hp 0)) with h | h
    · right
      have h2 := neg_of_mul_pos_right s0 h.le
      have h4 := neg_of_mul_pos_right s2 h2.le
      have h1 := neg_of_mul_pos_right s4 h4.le
      have h3 := neg_of_mul_pos_right s1 h1.le
      intro i; rw [inner_neg_left, neg_pos]; fin_cases i <;> assumption
    · left
      have h2 := pos_of_mul_pos_right s0 h.le
      have h4 := pos_of_mul_pos_right s2 h2.le
      have h1 := pos_of_mul_pos_right s4 h4.le
      have h3 := pos_of_mul_pos_right s1 h1.le
      intro i; fin_cases i <;> assumption
  have cover : {p | ∀ i, Cand p (x i)} ∩ Metric.ball 0 1 ⊆ L ⁻¹' A ∪ L ⁻¹' (-A) := fun p hp => by
    have hp1 : ∀ i, Cand p (z i) := fun i => (zc p i).2 (hp.1 i)
    have hp2 : ‖p‖ < 1 := by simpa using hp.2
    rcases all p hp1 with h | h
    · refine Or.inl ⟨by rw [L.norm_map]; exact hp2, fun i => ?_⟩
      rw [L.inner_map_map, L.norm_map]; exact ⟨h i, hp1 i⟩
    · refine Or.inr (show -(L p) ∈ A from ⟨by rw [norm_neg, L.norm_map]; exact hp2, fun i => ?_⟩)
      rw [← map_neg, L.inner_map_map, L.norm_map, norm_neg]
      refine ⟨h i, ?_⟩
      rw [inner_neg_left, neg_sq]; exact hp1 i
  have mA : MeasurableSet A := by
    have : A = {p | ‖p‖ < 1} ∩ ⋂ i, ({p | 0 < ⟪p, L (z i)⟫_ℝ} ∩ {p | ‖p‖ ^ 2 < 3 * ⟪p, L (z i)⟫_ℝ ^ 2}) := by ext p; simp [A]
    rw [this]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter (MeasurableSet.iInter fun i =>
      (measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop)))
  have vA : volume A ≤ ENNReal.ofReal (0.00805 * (2 * Real.pi / 3)) := by
    rcases A.eq_empty_or_nonempty with h | h
    · rw [h, measure_empty]; exact bot_le
    · exact bound4 P h fun p hp => hp
  have v : volume ({p | ∀ i, Cand p (x i)} ∩ Metric.ball 0 1) ≤ ENNReal.ofReal (0.00805 * (4 / 3 * Real.pi)) := by
    refine (measure_mono cover).trans ((measure_union_le _ _).trans ?_)
    rw [L.measurePreserving.measure_preimage mA.nullMeasurableSet, L.measurePreserving.measure_preimage mA.neg.nullMeasurableSet, Measure.measure_neg]
    refine (add_le_add vA vA).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [PatternRule.dir_real]
  unfold StarBases.sh TenBases.ballMeasure Measure.real
  rw [Measure.restrict_apply' measurableSet_ball, div_le_iff₀ (by positivity)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) v

end TwentyFiveExtra
