import HalfTurn.FiveTurn

/-! # Rings of five: the lower bound for the turning (math-model 060c, section 2)

As in the text: with one number `t` fixed the turning falls when the two parameters `a`, `b` with `a b = t` are spread. -/

open Real Set

namespace HalfTurn

/-- The five numbers for `x 0 = t`, `x 2 = 1 - a`, `x 3 = 1 - t / a`. -/
noncomputable def five (t a : ℝ) : Fin 5 → ℝ := ![t, (t / a - t) / (1 - t), 1 - a, 1 - t / a, (a - t) / (1 - t)]

theorem isFive_five {t a : ℝ} (ht : t ≠ 1) (ha : a ≠ 0) : IsFive (five t a) := by
  have h : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  intro i
  fin_cases i
  · show t = (1 - (1 - a)) * (1 - (1 - t / a)); field_simp; ring
  · show (t / a - t) / (1 - t) = (1 - (1 - t / a)) * (1 - (a - t) / (1 - t)); field_simp; ring
  · show 1 - a = (1 - (a - t) / (1 - t)) * (1 - t); field_simp; ring
  · show 1 - t / a = (1 - t) * (1 - (t / a - t) / (1 - t)); field_simp; ring
  · show (a - t) / (1 - t) = (1 - (t / a - t) / (1 - t)) * (1 - (1 - a)); field_simp; ring

/-- Every solution has this form. -/
theorem IsFive.eq_five {x : Fin 5 → ℝ} (h : IsFive x) (h1 : ∀ i, x i < 1) : x = five (x 0) (1 - x 2) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := h.eqs
  have a := h1 0
  have b := h1 2
  have a' : 1 - x 0 ≠ 0 := by linarith
  have b' : 1 - x 2 ≠ 0 := by linarith
  have k1 : x 1 * (1 - x 0) = (1 - x 3) * x 2 := by rw [e0]; linear_combination e1 - (1 - x 3) * e4
  have k4 : x 4 * (1 - x 0) = (1 - x 2) * x 3 := by rw [e0]; linear_combination e4 - (1 - x 2) * e1
  have q : x 0 / (1 - x 2) = 1 - x 3 := by rw [div_eq_iff b', e0]; ring
  funext i
  fin_cases i
  · rfl
  · show x 1 = (x 0 / (1 - x 2) - x 0) / (1 - x 0)
    rw [q, eq_div_iff a', k1, e0]; ring
  · show x 2 = 1 - (1 - x 2); ring
  · show x 3 = 1 - x 0 / (1 - x 2); rw [q]; ring
  · show x 4 = (1 - x 2 - x 0) / (1 - x 0)
    rw [eq_div_iff a', k4, e0]; ring

theorem asin_deriv {u : ℝ → ℝ} {u' a v : ℝ} (hu : HasDerivAt u u' a) (h0 : 0 < u a) (h1 : u a < 1)
    (hv : u' = v * (2 * (√(u a) * √(1 - u a)))) : HasDerivAt (fun a => arcsin √(u a)) v a := by
  have r : √(u a) < 1 := (sqrt_lt' one_pos).2 (by linarith)
  have r0 := sqrt_pos.2 h0
  have r1 : 0 < √(1 - u a) := sqrt_pos.2 (by linarith)
  have := (hasDerivAt_arcsin (by linarith) r.ne).comp a (hu.sqrt h0.ne')
  convert this using 1
  · rfl
  · rw [sq_sqrt h0.le, hv]; field_simp

/-- The inequality behind `turnSum_anti`, for the roots `α, A, Q, S` of `a, 1 - a, a - t, t`. -/
theorem spread_key {α A Q S a t : ℝ} (α0 : 0 < α) (A0 : 0 < A) (Q0 : 0 < Q) (S0 : 0 < S) (α2 : α ^ 2 = a)
    (A2 : A ^ 2 = 1 - a) (Q2 : Q ^ 2 = a - t) (S2 : S ^ 2 = t) (B3 : S ≤ α ^ 2) : a + S * A ≤ α * Q + S := by
  have at0 : 0 < a := by rw [← α2]; positivity
  have B1 : Q ≤ α := by
    rw [← sq_le_sq₀ Q0.le α0.le, Q2, α2]; nlinarith
  have B4 : S ^ 2 ≤ (α ^ 2) ^ 2 := by gcongr
  have B2 : α * A ≤ Q := by
    rw [← sq_le_sq₀ (by positivity) Q0.le, mul_pow, A2, Q2]
    rw [S2] at B4; rw [α2] at B4 ⊢; linarith
  have e1 : (α - Q) * (α + Q) = S ^ 2 := by linear_combination α2 - Q2 - S2
  have e2 : (1 - A) * (1 + A) = α ^ 2 := by linear_combination -A2 - α2
  have e3 : (S * (1 - A) - α * (α - Q)) * ((1 + A) * (α + Q)) = α * S * (α * (α + Q) - S * (1 + A)) := by
    linear_combination S * (α + Q) * e2 - α * (1 + A) * e1
  have e4 : 0 ≤ α * S * (α * (α + Q) - S * (1 + A)) := by
    have := mul_le_mul_of_nonneg_right B3 (by linarith : 0 ≤ 1 + A)
    have := mul_le_mul_of_nonneg_left B2 α0.le
    exact mul_nonneg (by positivity) (by linarith)
  have e5 : 0 ≤ S * (1 - A) - α * (α - Q) := by
    rw [← e3] at e4
    exact nonneg_of_mul_nonneg_left e4 (by positivity)
  linarith

/-- **Spreading lowers the turning.** -/
theorem turnSum_anti {t m : ℝ} (t0 : 0 < t) (t1 : t < 1) (hm : m < 1) :
    AntitoneOn (fun a => turnSum (five t a)) (Icc √t m) := by
  have s0 := sqrt_pos.2 t0
  have s2 : √t ^ 2 = t := sq_sqrt t0.le
  have s1 : √t < 1 := (sqrt_lt' one_pos).2 (by linarith)
  have st : t < √t := by nlinarith
  have d : ∀ a, √t ≤ a → a ≤ m → ∃ D ≤ 0, HasDerivAt (fun a => turnSum (five t a)) D a := by
    intro a h1 h2
    have a1 : a < 1 := h2.trans_lt hm
    have at' : 0 < a - t := by linarith
    have a0 : 0 < a := by linarith
    have t1' : 0 < 1 - t := by linarith
    -- the four roots
    obtain ⟨α, hα⟩ : ∃ α, α = √a := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = √(1 - a) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = √(a - t) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = √t := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = √(1 - t) := ⟨_, rfl⟩
    have α0 : 0 < α := hα ▸ sqrt_pos.2 a0
    have A0 : 0 < A := hA ▸ sqrt_pos.2 (by linarith)
    have Q0 : 0 < Q := hQ ▸ sqrt_pos.2 at'
    have S0 : 0 < S := hS ▸ s0
    have R0 : 0 < R := hR ▸ sqrt_pos.2 t1'
    have α2 : α ^ 2 = a := hα ▸ sq_sqrt a0.le
    have A2 : A ^ 2 = 1 - a := hA ▸ sq_sqrt (by linarith)
    have Q2 : Q ^ 2 = a - t := hQ ▸ sq_sqrt at'.le
    have S2 : S ^ 2 = t := hS ▸ s2
    have R2 : R ^ 2 = 1 - t := hR ▸ sq_sqrt t1'.le
    have b0 : 0 < t / a := div_pos t0 a0
    have b1 : t / a < 1 := (div_lt_one a0).2 (by linarith)
    have b2 : t < t / a := by rw [lt_div_iff₀ a0]; nlinarith
    -- the four derivatives
    have d1 : HasDerivAt (fun a => arcsin √(1 - a)) (-(1 / (2 * (α * A)))) a := by
      refine asin_deriv (u := fun a => 1 - a) ((hasDerivAt_id a).const_sub 1) (by linarith) (by linarith) ?_
      rw [show 1 - (1 - a) = a by ring, ← hα, ← hA]; field_simp
    have d2 : HasDerivAt (fun a => arcsin √((a - t) / (1 - t))) (1 / (2 * (Q * A))) a := by
      refine asin_deriv (u := fun a => (a - t) / (1 - t)) (((hasDerivAt_id a).sub_const t).div_const (1 - t))
        (div_pos at' t1') ((div_lt_one t1').2 (by linarith)) ?_
      rw [show 1 - (a - t) / (1 - t) = (1 - a) / (1 - t) by field_simp; ring, sqrt_div at'.le, sqrt_div (by linarith),
        ← hQ, ← hA, ← hR, ← R2]; field_simp
    have hq : HasDerivAt (fun a => t / a) (-(t / a ^ 2)) a := by
      have := (hasDerivAt_inv a0.ne').const_mul t
      simpa [div_eq_mul_inv, neg_mul, mul_neg] using this
    have d3 : HasDerivAt (fun a => arcsin √(1 - t / a)) (S / (2 * (a * Q))) a := by
      refine asin_deriv (u := fun a => 1 - t / a) (hq.const_sub 1) (by linarith) (by linarith) ?_
      rw [show 1 - (1 - t / a) = t / a by ring, show 1 - t / a = (a - t) / a by field_simp, sqrt_div at'.le,
        sqrt_div t0.le, ← hQ, ← hS, ← hα, ← S2, ← α2]; field_simp
    have d4 : HasDerivAt (fun a => arcsin √((t / a - t) / (1 - t))) (-(S / (2 * (a * (A * Q))))) a := by
      refine asin_deriv (u := fun a => (t / a - t) / (1 - t)) ((hq.sub_const t).div_const (1 - t))
        (div_pos (by linarith) t1') ((div_lt_one t1').2 (by linarith)) ?_
      rw [show 1 - (t / a - t) / (1 - t) = (a - t) / (a * (1 - t)) by field_simp; ring,
        show (t / a - t) / (1 - t) = t * (1 - a) / (a * (1 - t)) by field_simp, sqrt_div at'.le,
        sqrt_div (mul_nonneg t0.le (by linarith)), sqrt_mul t0.le, sqrt_mul a0.le, ← hQ, ← hS, ← hα, ← hA, ← hR, ← R2, ← S2,
        ← α2]; field_simp
    have D := (((d4.const_add (arcsin √t)).add d1).add d3).add d2
    refine ⟨_, ?_, D.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b => ?_)⟩
    · have key := spread_key α0 A0 Q0 S0 α2 A2 Q2 S2 (by rw [α2, hS]; exact h1)
      have e : -(S / (2 * (a * (A * Q)))) + -(1 / (2 * (α * A))) + S / (2 * (a * Q)) + 1 / (2 * (Q * A)) =
          -(α * Q + S - (a + S * A)) / (2 * (a * (A * Q))) := by
        rw [← α2]; field_simp; ring
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    · show turnSum (five t b) = _
      unfold turnSum
      rw [Fin.sum_univ_five]
      show arcsin √t + arcsin √((t / b - t) / (1 - t)) + arcsin √(1 - b) + arcsin √(1 - t / b) +
        arcsin √((b - t) / (1 - t)) = _
      simp only [Pi.add_apply]
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
  · intro a ha
    obtain ⟨D, -, h⟩ := d a ha.1 ha.2
    exact h.continuousAt.continuousWithinAt
  · intro a ha; rw [interior_Icc] at ha
    obtain ⟨D, -, h⟩ := d a ha.1.le ha.2.le
    exact h.differentiableAt.differentiableWithinAt
  · intro a ha; rw [interior_Icc] at ha
    obtain ⟨D, h0, h⟩ := d a ha.1.le ha.2.le
    rw [h.deriv]; exact h0

theorem turnSum_shift (x : Fin 5 → ℝ) (j : Fin 5) : turnSum (fun i => x (i + j)) = turnSum x :=
  Equiv.sum_comp (Equiv.addRight j) fun i => arcsin √(x i)

theorem turnSum_reverse (x : Fin 5 → ℝ) : turnSum (fun i => x (-i)) = turnSum x :=
  Equiv.sum_comp (Equiv.neg (Fin 5)) fun i => arcsin √(x i)

/-- One spreading step, as far as the bound 1/2 allows. -/
theorem spread {x : Fin 5 → ℝ} (h : IsFive x) (h2 : ∀ i, x i ≤ 1 / 2) :
    ∃ y, y = five (x 0) (min (2 * x 0) ((1 + x 0) / 2)) ∧ IsFive y ∧ (∀ i, y i ≤ 1 / 2) ∧ turnSum y ≤ turnSum x := by
  have key : ∀ x : Fin 5 → ℝ, IsFive x → (∀ i, x i ≤ 1 / 2) → x 2 ≤ x 3 →
      ∃ y, y = five (x 0) (min (2 * x 0) ((1 + x 0) / 2)) ∧ IsFive y ∧ (∀ i, y i ≤ 1 / 2) ∧ turnSum y ≤ turnSum x := by
    intro x h h2 h23
    have t2 := h2 0
    have t4 := h.quarter h2 0
    have e := h.eq_five fun i => by linarith [h2 i]
    have b2 := h2 3
    have b4 := h2 4
    rw [e] at b2 b4
    have b2 : 1 - x 0 / (1 - x 2) ≤ 1 / 2 := b2
    have b4 : (1 - x 2 - x 0) / (1 - x 0) ≤ 1 / 2 := b4
    have a2 := h2 2
    have c := h.quarter h2 2
    have e0 : x 0 = (1 - x 2) * (1 - x 3) := h.eqs.1
    set t := x 0 with ht
    set a := 1 - x 2 with ha
    have a0 : 0 < a := by linarith
    have r : √t ≤ a := sqrt_le_iff.2 ⟨a0.le, by nlinarith⟩
    have r' : 1 / 2 ≤ √t := le_sqrt_of_sq_le (by linarith)
    have am : a ≤ min (2 * t) ((1 + t) / 2) := by
      refine le_min ?_ ?_
      · have : 1 / 2 ≤ t / a := by linarith
        rw [le_div_iff₀ a0] at this; linarith
      · rw [div_le_iff₀ (by linarith)] at b4; linarith
    set m := min (2 * t) ((1 + t) / 2) with hm
    have m1 : m ≤ 2 * t := min_le_left _ _
    have m2 : m ≤ (1 + t) / 2 := min_le_right _ _
    have m0 : 0 < m := by linarith
    have k := turnSum_anti (t := t) (m := m) (by linarith) (by linarith) (by linarith) ⟨r, am⟩ ⟨r.trans am, le_rfl⟩ am
    refine ⟨five t m, rfl, isFive_five (by linarith) m0.ne', fun i => ?_, ?_⟩
    · have q1 : t / m ≤ m := by
        rw [div_le_iff₀ m0]
        have : √t ^ 2 = t := sq_sqrt (by linarith)
        nlinarith [mul_self_le_mul_self (sqrt_nonneg t) (r.trans am)]
      fin_cases i
      · exact t2
      · show (t / m - t) / (1 - t) ≤ 1 / 2
        rw [div_le_iff₀ (by linarith)]; linarith
      · show 1 - m ≤ 1 / 2; linarith
      · show 1 - t / m ≤ 1 / 2
        have : 1 / 2 ≤ t / m := by rw [le_div_iff₀ m0]; linarith
        linarith
      · show (m - t) / (1 - t) ≤ 1 / 2
        rw [div_le_iff₀ (by linarith)]; linarith
    · conv_rhs => rw [e]
      exact k
  rcases le_total (x 2) (x 3) with h' | h'
  · exact key x h h2 h'
  · obtain ⟨y, h3, h4, h5, h6⟩ := key _ h.reverse (fun i => h2 _) h'
    exact ⟨y, h3, h4, h5, h6.trans (turnSum_reverse x).le⟩

/-- The extreme ring: 1/2, 1/3, 1/4, 1/3, 1/2. -/
theorem turnSum_extreme : turnSum (five (1 / 2) (3 / 4)) = 2 * π / 3 + 2 * arcsin (1 / √3) := by
  have hp := pi_pos
  have e2 : arcsin √(1 / 2) = π / 4 := by
    rw [← arcsin_sin (by linarith : -(π / 2) ≤ π / 4) (by linarith), sin_pi_div_four]
    congr 1
    rw [sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    linear_combination -this / 4
  have e4 : arcsin √(1 / 4) = π / 6 := by
    rw [← arcsin_sin (by linarith : -(π / 2) ≤ π / 6) (by linarith), sin_pi_div_six]
    congr 1
    rw [sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  have e3 : √(1 / 3) = 1 / √3 := by rw [sqrt_div zero_le_one, sqrt_one]
  unfold turnSum
  rw [Fin.sum_univ_five]
  show arcsin √(1 / 2) + arcsin √((1 / 2 / (3 / 4) - 1 / 2) / (1 - 1 / 2)) + arcsin √(1 - 3 / 4) +
    arcsin √(1 - 1 / 2 / (3 / 4)) + arcsin √((3 / 4 - 1 / 2) / (1 - 1 / 2)) = _
  rw [show ((1 / 2 / (3 / 4) - 1 / 2) / (1 - 1 / 2) : ℝ) = 1 / 3 by norm_num, show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num,
    show (1 - 1 / 2 / (3 / 4) : ℝ) = 1 / 3 by norm_num, show ((3 / 4 - 1 / 2) / (1 - 1 / 2) : ℝ) = 1 / 2 by norm_num,
    e2, e3, e4]
  ring

/-- **The turning is at least `120° + 2 arcsin (1/√3)`**, 190.52... degrees, if all five numbers are at most 1/2. -/
theorem le_turnSum {x : Fin 5 → ℝ} (h : IsFive x) (h2 : ∀ i, x i ≤ 1 / 2) :
    2 * π / 3 + 2 * arcsin (1 / √3) ≤ turnSum x := by
  -- a ring with one number 1/2 whose turning is not larger
  obtain ⟨z, z1, z2, z3, z4⟩ : ∃ z : Fin 5 → ℝ, IsFive z ∧ (∀ i, z i ≤ 1 / 2) ∧ z 0 = 1 / 2 ∧ turnSum z ≤ turnSum x := by
    obtain ⟨y, y1, y2, y3, y4⟩ := spread h h2
    have t2 := h2 0
    have t4 := h.quarter h2 0
    rcases min_choice (2 * x 0) ((1 + x 0) / 2) with hm | hm
    · refine ⟨fun i => y (i + 3), y2.shift 3, fun i => y3 _, ?_, (turnSum_shift y 3).le.trans y4⟩
      show y 3 = 1 / 2
      rw [y1, hm]
      show 1 - x 0 / (2 * x 0) = 1 / 2
      have : x 0 ≠ 0 := by linarith
      field_simp; norm_num
    · refine ⟨fun i => y (i + 4), y2.shift 4, fun i => y3 _, ?_, (turnSum_shift y 4).le.trans y4⟩
      show y 4 = 1 / 2
      rw [y1, hm]
      show ((1 + x 0) / 2 - x 0) / (1 - x 0) = 1 / 2
      have : 1 - x 0 ≠ 0 := by linarith
      field_simp; ring
  obtain ⟨y, y1, -, -, y4⟩ := spread z1 z2
  rw [z3, show min (2 * (1 / 2 : ℝ)) ((1 + 1 / 2) / 2) = 3 / 4 by rw [min_eq_right] <;> norm_num] at y1
  rw [← turnSum_extreme, ← y1]
  exact y4.trans z4

end HalfTurn
