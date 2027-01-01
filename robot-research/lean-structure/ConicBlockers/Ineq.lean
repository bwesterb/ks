import ConicBlockers.Tests

/-! # The inequalities of 064zzo, in `X = a / s`, `B = b / s`, `r = s²`, `m = (l + r) / (1 + r)`, `n = m - 1` -/

namespace ConicBlockers

variable {X B r l m n : ℝ}

/-- Section 1: `r D₀(-l/s) > 0`. -/
theorem gap_const (r0 : 0 < r) (n0 : 0 < n) (hm : m = n + 1) (hl : l = m + n * r) (hX : m ≤ l * X) (hB : m ≤ B) :
    n * r * (1 + X) * (1 + B) * ((r * X + l) * (r * B + l)) < (n * (1 + r) * (1 + r * (X * B)) + (1 + r * X ^ 2) * (1 + r * B ^ 2)) * (m * r + l ^ 2) := by
  have m0 : 0 < m := by linarith
  have l0 : 0 < l := by rw [hl]; positivity
  have B0 : 0 < B := by linarith
  have X0 : 0 < X := pos_of_mul_pos_right (by linarith : 0 < l * X) l0.le
  obtain ⟨P, hP⟩ : ∃ P, P = r * (m ^ 2 + n ^ 2 * r) * X ^ 2 - m * n * r * X + m ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * r * X ^ 2 - n * r * l * X + m * l := ⟨_, rfl⟩
  have P0 : 0 < P := by
    have e1 : P = r * m ^ 2 * X ^ 2 + (n * r * X - m / 2) ^ 2 + 3 / 4 * m ^ 2 := by rw [hP]; ring
    rw [e1]; positivity
  have PQ : Q ≤ P := by
    have e1 : P - Q = n * r * (1 + X) * (l * X - m) := by rw [hP, hQ, hl, hm]; ring
    have : 0 ≤ n * r * (1 + X) * (l * X - m) := mul_nonneg (by positivity) (by linarith)
    linarith
  have key : 0 < r * B ^ 2 * P - (n * r * B - m) * Q := by
    rcases le_or_gt m (n * r * B) with c | c
    · have i1 := mul_le_mul_of_nonneg_left PQ (sub_nonneg.2 c)
      have i2 : 0 < (r * B * (B - n) + m) * P := by
        have : 0 < B - n := by linarith
        positivity
      linarith
    · have nr : n * r < 1 := by
        have i1 : n * r * m ≤ n * r * B := mul_le_mul_of_nonneg_left hB (by positivity)
        have i2 : n * r * m < 1 * m := by linarith
        exact lt_of_mul_lt_mul_right i2 m0.le
      have Q0 : 0 < Q := by
        have i1 : n ^ 2 * r * l < 4 * m ^ 2 := by
          have j1 : n * r * (n * l) ≤ 1 * (n * l) := mul_le_mul_of_nonneg_right nr.le (by positivity)
          have j2 : n * l ≤ n * (m + 1) := mul_le_mul_of_nonneg_left (by linarith) n0.le
          have j3 : n * (m + 1) = m ^ 2 - 1 := by rw [hm]; ring
          have : 0 < m ^ 2 := by positivity
          linarith
        have e1 : 4 * m * r * Q = (2 * m * r * X - n * r * l) ^ 2 + r * l * (4 * m ^ 2 - n ^ 2 * r * l) := by rw [hQ]; ring
        have i2 : 0 < r * l * (4 * m ^ 2 - n ^ 2 * r * l) := mul_pos (by positivity) (by linarith)
        refine pos_of_mul_pos_right (?_ : 0 < 4 * m * r * Q) (by positivity)
        rw [e1]; have := sq_nonneg (2 * m * r * X - n * r * l); linarith
      have i1 : 0 < (m - n * r * B) * Q := mul_pos (by linarith) Q0
      have i2 : 0 < r * B ^ 2 * P := by positivity
      linarith
  have e1 : (n * (1 + r) * (1 + r * (X * B)) + (1 + r * X ^ 2) * (1 + r * B ^ 2)) * (m * r + l ^ 2) - n * r * (1 + X) * (1 + B) * ((r * X + l) * (r * B + l)) = (1 + r) * (r * B ^ 2 * P - (n * r * B - m) * Q) := by rw [hP, hQ, hl, hm]; ring
  have : 0 < (1 + r) * (r * B ^ 2 * P - (n * r * B - m) * Q) := by positivity
  linarith

/-- Section 1, the coefficient of the linear term. -/
theorem gap_linear {C : ℝ} (r0 : 0 < r) (n0 : 0 < n) (hm : m = n + 1) (hl : l = m + n * r) (hX : m ≤ l * X) (hB : m ≤ B)
    (h : n * r * (1 + X) * (1 + B) * ((r * X + l) * (r * B + l)) < C * (m * r + l ^ 2)) : n * r * (1 + X) * (1 + B) * (r * (X + B)) ≤ 2 * l * (C - n * r * (1 + X) * (1 + B)) := by
  have m0 : 0 < m := by linarith
  have l0 : 0 < l := by rw [hl]; positivity
  have l1 : 1 < l := by rw [hl, hm]; have : 0 < n * r := by positivity
                        linarith
  have B0 : 0 < B := by linarith
  have X0 : 0 < X := pos_of_mul_pos_right (by linarith : 0 < l * X) l0.le
  obtain ⟨Y, hY⟩ : ∃ Y, Y = n * r * (1 + X) * (1 + B) := ⟨_, rfl⟩
  rw [← hY] at h ⊢
  have Y0 : 0 < Y := by rw [hY]; positivity
  refine le_of_mul_le_mul_right (?_ : _ * (m * r + l ^ 2) ≤ _ * (m * r + l ^ 2)) (by positivity)
  have i0 := mul_lt_mul_of_pos_left h (by positivity : 0 < 2 * l)
  have Bm : 0 ≤ B - m := by linarith
  have l2 : 0 < 2 * l - 1 := by linarith
  have i1 : 0 ≤ (l * X - m) * (l ^ 2 + (2 * l - 1) * (m * r) + 2 * l * r * (B - m)) := mul_nonneg (by linarith) (by positivity)
  have i2 : 0 ≤ l * (B - m) * (l ^ 2 + m * r) := mul_nonneg (mul_nonneg l0.le (by linarith)) (by positivity)
  have l3 : 0 < l - 1 := by linarith
  have i3 : 0 < m * (l - 1) * (l ^ 2 + m * r) := by positivity
  have e1 : l * ((l ^ 2 - m * r) * (X + B) + 2 * l * r * (X * B) - 2 * l * m) = (l * X - m) * (l ^ 2 + (2 * l - 1) * (m * r) + 2 * l * r * (B - m)) + l * (B - m) * (l ^ 2 + m * r) + m * (l - 1) * (l ^ 2 + m * r) := by ring
  have i4 : 0 < (l ^ 2 - m * r) * (X + B) + 2 * l * r * (X * B) - 2 * l * m := pos_of_mul_pos_right (by rw [e1]; linarith : 0 < l * _) l0.le
  have i5 := mul_pos (mul_pos Y0 r0) i4
  linarith

/-- The range of section 2. -/
structure Rg (X B r l m n : ℝ) : Prop where
  r0 : 0 < r
  n0 : 0 < n
  hm : m = n + 1
  hl : l = m + n * r
  l5 : 5 ≤ l
  X0 : 0 < X
  hX : l * X ≤ m
  hB : m ≤ B
  rl : r ^ 2 ≤ l

theorem Rg.facts (h : Rg X B r l m n) : 0 < m ∧ 0 < l ∧ 0 < B ∧ r ≤ m ∧ l ≤ m ^ 2 ∧ 2.236 < m ∧ m * (1 + r) = l + r ∧ l - 1 = n * (1 + r) := by
  obtain ⟨r0, n0, hm, hl, l5, X0, hX, hB, rl⟩ := h
  have m0 : 0 < m := by linarith
  have e1 : m * (1 + r) = l + r := by rw [hl, hm]; ring
  have rm : r ≤ m := by refine le_of_mul_le_mul_right (?_ : _ * (1 + r) ≤ _ * (1 + r)) (by linarith); linarith
  have lm : l ≤ m ^ 2 := by have := mul_le_mul_of_nonneg_left rm n0.le; have e2 : m ^ 2 = m + n * m := by rw [hm]; ring
                            linarith
  refine ⟨m0, by linarith, by linarith, rm, lm, ?_, e1, by rw [hl, hm]; ring⟩
  by_contra c; push Not at c
  have := mul_le_mul c c m0.le (by norm_num); norm_num at this; linarith

/-- Section 3, inequality F. -/
theorem Rg.F (h : Rg X B r l m n) : n * (1 + B) * (r * (1 + X) + (1 + r * X ^ 2) / (B - X)) < (m - n * r * X + r * X ^ 2) * (r * B ^ 2 + (l + r * X ^ 2) / (1 + r * X ^ 2)) := by
  obtain ⟨m0, l0, B0, rm, lm, m2, e1, e2⟩ := h.facts
  obtain ⟨r0, n0, hm, hl, l5, X0, hX, hB, rl⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, v = m / l := ⟨_, rfl⟩
  have vl : l * v = m := by rw [hv]; field_simp
  have v0 : 0 < v := by rw [hv]; positivity
  have Xv : X ≤ v := by refine le_of_mul_le_mul_left (?_ : l * _ ≤ l * _) l0; linarith
  have v5 : 5 * v ≤ m := by rw [← vl]; exact mul_le_mul_of_nonneg_right l5 v0.le
  obtain ⟨D, hD⟩ : ∃ D, D = m - n * r * X + r * X ^ 2 := ⟨_, rfl⟩
  have D1 : m * v ^ 2 * (1 + r) ≤ D := by
    have e3 : D - m * v ^ 2 * (1 + r) = r * (v - X) * (n - X - v) := by
      have : m - n * r * v = m * v := by linear_combination (-1 : ℝ) * vl + v * hl
      rw [hD]; linear_combination this - v ^ 2 * e1 - v * vl
    have : 0 ≤ r * (v - X) * (n - X - v) := mul_nonneg (mul_nonneg r0.le (by linarith)) (by linarith)
    linarith
  have BX : 0 < B - X := by linarith
  have S0 : 0 < 1 + r * X ^ 2 := by positivity
  have DD : 0 < m * v ^ 2 * (1 + r) := by positivity
  rw [← hD]
  have hn : n = m - 1 := by linarith
  have nv : 0 < n - v := by linarith
  have p1 : n * (1 + B) * (1 + X) < D * B ^ 2 := by
    have dv : m * v ^ 2 * (1 + r) = m * v + r * v ^ 2 := by linear_combination v ^ 2 * e1 + v * vl
    have dm : r * n * v ^ 2 + m * v ^ 2 + r * n * v = m := by linear_combination (-v ^ 2 - v) * hl + (v + 1) * vl
    have c1 : n * (1 + m) * (1 + v) < m ^ 2 * (m * v ^ 2 * (1 + r)) := by
      have e3 : m ^ 2 * (m * v ^ 2 * (1 + r)) - n * (1 + m) * (1 + v) = m * v * (m - r) * (n - v) + (1 + v) := by
        rw [dv]; rw [hn] at dm ⊢; linear_combination m * dm
      have : 0 ≤ m * v * (m - r) * (n - v) := mul_nonneg (mul_nonneg (by positivity) (by linarith)) nv.le
      linarith
    have c2 : (1 + B) * m ^ 2 ≤ (1 + m) * B ^ 2 := by
      have : 0 ≤ (B - m) * (B + m + m * B) := mul_nonneg (by linarith) (by positivity)
      linarith
    refine lt_of_mul_lt_mul_right (?_ : _ * m ^ 2 < _ * m ^ 2) (by positivity)
    have c3 : n * (1 + B) * (1 + X) * m ^ 2 ≤ n * (1 + B) * (1 + v) * m ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    have c4 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ n * (1 + v))
    have c5 := mul_lt_mul_of_pos_right c1 (by positivity : 0 < B ^ 2)
    have c6 := mul_le_mul_of_nonneg_right D1 (by positivity : 0 ≤ B ^ 2 * m ^ 2)
    linarith
  have p2 : n * (1 + B) * ((1 + r * X ^ 2) / (B - X)) < D * ((l + r * X ^ 2) / (1 + r * X ^ 2)) := by
    have four : 4 * r ≤ (1 + r) ^ 2 := by have := sq_nonneg (1 - r); linarith
    have ml : m ^ 2 - l = n * (m - r) := by rw [hl, hm]; ring
    have mr0 : 0 ≤ m - r := by linarith
    have R1 : 0 < 1 + r := by linarith
    have c1 : (1 + m) * (1 + r * v ^ 2) ^ 2 < (m + r * v) ^ 2 := by
      have red : ∀ κ : ℝ, 0 < κ → r * (l - 1) * (m - r) ≤ (κ - 1) * (l * m * (1 + r) ^ 2) → (1 + m) * κ ^ 2 < m ^ 2 → (1 + m) * (1 + r * v ^ 2) ^ 2 < (m + r * v) ^ 2 := fun κ κ0 h1 h2 => by
        have g1 : r * (m ^ 2 - l) ≤ (κ - 1) * (l * (l + r)) := by
          refine le_of_mul_le_mul_right (?_ : _ * (1 + r) ≤ _ * (1 + r)) R1
          rw [ml, ← e1]; rw [e2] at h1; linarith
        have g2 : m * (1 + r * v ^ 2) ≤ κ * (m + r * v) := by
          refine le_of_mul_le_mul_right (?_ : _ * l ^ 2 ≤ _ * l ^ 2) (by positivity)
          have h3 : m * (1 + r * v ^ 2) * l ^ 2 = m * (l ^ 2 + r * m ^ 2) := by rw [← vl]; ring
          have h4 : κ * (m + r * v) * l ^ 2 = κ * (m * (l * (l + r))) := by linear_combination κ * r * l * vl
          rw [h3, h4]; have := mul_le_mul_of_nonneg_left g1 m0.le; linarith
        have g3 := mul_le_mul g2 g2 (by positivity) (by positivity)
        refine lt_of_mul_lt_mul_left (?_ : m ^ 2 * _ < m ^ 2 * _) (by positivity)
        have g4 := mul_le_mul_of_nonneg_left g3 (by positivity : 0 ≤ 1 + m)
        have g5 := mul_lt_mul_of_pos_right h2 (by positivity : 0 < (m + r * v) ^ 2)
        linarith
      have b1 : (l - 1) * (m - r) ≤ (l - 1) * m := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have b2 := mul_le_mul_of_nonneg_left b1 r0.le
      have b3 := mul_le_mul_of_nonneg_right four (by have : 0 < l - 1 := by linarith
                                                     positivity : 0 ≤ (l - 1) * m)
      rcases le_or_gt 3 m with c | c
      · refine red (5 / 4) (by norm_num) ?_ (by have := mul_le_mul_of_nonneg_right c m0.le; linarith)
        have : 0 < m * (1 + r) ^ 2 := by positivity
        linarith
      · refine red (11 / 9) (by norm_num) ?_ (by have := mul_lt_mul_of_pos_right m2 m0; linarith)
        have l9 : l ≤ 9 := by have := mul_lt_mul_of_pos_right c m0; linarith
        have := mul_le_mul_of_nonneg_right (by linarith : 9 * (l - 1) ≤ 8 * l) (by positivity : 0 ≤ m * (1 + r) ^ 2)
        linarith
    have mv : m - v = v * (n * (1 + r)) := by rw [← e2]; linear_combination (-1 : ℝ) * vl
    have c2 : n * (1 + m) * (1 + r * v ^ 2) ^ 2 < m * v ^ 2 * (1 + r) * l * (m - v) := by
      have e3 : m * v ^ 2 * (1 + r) * l * (m - v) = n * (m + r * v) ^ 2 := by
        rw [mv]
        have e4 : m * v * (1 + r) = m + r * v := by linear_combination v * e1 + vl
        rw [← e4]; linear_combination m * v ^ 2 * n * (1 + r) ^ 2 * vl
      rw [e3]; have := mul_lt_mul_of_pos_left c1 n0; linarith
    have vm : 0 < m - v := by rw [mv]; positivity
    have c3 : (m - v) * (1 + B) ≤ (B - X) * (1 + m) := by
      have : 0 ≤ (B - m) * (1 + v) := mul_nonneg (by linarith) (by positivity)
      have := mul_le_mul_of_nonneg_right Xv (by positivity : 0 ≤ 1 + m); linarith
    have c4 : (1 + r * X ^ 2) ^ 2 ≤ (1 + r * v ^ 2) ^ 2 := by
      have : X ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ X0.le Xv 2
      exact pow_le_pow_left₀ S0.le (by have := mul_le_mul_of_nonneg_left this r0.le; linarith) 2
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ BX S0]
    have c5 : n * (1 + B) * (1 + r * X ^ 2) ^ 2 < D * l * (B - X) := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (1 + m) < _ * (1 + m)) (by positivity)
      have d1 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ n * (1 + B) * (1 + m))
      have d2 := mul_lt_mul_of_pos_right c2 (by positivity : 0 < 1 + B)
      have d3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ m * v ^ 2 * (1 + r) * l)
      have d4 := mul_le_mul_of_nonneg_right D1 (by positivity : 0 ≤ l * (B - X) * (1 + m))
      linarith
    have D0 : 0 < D := DD.trans_le D1
    have : 0 < D * (r * X ^ 2) * (B - X) := by positivity
    linarith
  have := mul_lt_mul_of_pos_left p1 r0; linarith

/-- Section 4, H: `q h s ≥ 1` is impossible for `r ≤ 1`. -/
theorem Rg.H (h : Rg X B r l m n) (r1 : r ≤ 1) : (1 + r * B ^ 2) * (1 + r * (X * B)) < (B - X) * (l + r * B ^ 2) := by
  obtain ⟨m0, l0, B0, rm, lm, m2, e1, e2⟩ := h.facts
  obtain ⟨r0, n0, hm, hl, l5, X0, hX, hB, rl⟩ := h
  have m3 : 3 ≤ m := by
    by_contra c; push Not at c
    have := mul_lt_mul_of_pos_right c (by linarith : 0 < 1 + r); linarith
  refine lt_of_mul_lt_mul_left (?_ : l * _ < l * _) l0.le
  have i1 : 0 ≤ (m - l * X) * (l + r * B ^ 2 + (1 + r * B ^ 2) * (r * B)) := mul_nonneg (by linarith) (by positivity)
  obtain ⟨w, hw⟩ : ∃ w, w = B - m := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; linarith
  have eB : B = m + w := by rw [hw]; ring
  have l2 : l ≤ 2 * m - 1 := by rw [hl, hm]; have := mul_le_mul_of_nonneg_left r1 n0.le; linarith
  have j1 : 2 * (m + l) ≤ 3 * (m - r) * m := by
    have := mul_nonneg (by linarith : 0 ≤ m - 3) m0.le; have := mul_le_mul_of_nonneg_right r1 m0.le; linarith
  have j2 : m * r ≤ l ^ 2 := by
    have i3 := mul_le_mul_of_nonneg_left r1 m0.le
    have i4 : m ≤ l := by rw [hl]; have : 0 < n * r := by positivity
                          linarith
    have := mul_le_mul_of_nonneg_left l5 l0.le; linarith
  have c0 : 0 < (m ^ 2 - m * r - m - 1) * (m ^ 2 * r + l) := by
    have : 0 < m ^ 2 - m * r - m - 1 := by have := mul_le_mul_of_nonneg_left r1 m0.le; have := mul_le_mul_of_nonneg_left m3 m0.le; linarith
    positivity
  have c1 : 0 ≤ w * (r * m * (3 * (m - r) * m - 2 * (m + l)) + (l ^ 2 - m * r)) := mul_nonneg w0 (add_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have c2 : 0 ≤ w ^ 2 * (r * (3 * (m - r) * m - (m + l))) := mul_nonneg (by positivity) (mul_nonneg r0.le (by linarith))
  have c3 : 0 ≤ w ^ 3 * (r * (m - r)) := mul_nonneg (by positivity) (mul_nonneg r0.le (by linarith))
  have e3 : l * ((B - X) * (l + r * B ^ 2)) - l * ((1 + r * B ^ 2) * (1 + r * (X * B))) = (m - l * X) * (l + r * B ^ 2 + (1 + r * B ^ 2) * (r * B)) + ((m ^ 2 - m * r - m - 1) * (m ^ 2 * r + l) + w * (r * m * (3 * (m - r) * m - 2 * (m + l)) + (l ^ 2 - m * r)) + w ^ 2 * (r * (3 * (m - r) * m - (m + l))) + w ^ 3 * (r * (m - r))) := by
    rw [eB, hl, hm]; ring
  linarith

/-- Section 4, I. -/
theorem Rg.I (h : Rg X B r l m n) (r1 : 1 < r) : 1 < r * (B * (B - 2)) := by
  obtain ⟨m0, l0, B0, rm, lm, m2, e1, e2⟩ := h.facts
  obtain ⟨r0, n0, hm, hl, l5, X0, hX, hB, rl⟩ := h
  have i1 : m * (m - 2) ≤ B * (B - 2) := mul_le_mul hB (by linarith) (by linarith) B0.le
  have i2 := mul_le_mul_of_nonneg_left i1 r0.le
  refine lt_of_lt_of_le ?_ i2
  rcases le_or_gt 5 (r ^ 2) with c | c
  · have j1 : 5 ≤ r * m := by have := mul_le_mul_of_nonneg_left rm r0.le; linarith
    have := mul_le_mul_of_nonneg_right j1 (by linarith : 0 ≤ m - 2); linarith
  · have R1 : 0 < 1 + r := by linarith
    have j1 : 5 + r ≤ m * (1 + r) := by linarith
    have j2 : (5 + r) * (3 - r) ≤ m * (1 + r) * ((m - 2) * (1 + r)) := by
      have r3 : 0 ≤ 3 - r := by by_contra c'; push Not at c'; have := mul_lt_mul_of_pos_right (by linarith : 3 < r) r0; linarith
      exact mul_le_mul j1 (by linarith) r3 (by positivity)
    have j3 : (1 + r) ^ 2 < r * ((5 + r) * (3 - r)) := by
      rcases le_or_gt r 2 with c' | c'
      · have k1 : 0 ≤ (r - 1) * (2 - r) := mul_nonneg (by linarith) (by linarith)
        have k2 := mul_nonneg r0.le k1; linarith
      · have k1 := mul_lt_mul_of_pos_left c r0; linarith
    have j4 := mul_le_mul_of_nonneg_left j2 r0.le
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + r) ^ 2 < _ * (1 + r) ^ 2) (by positivity); linarith

/-- Section 4, J, with `Q = 1 / q`, `T = 1 + n r`. -/
theorem Rg.J (h : Rg X B r l m n) (r1 : 1 < r) {Q : ℝ} (hQ : Q * (1 + r * B ^ 2) = l + r * B ^ 2) : Q ^ 2 + r * B * (2 * Q - 1) < (1 + n * r) * (Q ^ 2 * B - 1) := by
  obtain ⟨m0, l0, B0, rm, lm, m2, e1, e2⟩ := h.facts
  obtain ⟨r0, n0, hm, hl, l5, X0, hX, hB, rl⟩ := h
  have hn : n = m - 1 := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = l + r * B ^ 2 := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have U0 : 0 < 1 + r * B ^ 2 := by positivity
  have Q0 : 0 < Q := by refine pos_of_mul_pos_left (?_ : 0 < Q * (1 + r * B ^ 2)) U0.le; rw [hQ, ← hS]; exact S0
  obtain ⟨d, hd⟩ : ∃ d, d = (l - 1) / S := ⟨_, rfl⟩
  have l1 : 0 < l - 1 := by linarith
  have d0 : 0 < d := by rw [hd]; positivity
  have Qd : Q * (1 - d) = 1 := by
    have e3 : 1 - d = (1 + r * B ^ 2) / S := by rw [hd]; field_simp; rw [hS]; ring
    rw [e3, mul_div_assoc', hQ, ← hS, div_self S0.ne']
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + n * r := ⟨_, rfl⟩
  rw [← hT]
  have T0 : 0 < T := by rw [hT]; positivity
  have n4 : 4 ≤ n * (1 + r) := by linarith
  have T3 : 3 ≤ T := by
    have := mul_lt_mul_of_pos_left r1 n0; rw [hT]; linarith
  have Tr : 5 * r < 3 * T := by
    rcases le_or_gt (r ^ 2) 5 with c | c
    · have r3 : r < 9 / 4 := by by_contra c'; push Not at c'; have := mul_le_mul c' c' (by norm_num) r0.le; norm_num at this; linarith
      refine lt_of_mul_lt_mul_right (?_ : _ * (1 + r) < _ * (1 + r)) (by linarith : 0 ≤ 1 + r)
      have i1 := mul_le_mul_of_nonneg_right n4 r0.le
      rw [hT]
      rcases le_or_gt r (11 / 5) with c' | c'
      · have := mul_le_mul_of_nonneg_right c' r0.le; linarith
      · linarith
    · have i1 : r * r ≤ m * r := mul_le_mul_of_nonneg_right rm r0.le
      rw [hT, hn]
      rcases le_or_gt r (9 / 4) with c' | c'
      · linarith
      · have := sq_nonneg (r - 9 / 4); linarith
  have rB : T ≤ r * B := by
    have i1 := mul_le_mul_of_nonneg_left hB r0.le; rw [hT, hn]; linarith
  have main : 0 < 6 * B - 20 + 30 * d := by
    rcases le_or_gt (10 / 3) B with c | c
    · linarith
    have m3 : m < 10 / 3 := by linarith
    have a1 : 0 < 6 * m ^ 2 + 10 * m - 30 := by have := mul_lt_mul_of_pos_right m2 m0; linarith
    have a2 : 0 < 30 * (m - 1) - (20 - 6 * m) * m ^ 2 := by
      have j1 : 0.569 ≤ m - 5 / 3 := by linarith
      have j2 : 0.569 * 0.569 ≤ (m - 5 / 3) * (m - 5 / 3) := mul_le_mul j1 j1 (by norm_num) (by linarith)
      have j3 := mul_le_mul_of_nonneg_left j2 m0.le
      linarith
    have a3 : (20 - 6 * m) * (l + r * m ^ 2) < 30 * (l - 1) := by
      refine lt_of_mul_lt_mul_left (?_ : m * _ < m * _) m0.le
      have j1 : m * (30 * (l - 1)) - m * ((20 - 6 * m) * (l + r * m ^ 2)) = (m - r) * (6 * m ^ 2 + 10 * m - 30) + r * ((1 + m) * (30 * (m - 1) - (20 - 6 * m) * m ^ 2)) := by rw [hl, hn]; ring
      have j2 : 0 ≤ (m - r) * (6 * m ^ 2 + 10 * m - 30) := mul_nonneg (by linarith) a1.le
      have j3 : 0 < r * ((1 + m) * (30 * (m - 1) - (20 - 6 * m) * m ^ 2)) := by positivity
      linarith
    have a4 : (20 - 6 * B) * (l + r * B ^ 2) ≤ (20 - 6 * m) * (l + r * m ^ 2) := by
      have j1 : 0 ≤ B * (6 * B + 3 * m - 20) + m * (3 * B + 6 * m - 20) := add_nonneg (mul_nonneg B0.le (by linarith)) (mul_nonneg m0.le (by linarith))
      have j2 : 0 ≤ (B - m) * (6 * l + r * (B * (6 * B + 3 * m - 20) + m * (3 * B + 6 * m - 20))) := mul_nonneg (by linarith) (by positivity)
      linarith
    have a5 : d * S = l - 1 := by rw [hd]; field_simp
    refine pos_of_mul_pos_left (?_ : 0 < _ * S) S0.le
    rw [← hS] at a4; linarith
  have i1 : 0 ≤ d ^ 2 * (r * B - T) := mul_nonneg (by positivity) (by linarith)
  have i2 : 0 < B * (3 * T - 5 * r) := mul_pos B0 (by linarith)
  have i3 := mul_pos T0 main
  have i4 : 0 < B * (T - r) - T - 1 + 2 * d * T + d ^ 2 * (r * B - T) := by linarith
  have i5 := mul_pos (by positivity : 0 < Q ^ 2) i4
  have e3 : Q ^ 2 * (B * (T - r) - T - 1 + 2 * d * T + d ^ 2 * (r * B - T)) = T * (Q ^ 2 * B - 1) - (Q ^ 2 + r * B * (2 * Q - 1)) := by
    have e4 : Q * d = Q - 1 := by linarith
    have e5 : Q ^ 2 * (B * (T - r) - T - 1 + 2 * d * T + d ^ 2 * (r * B - T)) = Q ^ 2 * (B * (T - r) - T - 1) + 2 * Q * (Q * d) * T + (Q * d) ^ 2 * (r * B - T) := by ring
    rw [e5, e4]; ring
  linarith

end ConicBlockers
