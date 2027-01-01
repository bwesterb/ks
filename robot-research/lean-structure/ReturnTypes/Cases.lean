import ReturnTypes.Scalars

/-! # Type 8 (064zl): the sign cases for `t > 0` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ReturnTypes

variable {b u a t m z : ℝ}

/-- The common bounds if `z ≤ u`, `t < u`. -/
theorem low {u t m z : ℝ} (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (z0 : 0 < z) (tu : t < u) (zu : z ≤ u) (L W y Y : ℝ) (hL : L = 1 + u ^ 2) (hW : W = L + m * t) (hY : Y = t + L * (m + u)) :
    u * t < L ∧ 0 < W - t * z ∧ W < L * (L + m * u) ∧ W < (W - t * z) * (L + m * u) ∧ z < u + m ∧ 0 < m * L ^ 2 * u * z ^ 2 - L * (t + L * m - 2 * (m * u * t)) * z + u * t * W + m * L * Y := by
  have L0 : 0 < L := by rw [hL]; positivity
  have L1 : 1 ≤ L := by rw [hL]; linarith [sq_nonneg u]
  have mt := mul_pos m0 t0; have mu := mul_pos m0 u0
  have i1 : u * t < u ^ 2 := by rw [sq]; exact mul_lt_mul_of_pos_left tu u0
  have i2 : t * z ≤ u * t := by rw [mul_comm u]; exact mul_le_mul_of_nonneg_left zu t0.le
  have s1 : 1 + m * t < W - t * z := by linarith
  refine ⟨by linarith, by linarith, ?_, ?_, by linarith, ?_⟩
  · have := mul_pos m0 (sub_pos.2 tu); have := mul_le_mul_of_nonneg_right L1 mu.le; have := mul_le_mul_of_nonneg_right L1 L0.le
    have : L * L = L + L * u ^ 2 := by rw [hL]; ring
    have := mul_pos L0 (pow_pos u0 2); linarith
  · have := mul_lt_mul_of_pos_right s1 (by positivity : 0 < L + m * u)
    have := mul_le_mul_of_nonneg_left L1 mt.le; have := mul_pos mt mu; linarith
  · have W0 : L < W := by linarith
    have j1 := mul_lt_mul_of_pos_left W0 (mul_pos u0 t0)
    have j2 := mul_le_mul_of_nonneg_left i2 L0.le
    have j3 := mul_le_mul_of_nonneg_left zu (by positivity : 0 ≤ L ^ 2 * m)
    have j4 : 0 < m * L ^ 2 * u * z ^ 2 := by positivity
    have j5 : 0 < L * (m * u * t) * z := by positivity
    have j6 : m * L * Y = m * L * t + L ^ 2 * m ^ 2 + L ^ 2 * m * u := by rw [hY]; ring
    have j7 : 0 < m * L * t + L ^ 2 * m ^ 2 := by positivity
    rw [j6]; linarith

/-- The conclusion for `a > 0`. -/
theorem Ret.pos (h : Ret b u a t m z) (ha : 0 < a) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (z0 : 0 < z) (L W X y Y : ℝ) (hL : L = 1 + u ^ 2) (hW : W = L + m * t) (hX : X = W + L * z ^ 2) (hy : y = t + L * m - m * u * t) (hY : Y = t + L * (m + u))
    (ut : u * t < L) (S0 : 0 < W - t * z) (S1 : W < L * (L + m * u)) (S2 : (W + m * L * z) * W < L * (L + m * u) * X) (S3 : W < (W - t * z) * (L + m * u))
    (S4 : 0 < L ^ 2 * z ^ 2 - L * (u - t + m) * z + L ^ 2 + L * (m * u) - W) (S5 : z < u + m) (S6 : 0 < m * L ^ 2 * u * z ^ 2 - L * (t + L * m - 2 * (m * u * t)) * z + u * t * W + m * L * Y)
    (g0 : 0 ≤ W + z * L * (u - t)) (a1 : a * m < L + m * u) (a2 : a * m * (W + z * L * (u - t)) < X * (L + m * u)) (a3 : a * (L * z * y - u * t * W) < X * Y) : False := by
  have L0 : 0 < L := by rw [hL]; positivity
  have mt := mul_pos m0 t0
  have W0 : 0 < W := by rw [hW]; positivity
  have X0 : 0 < X := by rw [hX]; positivity
  have Y0 : 0 < Y := by rw [hY]; positivity
  have J0 : 0 < L + m * u := by positivity
  have Lz : 0 < m * L * z := by positivity
  have XL : W * (L * (L + m * u)) ≤ X * (L * (L + m * u)) := mul_le_mul_of_nonneg_right (by rw [hX]; have : 0 < L * z ^ 2 := by positivity
                                                                                            linarith) (by positivity)
  have S4' : (W + m * L * z) * (W + z * L * (u - t)) < L * (L + m * u) * X := by
    have := mul_pos W0 S4
    have e : L * (L + m * u) * X - (W + m * L * z) * (W + z * L * (u - t)) = W * (L ^ 2 * z ^ 2 - L * (u - t + m) * z + L ^ 2 + L * (m * u) - W) := by rw [hX]; linear_combination (-(L ^ 2 * z ^ 2)) * hW
    linarith
  have S6' : (W + m * L * z) * (L * z * y - u * t * W) < m * L * X * Y := by
    have := mul_pos W0 S6
    have e : m * L * X * Y - (W + m * L * z) * (L * z * y - u * t * W) = W * (m * L ^ 2 * u * z ^ 2 - L * (t + L * m - 2 * (m * u * t)) * z + u * t * W + m * L * Y) := by
      rw [hX, hY, hy]; linear_combination (-(m * L ^ 2 * u * z ^ 2)) * hW
    linarith
  refine h.sectors u0 t0 m0 z0 L W X y Y (max (t / L) (a * (m * t) / W)) (m / (L + m * u)) hL hW hX hy hY ut S0 S4 S5 S6 g0 (le_max_left _ _) (le_max_right _ _) le_rfl ?_ ?_ ?_ ?_ ?_ ?_
  · refine le_trans (by rw [neg_mul, neg_div]; exact neg_nonpos.2 (by positivity) : _ ≤ (0 : ℝ)) (by positivity)
  · refine max_mul (frac L0 J0 ?_) (frac W0 J0 ?_)
    · have := mul_lt_mul_of_pos_left S1 mt; linarith
    · have := mul_lt_mul_of_pos_left a1 (mul_pos mt W0); linarith
  · refine max_mul ?_ ?_
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ L0]
      have := mul_le_mul_of_nonneg_right (by linarith : W ≤ W + m * L * z) g0
      have := mul_lt_mul_of_pos_left (lt_of_le_of_lt this S4') t0; linarith
    · rw [div_mul_eq_mul_div, div_mul_cancel₀ _ W0.ne']; have := mul_lt_mul_of_pos_left a2 t0; linarith
  · refine max_mul ?_ ?_
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ L0]
      rcases le_total 0 (L * z * y - u * t * W) with q | q
      · have := mul_le_mul_of_nonneg_right (by linarith : W ≤ W + m * L * z) q
        have := mul_lt_mul_of_pos_left (lt_of_le_of_lt this S6') t0; linarith
      · have := mul_nonneg (mul_pos t0 W0).le (neg_nonneg.2 q); have : 0 < m * t * X * Y * L := by positivity
        linarith
    · rw [div_mul_eq_mul_div, div_mul_cancel₀ _ W0.ne']; have := mul_lt_mul_of_pos_left a3 mt; linarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ J0]; have := mul_lt_mul_of_pos_left S2 m0; linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ J0]; have := mul_lt_mul_of_pos_left S3 m0; linarith

/-- The conclusion for `a < 0`. -/
theorem Ret.neg (h : Ret b u a t m z) (ha : a < 0) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (z0 : 0 < z) (L W X y Y : ℝ) (hL : L = 1 + u ^ 2) (hW : W = L + m * t) (hX : X = W + L * z ^ 2) (hy : y = t + L * m - m * u * t) (hY : Y = t + L * (m + u))
    (ut : u * t < L) (S0 : 0 < W - t * z) (S1 : W < L * (L + m * u)) (S2 : (W + m * L * z) * W < L * (L + m * u) * X) (S3 : W < (W - t * z) * (L + m * u))
    (S4 : 0 < L ^ 2 * z ^ 2 - L * (u - t + m) * z + L ^ 2 + L * (m * u) - W) (S5 : z < u + m) (S6 : 0 < m * L ^ 2 * u * z ^ 2 - L * (t + L * m - 2 * (m * u * t)) * z + u * t * W + m * L * Y)
    (g0 : 0 ≤ W + z * L * (u - t)) (a1 : -a * t < L) (a2 : -a * t * (W + m * L * z) < L * X) (a3 : -a * t < W - t * z) : False := by
  have L0 : 0 < L := by rw [hL]; positivity
  have mt := mul_pos m0 t0
  have W0 : 0 < W := by rw [hW]; positivity
  have X0 : 0 < X := by rw [hX]; positivity
  have Y0 : 0 < Y := by rw [hY]; positivity
  have J0 : 0 < L + m * u := by positivity
  have Lz : 0 < m * L * z := by positivity
  have S4' : (W + m * L * z) * (W + z * L * (u - t)) < L * (L + m * u) * X := by
    have := mul_pos W0 S4
    have e : L * (L + m * u) * X - (W + m * L * z) * (W + z * L * (u - t)) = W * (L ^ 2 * z ^ 2 - L * (u - t + m) * z + L ^ 2 + L * (m * u) - W) := by rw [hX]; linear_combination (-(L ^ 2 * z ^ 2)) * hW
    linarith
  have S6' : (W + m * L * z) * (L * z * y - u * t * W) < m * L * X * Y := by
    have := mul_pos W0 S6
    have e : m * L * X * Y - (W + m * L * z) * (L * z * y - u * t * W) = W * (m * L ^ 2 * u * z ^ 2 - L * (t + L * m - 2 * (m * u * t)) * z + u * t * W + m * L * Y) := by
      rw [hX, hY, hy]; linear_combination (-(m * L ^ 2 * u * z ^ 2)) * hW
    linarith
  refine h.sectors u0 t0 m0 z0 L W X y Y (t / L) (max (m / (L + m * u)) (-a * (m * t) / W)) hL hW hX hy hY ut S0 S4 S5 S6 g0 le_rfl ?_ (le_max_left _ _) (le_max_right _ _) ?_ ?_ ?_ ?_ ?_
  · refine le_trans (?_ : _ ≤ (0 : ℝ)) (by positivity)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha.le mt.le) W0.le
  · refine mul_max (frac L0 J0 ?_) (frac L0 W0 ?_)
    · have := mul_lt_mul_of_pos_left S1 mt; linarith
    · have := mul_lt_mul_of_pos_left a1 (mul_pos mt W0); linarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ L0]
    have := mul_le_mul_of_nonneg_right (by linarith : W ≤ W + m * L * z) g0
    have := mul_lt_mul_of_pos_left (lt_of_le_of_lt this S4') t0; linarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ L0]
    rcases le_total 0 (L * z * y - u * t * W) with q | q
    · have := mul_le_mul_of_nonneg_right (by linarith : W ≤ W + m * L * z) q
      have := mul_lt_mul_of_pos_left (lt_of_le_of_lt this S6') t0; linarith
    · have := mul_nonneg (mul_pos t0 W0).le (neg_nonneg.2 q); have : 0 < m * t * X * Y * L := by positivity
      linarith
  · refine max_mul ?_ ?_
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ J0]; have := mul_lt_mul_of_pos_left S2 m0; linarith
    · rw [div_mul_eq_mul_div, div_mul_cancel₀ _ W0.ne']; have := mul_lt_mul_of_pos_left a2 m0; linarith
  · refine lt_of_lt_of_le (?_ : _ < m * (W - t * z)) le_rfl
    rcases max_choice (m / (L + m * u)) (-a * (m * t) / W) with q | q <;> rw [q]
    · rw [div_mul_eq_mul_div, div_lt_iff₀ J0]; have := mul_lt_mul_of_pos_left S3 m0; linarith
    · rw [div_mul_cancel₀ _ W0.ne']; have := mul_lt_mul_of_pos_left a3 m0; linarith

/-- `S2` from `S4` if `t ≤ u`. -/
theorem s2 {u t m z L W X : ℝ} (L0 : 0 < L) (z0 : 0 < z) (m0 : 0 < m) (W0 : 0 < W) (tu : t ≤ u) (hW : W = L + m * t) (hX : X = W + L * z ^ 2) (S4 : 0 < L ^ 2 * z ^ 2 - L * (u - t + m) * z + L ^ 2 + L * (m * u) - W) :
    (W + m * L * z) * W < L * (L + m * u) * X := by
  have := mul_pos W0 S4
  have e : L * (L + m * u) * X - (W + m * L * z) * (W + z * L * (u - t)) = W * (L ^ 2 * z ^ 2 - L * (u - t + m) * z + L ^ 2 + L * (m * u) - W) := by rw [hX]; linear_combination (-(L ^ 2 * z ^ 2)) * hW
  have i := mul_nonneg (by positivity : 0 ≤ (W + m * L * z) * (z * L)) (sub_nonneg.2 tu)
  linarith

/-- **Case I, `a > 0`**: `z ≤ u`, `m < 2u`, and `a ≤ z` or `ma < 1`. -/
theorem Ret.one (h : Ret b u a t m z) (ha : 0 < a) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (z0 : 0 < z) (zu : z ≤ u) (m2 : m < 2 * u) (az : a ≤ z ∨ m * a < 1) : False := by
  have ht := h.2.2.1
  have tu : t < u := by have := mul_pos t0 (pow_pos ha 2); linarith
  have au : a < u := by have := mul_pos t0 (by positivity : 0 < 1 + a ^ 2); linarith
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + u ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = L + m * t := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = W + L * z ^ 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = t + L * m - m * u * t := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = t + L * (m + u) := ⟨_, rfl⟩
  obtain ⟨ut, S0, S1, S3, S5, S6⟩ := low u0 t0 m0 z0 tu zu L W y Y hL hW hY
  have L0 : 0 < L := by rw [hL]; positivity
  have L1 : 1 ≤ L := by rw [hL]; linarith [sq_nonneg u]
  have mt := mul_pos m0 t0; have mu := mul_pos m0 u0
  have W0 : 0 < W := by rw [hW]; positivity
  have X0 : 0 < X := by rw [hX]; positivity
  have Y0 : 0 < Y := by rw [hY]; positivity
  have g : 0 < u - t := sub_pos.2 tu
  have S4 : 0 < L ^ 2 * z ^ 2 - L * (u - t + m) * z + L ^ 2 + L * (m * u) - W := by
    have i1 := mul_pos (by linarith : 0 < 2 * u - m) (by linarith : 0 < 2 * u + m)
    have i2 := mul_pos t0 g; have i3 := mul_pos m0 g
    have i4 : 0 < u ^ 4 := by positivity
    have i5 : 0 < m * u ^ 3 := by positivity
    have i6 := mul_pos g g
    have i7 := sq_nonneg (2 * (L * z) - (u - t + m))
    have i8 : L ^ 2 + L * (m * u) - W = u ^ 2 + u ^ 4 + m * u + m * u ^ 3 - m * t := by rw [hW, hL]; ring
    have i9 : 0 < u * t := by positivity
    nlinarith
  refine h.pos ha u0 t0 m0 z0 L W X y Y hL hW hX hy hY ut S0 S1 (s2 L0 z0 m0 W0 tu.le hW hX S4) S3 S4 S5 S6 (by positivity) ?_ ?_ ?_
  · have := mul_lt_mul_of_pos_left au m0; linarith
  · have zg : z * L * (u - t) ≤ z * L * u := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have g1 : 0 < z * L * (u - t) := by positivity
    rcases az with q | q
    · have i1 : a * m ≤ m * u := by rw [mul_comm m]; exact mul_le_mul_of_nonneg_right au.le m0.le
      have i2 := mul_le_mul_of_nonneg_right i1 W0.le
      have i3 : a * (z * L * (u - t)) ≤ z * (z * L * u) := mul_le_mul q zg g1.le z0.le
      have i4 := mul_le_mul_of_nonneg_left i3 m0.le
      have i5 := mul_pos X0 L0
      rw [hX] at i5 ⊢; linarith
    · have i1 := mul_lt_mul_of_pos_right q (by positivity : 0 < W + z * L * (u - t))
      have i2 := mul_pos X0 mu
      have i3 : X * L = W + u ^ 2 * W + L ^ 2 * z ^ 2 := by rw [hX]; linear_combination W * hL
      have i4 : u ^ 2 * L ≤ u ^ 2 * W := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have i5 : L * z ^ 2 ≤ L ^ 2 * z ^ 2 := by have := mul_le_mul_of_nonneg_right L1 (by positivity : 0 ≤ L * z ^ 2); linarith
      have i6 := mul_nonneg L0.le (sq_nonneg (u - z))
      have i7 : 0 < L * (u * z) := by positivity
      linarith
  · have yY : y ≤ t + L * m := by rw [hy]; have : 0 < m * u * t := by positivity
                                  linarith
    have i0 : 0 < a * (u * t * W) := by positivity
    have i1 : a * (L * z * y) ≤ a * (L * z * (t + L * m)) := by gcongr
    have i2 : X * (t + L * m) + X * (L * u) = X * Y := by rw [hY]; ring
    have i3 := mul_pos X0 (mul_pos L0 u0)
    rcases az with q | q
    · have i4 := mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ L * z * (t + L * m))
      have i5 := mul_pos W0 (by positivity : 0 < t + L * m)
      rw [hX] at i2 i3 ⊢; linarith
    · have i4 := mul_lt_mul_of_pos_right q (by positivity : 0 < L ^ 2 * z)
      have i5 := mul_le_mul_of_nonneg_right au.le (by positivity : 0 ≤ L * z * t)
      have i6 : (L + L * z ^ 2) * (t + L * u) ≤ X * Y := by
        refine mul_le_mul (by rw [hX]; linarith) (by rw [hY]; have := mul_pos L0 m0; linarith) (by positivity) X0.le
      have i7 := mul_nonneg (mul_pos L0 t0).le (sq_nonneg (u * z - 2))
      have i8 : t * u ^ 2 * (L * z ^ 2) ≤ L * u * (L * z ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := mul_lt_mul_of_pos_right ut u0; linarith
      have i9 := mul_le_mul_of_nonneg_left zu (by positivity : 0 ≤ L ^ 2)
      have j1 : 0 < L * (L * z ^ 2) * u := by positivity
      have j2 : 0 < L * z ^ 2 * t := by positivity
      linarith

/-- `-a t ≤ L - u t` and `-a t ≤ 1 + u²/4`. -/
theorem at_le {u a t : ℝ} (ht : t * (1 + a ^ 2) = u - a) : -a * t ≤ 1 + u ^ 2 - u * t ∧ -a * t ≤ 1 + u ^ 2 / 4 ∧ 4 * (t * (t - u)) ≤ 1 := by
  have H : 0 < 1 + a ^ 2 := by positivity
  refine ⟨le_of_mul_le_mul_right ?_ H, le_of_mul_le_mul_right ?_ H, ?_⟩
  · have e : -a * t * (1 + a ^ 2) + u * t * (1 + a ^ 2) = (u - a) ^ 2 := by linear_combination (u - a) * ht
    have := sq_nonneg (1 + u * a); linarith
  · have e : -a * t * (1 + a ^ 2) = -a * (u - a) := by linear_combination (-a) * ht
    have := sq_nonneg (1 + u * a / 2); have := sq_nonneg u; rw [e]; linarith
  · have := sq_nonneg (2 * t * a + 1)
    have e : 4 * (t * (t - u)) = 1 - (2 * t * a + 1) ^ 2 := by linear_combination 4 * t * ht
    linarith

/-- **Case I, `a < -1/u`**: here `z = u`, and `m (u - a) ≤ L (-ua-1)` or `m L ≤ u (1 + 2u²)`. -/
theorem Ret.two (h : Ret b u a t m u) (ha : a < 0) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (ua : 1 < u * -a) (hm : m * (u - a) ≤ (1 + u ^ 2) * (u * -a - 1) ∨ m * (1 + u ^ 2) ≤ u * (1 + 2 * u ^ 2)) : False := by
  have ht := h.2.2.1
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have tu : t < u := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + a ^ 2) < _ * (1 + a ^ 2)) A0.le
    rw [ht]; have := mul_pos (neg_pos.2 ha) (sub_pos.2 ua); linarith
  obtain ⟨at1, at2, -⟩ := at_le ht
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + u ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = L + m * t := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = W + L * u ^ 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = t + L * m - m * u * t := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = t + L * (m + u) := ⟨_, rfl⟩
  obtain ⟨ut, S0, S1, S3, S5, S6⟩ := low u0 t0 m0 u0 tu le_rfl L W y Y hL hW hY
  rw [← hL] at hm at1
  have L0 : 0 < L := by rw [hL]; positivity
  have L1 : 1 ≤ L := by rw [hL]; linarith [sq_nonneg u]
  have mt := mul_pos m0 t0; have mu := mul_pos m0 u0
  have W0 : 0 < W := by rw [hW]; positivity
  have α0 : 0 < -a := neg_pos.2 ha
  have at0 : 0 < -a * t := by positivity
  have uL : m ≤ u * L := by
    rcases hm with q | q
    · refine le_of_mul_le_mul_right (q.trans ?_) (by linarith : 0 < u - a)
      have : 0 < L * (1 + u ^ 2) := by positivity
      linarith
    · refine le_of_mul_le_mul_right (q.trans ?_) L0
      have : u * L * L = u * (1 + 2 * u ^ 2) + u ^ 5 := by rw [hL]; ring
      have : 0 < u ^ 5 := by positivity
      linarith
  have S4 : 0 < L ^ 2 * u ^ 2 - L * (u - t + m) * u + L ^ 2 + L * (m * u) - W := by
    have e : L ^ 2 * u ^ 2 - L * (u - t + m) * u + L ^ 2 + L * (m * u) - W = L ^ 2 * u ^ 2 + L * (u * t) - m * t := by rw [hW]; linear_combination L * hL
    have i1 := mul_le_mul uL tu.le t0.le (by positivity)
    have i2 := mul_le_mul_of_nonneg_right L1 (by positivity : 0 ≤ L * u ^ 2)
    have i3 : 0 < L * (u * t) := by positivity
    rw [e]; linarith
  have g : 0 < u - t := sub_pos.2 tu
  refine h.neg ha u0 t0 m0 u0 L W X y Y hL hW hX hy hY ut S0 S1 (s2 L0 u0 m0 W0 tu.le hW hX S4) S3 S4 S5 S6 (by positivity) ?_ ?_ ?_
  · have := mul_pos u0 t0; linarith
  · have i1 := mul_pos mt L0
    rcases hm with q | q
    · have i2 : -a * t * (m * L * u) ≤ L ^ 2 * u ^ 2 := by
        refine le_of_mul_le_mul_right ?_ A0
        have e : -a * t * (m * L * u) * (1 + a ^ 2) = -a * L * u * (m * (u - a)) := by linear_combination (-a) * (m * L * u) * ht
        have i3 := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ -a * L * u)
        have i4 : 0 < L ^ 2 * u * (-a) := by positivity
        have i5 : 0 < L ^ 2 * u ^ 2 := by positivity
        rw [e]; linarith
      have i3 := mul_le_mul_of_nonneg_right at1 W0.le
      have i4 : 0 < u * t * W := by positivity
      rw [hX]; linarith
    · have i2 := mul_lt_mul_of_pos_right (by linarith [mul_pos u0 t0] : -a * t < L) mt
      have i3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q u0.le) at0.le
      have i4 := mul_le_mul_of_nonneg_right at2 (by positivity : 0 ≤ L + u * (1 + 2 * u ^ 2) * u)
      have i5 : L * (L + L * u ^ 2) - (1 + u ^ 2 / 4) * (L + u * (1 + 2 * u ^ 2) * u) = 3 / 4 * u ^ 2 + u ^ 4 / 2 + u ^ 6 / 2 := by rw [hL]; ring
      have i6 : 0 < 3 / 4 * u ^ 2 + u ^ 4 / 2 + u ^ 6 / 2 := by positivity
      rw [hX]
      have i7 : -a * t * (W + m * L * u) = -a * t * L + -a * t * (m * t) + -a * t * (m * L * u) := by rw [hW]; ring
      have i8 : L * (W + L * u ^ 2) = L * (L + L * u ^ 2) + L * (m * t) := by rw [hW]; ring
      rw [i7, i8]; linarith
  · have e : W - t * u = L - u * t + m * t := by rw [hW]; ring
    rw [e]; linarith

end ReturnTypes
