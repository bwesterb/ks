import ReturnTypes.EightEnd

/-! # Type 15 (064zs): coordinates and tests on two stars -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SamePairTwice

/-- The coordinates of 064zs, section 1. -/
def Pa (t v w d e a c : ℝ) : Prop := 0 < d ∧ 0 < e ∧ a * (1 + t ^ 2) = d ∧ c * (1 + v ^ 2) = d ∧ a * c * ((t - w) * (w - v)) = 1 + w ^ 2 ∧ (t ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0) ∧
  ∃ (Y : Type) (y : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (q : Fin 5 → Y) (ax : Fin 3 → Y), Five y F t₀ single q ax ∧
  y (q 0) = !₂[1, a, a * t] ∧ y (q 1) = !₂[1, 0, 0] ∧ y (q 2) = !₂[1, c, c * v] ∧ y (q 3) = !₂[1, d, 0] ∧ y (q 4) = !₂[1, 0, e] ∧
  (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[a * (t - w), w, -1]) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[0, 1, w]) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[c * (v - w), w, -1]

variable {t v w d e a c : ℝ}

theorem Pa.basic (h : Pa t v w d e a c) : 0 < a ∧ 0 < c ∧ 0 < (t - w) * (w - v) ∧ 1 + c * v * e ≠ 0 := by
  obtain ⟨d0, e0, ha, hc, hw, -, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -⟩ := h
  have a0 : 0 < a := by by_contra n; have := mul_nonneg (neg_nonneg.2 (not_lt.1 n)) (by positivity : 0 ≤ 1 + t ^ 2); linarith
  have c0 : 0 < c := by by_contra n; have := mul_nonneg (neg_nonneg.2 (not_lt.1 n)) (by positivity : 0 ≤ 1 + v ^ 2); linarith
  refine ⟨a0, c0, ?_, ?_⟩
  · by_contra n; have := mul_nonneg (mul_pos a0 c0).le (neg_nonneg.2 (not_lt.1 n)); have := sq_nonneg w; linarith
  · have := k.non 2 4 (by decide); rw [y2, y4, ip3] at this; intro e; exact this (by linarith)

/-- Exchange of `A` and `C`. -/
theorem Pa.swap (h : Pa t v w d e a c) : Pa v t w d e c a := by
  obtain ⟨d0, e0, ha, hc, hw, ⟨n1, n2, n3⟩, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, f0, f1, f2⟩ := h
  have k' := k.perm (pat' := single) (σ := ![2, 1, 0, 3, 4]) (τ := ![2, 1, 0]) (by decide) (by decide) (by decide) (by decide)
  exact ⟨d0, e0, hc, ha, by linarith, ⟨n2, n1, n3⟩, Y, y, F, t₀, _, _, k', y2, y1, y0, y3, y4, f2, f1, f0⟩

/-- **Drop B, E** and prescribe the axis of `B`. -/
theorem Pa.be (h : Pa t v w d e a c) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₁ ≤ t) (a2 : t ≤ l₁) (a3 : -n₂ ≤ t - e / a) (a4 : t - e / a ≤ l₂) (b1 : -n₁ ≤ v) (b2 : v ≤ l₁) (b3 : -n₂ ≤ v - e / c) (b4 : v - e / c ≤ l₂) (d1 : -n₂ ≤ -(e / d)) (d2 : -(e / d) ≤ l₂)
    (f1 : -n₁ ≤ w) (f2 : w ≤ l₁) (f3 : -n₂ ≤ w) (f4 : w ≤ l₂) (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + e ^ 2) (c12 : n₁ * l₂ < 1 + e ^ 2) (c21 : n₂ * l₁ < 1 + e ^ 2) : False := by
  obtain ⟨a0, c0, -, -⟩ := h.basic
  obtain ⟨d0, e0, ha, hc, hw, -, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, ⟨κ, κ0, fB⟩, -⟩ := h
  refine drop_bounds k (m := 1) (n := 4) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[0, 1, 0]) (w₁ := !₂[0, 0, 1]) (w₂ := !₂[-e, 0, 1])
    (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero)))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y4, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y4, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith)
  rintro x (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (q 0)); rw [y0]
      refine slope t (t - e / a) ?_ ?_ ?_ a1 a2 a3 a4 <;> rw [ip3]
      · intro e; apply a0.ne'; linarith
      · rw [ip3]; ring
      · rw [ip3]; field_simp; ring
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 2)); rw [y2]
      refine slope v (v - e / c) ?_ ?_ ?_ b1 b2 b3 b4 <;> rw [ip3]
      · intro e; apply c0.ne'; linarith
      · rw [ip3]; ring
      · rw [ip3]; field_simp; ring
    · change Bd _ _ _ _ _ _ _ (y (q 3)); rw [y3]
      refine slope 0 (-(e / d)) ?_ ?_ ?_ (by linarith) hl₁ d1 d2 <;> rw [ip3]
      · intro e; apply d0.ne'; linarith
      · rw [ip3]; ring
      · rw [ip3]; field_simp; ring
    · exact (p1 rfl).elim
  · rw [Set.mem_singleton_iff.1 hj, fB, smv]
    refine slope w w ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · intro e; apply κ0; linarith
    · rw [ip3]; ring
    · rw [ip3]; ring

/-- **Drop B, D** and prescribe the axis of `B`. -/
theorem Pa.bd (h : Pa t v w d e a c) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₁ ≤ 1 / t) (a2 : 1 / t ≤ l₁) (a3 : -n₂ ≤ -t) (a4 : -t ≤ l₂) (b1 : -n₁ ≤ 1 / v) (b2 : 1 / v ≤ l₁) (b3 : -n₂ ≤ -v) (b4 : -v ≤ l₂) (d1 : -n₂ ≤ -(d / e)) (d2 : -(d / e) ≤ l₂)
    (f1 : -n₁ ≤ 1 / w) (f2 : 1 / w ≤ l₁) (f3 : -n₂ ≤ 1 / w) (f4 : 1 / w ≤ l₂) (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + d ^ 2) (c12 : n₁ * l₂ < 1 + d ^ 2) (c21 : n₂ * l₁ < 1 + d ^ 2) : False := by
  obtain ⟨a0, c0, -, -⟩ := h.basic
  obtain ⟨d0, e0, ha, hc, hw, ⟨t0, v0, w0⟩, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, ⟨κ, κ0, fB⟩, -⟩ := h
  refine drop_bounds k (m := 1) (n := 3) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[0, 0, 1]) (w₁ := !₂[0, 1, 0]) (w₂ := !₂[-d, 1, 0])
    (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inl one_ne_zero)))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith)
  rintro x (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (q 0)); rw [y0]
      refine slope (1 / t) (-t) ?_ ?_ ?_ a1 a2 a3 a4 <;> rw [ip3]
      · have := mul_ne_zero a0.ne' t0; intro e; apply this; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; linear_combination ha
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 2)); rw [y2]
      refine slope (1 / v) (-v) ?_ ?_ ?_ b1 b2 b3 b4 <;> rw [ip3]
      · have := mul_ne_zero c0.ne' v0; intro e; apply this; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; linear_combination hc
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 4)); rw [y4]
      refine slope 0 (-(d / e)) ?_ ?_ ?_ (by linarith) hl₁ d1 d2 <;> rw [ip3]
      · intro e; linarith
      · rw [ip3]; ring
      · rw [ip3]; field_simp; ring
  · rw [Set.mem_singleton_iff.1 hj, fB, smv]
    refine slope (1 / w) (1 / w) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · have := mul_ne_zero κ0 w0; intro e; apply this; linarith
    · rw [ip3]; field_simp; ring
    · rw [ip3]; field_simp; ring

/-- **Drop C, D** and prescribe the axis of `C`; the first slopes are multiplied by `G = 1 + cd`. -/
theorem Pa.cd (h : Pa t v w d e a c) (ev : d - v * e ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (b3 : -n₂ ≤ v) (b4 : v ≤ l₂) (a1 : -n₁ ≤ (1 + c * d) / t) (a2 : (1 + c * d) / t ≤ l₁) (a3 : -n₂ ≤ (1 + d ^ 2 + t * v) / (t - v)) (a4 : (1 + d ^ 2 + t * v) / (t - v) ≤ l₂)
    (e1 : -n₁ ≤ (1 + c * d) * e / (d - v * e)) (e2 : (1 + c * d) * e / (d - v * e) ≤ l₁) (e3 : -n₂ ≤ (v * d + (1 + d ^ 2) * e) / (d - v * e)) (e4 : (v * d + (1 + d ^ 2) * e) / (d - v * e) ≤ l₂)
    (f1 : -n₁ ≤ (1 + v * w) / (w - v)) (f2 : (1 + v * w) / (w - v) ≤ l₁) (f3 : -n₂ ≤ (1 + v * w) / (w - v)) (f4 : (1 + v * w) / (w - v) ≤ l₂)
    (c11 : n₁ * l₁ < 1 + c * d) (c22 : n₂ * l₂ < 1 + d ^ 2) (c12 : n₁ * l₂ < 1 + d ^ 2) (c21 : n₂ * l₁ < 1 + d ^ 2) : False := by
  obtain ⟨a0, c0, tw, -⟩ := h.basic
  obtain ⟨d0, e0, ha, hc, hw, ⟨t0, v0, w0⟩, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, -, ⟨κ, κ0, fC⟩⟩ := h
  have G0 : 0 < 1 + c * d := by positivity
  have V0 : 0 < 1 + d ^ 2 := by positivity
  have n0 : 0 < 1 + v ^ 2 := by positivity
  have hG : (1 + c * d) * (1 + v ^ 2) = 1 + d ^ 2 + v ^ 2 := by linear_combination d * hc
  have tv : t - v ≠ 0 := fun e => by
    have : (t - w) * (w - v) = -(t - w) ^ 2 := by rw [show v = t by linarith]; ring
    rw [this] at tw; have := sq_nonneg (t - w); linarith
  have wv : w - v ≠ 0 := fun e => by rw [e, mul_zero] at tw; exact lt_irrefl _ tw
  have NN : d * d + -1 * -1 + -v * -v = (1 + c * d) * (1 + v ^ 2) := by rw [hG]; ring
  have w11 : (0 : ℝ) * 0 + -v * -v + 1 * 1 = 1 + v ^ 2 := by ring
  have w12 : 0 * (d * v) + -v * -v + 1 * (1 + d ^ 2) = (1 + c * d) * (1 + v ^ 2) := by rw [hG]; ring
  have w22 : d * v * (d * v) + -v * -v + (1 + d ^ 2) * (1 + d ^ 2) = (1 + d ^ 2) * ((1 + c * d) * (1 + v ^ 2)) := by rw [hG]; ring
  refine drop_bounds k (m := 2) (n := 3) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[d, -1, -v]) (w₁ := !₂[0, -v, 1]) (w₂ := !₂[d * v, -v, 1 + d ^ 2])
    (nz (Or.inl d0.ne')) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inr V0.ne')))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y2, ip3]; linear_combination (-1 : ℝ) * hc) (by rw [y3, ip3]; ring) (by rw [y2, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [ip3, w12]; positivity) (l₁ / (1 + c * d)) (n₁ / (1 + c * d)) l₂ n₂ (by positivity) hl₂ ?_ ?_ ?_ ?_ ?_
  rotate_left
  · rw [ip3, ip3, NN, w11]
    have e : n₁ / (1 + c * d) * (l₁ / (1 + c * d)) * ((1 + c * d) * (1 + v ^ 2)) = n₁ * l₁ / (1 + c * d) * (1 + v ^ 2) := by field_simp
    rw [e]; have : n₁ * l₁ / (1 + c * d) < 1 := by rw [div_lt_one G0]; exact c11
    have := mul_lt_mul_of_pos_right this n0; linarith
  · rw [ip3, ip3, NN, w22]; exact mul_lt_mul_of_pos_right c22 (by positivity)
  · rw [ip3, ip3, ip3, ip3, NN, w11, w12, w22]
    have e : n₁ / (1 + c * d) * l₂ * ((1 + c * d) * (1 + v ^ 2)) * ((1 + c * d) * (1 + v ^ 2)) = n₁ * l₂ * ((1 + v ^ 2) * ((1 + c * d) * (1 + v ^ 2))) := by field_simp
    rw [e]; have := mul_lt_mul_of_pos_right c12 (by positivity : 0 < (1 + v ^ 2) * ((1 + c * d) * (1 + v ^ 2))); linarith
  · rw [ip3, ip3, ip3, ip3, NN, w11, w12, w22]
    have e : n₂ * (l₁ / (1 + c * d)) * ((1 + c * d) * (1 + v ^ 2)) * ((1 + c * d) * (1 + v ^ 2)) = n₂ * l₁ * ((1 + v ^ 2) * ((1 + c * d) * (1 + v ^ 2))) := by field_simp
    rw [e]; have := mul_lt_mul_of_pos_right c21 (by positivity : 0 < (1 + v ^ 2) * ((1 + c * d) * (1 + v ^ 2))); linarith
  have up : ∀ r s : ℝ, -n₁ ≤ r → r ≤ l₁ → s = r / (1 + c * d) → -(n₁ / (1 + c * d)) ≤ s ∧ s ≤ l₁ / (1 + c * d) := fun r s h1 h2 h3 => by
    rw [h3, ← neg_div]; exact ⟨div_le_div_of_nonneg_right h1 G0.le, div_le_div_of_nonneg_right h2 G0.le⟩
  rintro x (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (q 0)); rw [y0]
      obtain ⟨i1, i2⟩ := up _ (1 / t) a1 a2 (by field_simp)
      have e : 1 * d + a * -1 + a * t * -v = a * t * (t - v) := by linear_combination (-1 : ℝ) * ha
      refine slope (1 / t) ((1 + d ^ 2 + t * v) / (t - v)) ?_ ?_ ?_ i1 i2 a3 a4 <;> rw [ip3]
      · rw [e]; exact mul_ne_zero (mul_ne_zero a0.ne' t0) tv
      · rw [ip3, e]; field_simp; ring
      · rw [ip3, e]; field_simp; linear_combination (-v) * ha
    · change Bd _ _ _ _ _ _ _ (y (q 1)); rw [y1]
      have j1 : 0 ≤ n₁ / (1 + c * d) := by positivity
      refine slope 0 v ?_ ?_ ?_ (by linarith) (by positivity) b3 b4 <;> rw [ip3]
      · intro e; linarith
      · rw [ip3]; ring
      · rw [ip3]; ring
    · exact (p0 rfl).elim
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 4)); rw [y4]
      obtain ⟨i1, i2⟩ := up _ (e / (d - v * e)) e1 e2 (by field_simp)
      have e' : 1 * d + 0 * -1 + e * -v = d - v * e := by ring
      refine slope (e / (d - v * e)) ((v * d + (1 + d ^ 2) * e) / (d - v * e)) ?_ ?_ ?_ i1 i2 e3 e4 <;> rw [ip3]
      · rw [e']; exact ev
      · rw [ip3, e']; field_simp; ring
      · rw [ip3, e']; field_simp; ring
  · rw [Set.mem_singleton_iff.1 hj, fC, smv]
    obtain ⟨i1, i2⟩ := up _ ((1 + v * w) / (w - v) / (1 + c * d)) f1 f2 rfl
    have e : κ * (c * (v - w)) * d + κ * w * -1 + κ * -1 * -v = -(κ * (w - v) * (1 + c * d)) := by ring
    refine slope ((1 + v * w) / (w - v) / (1 + c * d)) ((1 + v * w) / (w - v)) ?_ ?_ ?_ i1 i2 f3 f4 <;> rw [ip3]
    · rw [e]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero κ0 wv) G0.ne')
    · rw [ip3, e]; field_simp; ring
    · rw [ip3, e]; field_simp; linear_combination d * hc

end SamePairTwice
