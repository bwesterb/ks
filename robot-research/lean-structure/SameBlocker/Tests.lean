import BothInteriors.Exclude

/-! # Type 16 (064zw): coordinates and tests on two stars -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SameBlocker

/-- The coordinates of 064zw, section 1. -/
def Sb (t v w z d e a c : ℝ) : Prop := 0 < d ∧ 0 < e ∧ a * (1 + t ^ 2) = d ∧ c * (1 + v ^ 2) = e ∧ d = z * e ∧ a * c * ((t - w) * (v * w - 1)) = 1 + w ^ 2 ∧ (t ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0) ∧
  ∃ (Y : Type) (y : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (q : Fin 5 → Y) (ax : Fin 3 → Y), Five y F t₀ single q ax ∧
  y (q 0) = !₂[1, a, a * t] ∧ y (q 1) = !₂[1, 0, 0] ∧ y (q 2) = !₂[1, c * v, c] ∧ y (q 3) = !₂[1, d, 0] ∧ y (q 4) = !₂[1, 0, e] ∧
  (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[a * (t - w), w, -1]) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[0, 1, w]) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[c * (1 - v * w), w, -1]

variable {t v w z d e a c : ℝ}

/-- The quantities used everywhere; `X = μ (1 + w²)`, `M = d e`. -/
theorem Sb.basic (h : Sb t v w z d e a c) : 0 < a ∧ 0 < c ∧ 0 < z ∧ 0 < (t - w) * (v * w - 1) ∧ d * e * ((t - w) * (v * w - 1)) = (1 + w ^ 2) * ((1 + t ^ 2) * (1 + v ^ 2)) ∧
    d ^ 2 = d * e * z ∧ a * d * (1 + t ^ 2) = d * e * z ∧ e ^ 2 * z = d * e ∧ c * e * (1 + v ^ 2) * z = d * e ∧ a * d * ((t - w) * (v * w - 1)) = z * (1 + v ^ 2) * (1 + w ^ 2) := by
  obtain ⟨d0, e0, ha, hc, hz, hw, -⟩ := h
  have n0 : 0 < 1 + t ^ 2 := by positivity
  have a0 : 0 < a := by by_contra n; have := mul_nonneg (neg_nonneg.2 (not_lt.1 n)) n0.le; linarith
  have c0 : 0 < c := by by_contra n; have := mul_nonneg (neg_nonneg.2 (not_lt.1 n)) (by positivity : 0 ≤ 1 + v ^ 2); linarith
  have z0 : 0 < z := by by_contra n; have := mul_nonneg (neg_nonneg.2 (not_lt.1 n)) e0.le; linarith
  have M1 : d * e * ((t - w) * (v * w - 1)) = (1 + w ^ 2) * ((1 + t ^ 2) * (1 + v ^ 2)) := by rw [← hw, ← ha, ← hc]; ring
  have M2 : a * d * (1 + t ^ 2) = d * e * z := by linear_combination d * ha + d * hz
  refine ⟨a0, c0, z0, ?_, M1, by linear_combination d * hz, M2, by linear_combination (-e) * hz, by linear_combination e * z * hc - e * hz, ?_⟩
  · by_contra n; have := mul_nonneg (mul_pos a0 c0).le (neg_nonneg.2 (not_lt.1 n)); have := sq_nonneg w; linarith
  · refine mul_right_cancel₀ n0.ne' ?_; linear_combination ((t - w) * (v * w - 1)) * M2 + z * M1

/-- Exchange of `A, C` and of `D, E`. -/
theorem Sb.swap (h : Sb t v w z d e a c) : Sb v t (1 / w) (1 / z) e d c a := by
  have hz0 := h.basic.2.2.1
  obtain ⟨d0, e0, ha, hc, hz, hw, ⟨n1, n2, n3⟩, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, f0⟩, ⟨κ', κ0', f1⟩, κ'', κ0'', f2⟩ := h
  let y' : Y → E := fun v => !₂[y v 0, y v 2, y v 1]
  have s : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [y']; ring⟩
  have k' := (k.same s).perm (pat' := single) (σ := ![2, 1, 0, 4, 3]) (τ := ![2, 1, 0]) (by decide) (by decide) (by decide) (by decide)
  refine ⟨e0, d0, hc, ha, by rw [hz]; field_simp, ?_, ⟨n2, n1, one_div_ne_zero n3⟩, Y, y', F, t₀, _, _, k', ?_, ?_, ?_, ?_, ?_, ⟨-(κ'' * w), neg_ne_zero.2 (mul_ne_zero κ0'' n3), ?_⟩, ⟨κ' * w, mul_ne_zero κ0' n3, ?_⟩, ⟨-(κ * w), neg_ne_zero.2 (mul_ne_zero κ0 n3), ?_⟩⟩
  · field_simp; linear_combination hw
  · change y' (q 2) = _; simp [y', y2]
  · change y' (q 1) = _; simp [y', y1]
  · change y' (q 0) = _; simp [y', y0]
  · change y' (q 4) = _; simp [y', y4]
  · change y' (q 3) = _; simp [y', y3]
  · change y' (ax 2) = _; simp only [y', f2, smv]; exact v3 (by simp; field_simp; ring) (by simp; field_simp) (by simp)
  · change y' (ax 1) = _; simp only [y', f1, smv]; exact v3 (by simp) (by simp) (by simp; field_simp)
  · change y' (ax 0) = _; simp only [y', f0, smv]; exact v3 (by simp; field_simp; ring) (by simp; field_simp) (by simp)

/-- **Drop B, D** and prescribe the axis of `B`. -/
theorem Sb.bd (h : Sb t v w z d e a c) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₁ ≤ 1 / t) (a2 : 1 / t ≤ l₁) (a3 : -n₂ ≤ -t) (a4 : -t ≤ l₂) (b1 : -n₁ ≤ v) (b2 : v ≤ l₁) (b3 : -n₂ ≤ v - z * (1 + v ^ 2)) (b4 : v - z * (1 + v ^ 2) ≤ l₂) (d1 : -n₂ ≤ -z) (d2 : -z ≤ l₂)
    (f1 : -n₁ ≤ 1 / w) (f2 : 1 / w ≤ l₁) (f3 : -n₂ ≤ 1 / w) (f4 : 1 / w ≤ l₂) (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + d ^ 2) (c12 : n₁ * l₂ < 1 + d ^ 2) (c21 : n₂ * l₁ < 1 + d ^ 2) : False := by
  obtain ⟨a0, c0, -⟩ := h.basic
  obtain ⟨d0, e0, ha, hc, hz, hw, ⟨t0, v0, w0⟩, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, ⟨κ, κ0, fB⟩, -⟩ := h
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
      refine slope v (v - z * (1 + v ^ 2)) ?_ ?_ ?_ b1 b2 b3 b4 <;> rw [ip3]
      · intro e; apply c0.ne'; linarith
      · rw [ip3]; ring
      · rw [ip3]; linear_combination z * hc - hz
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 4)); rw [y4]
      refine slope 0 (-z) ?_ ?_ ?_ (by linarith) hl₁ d1 d2 <;> rw [ip3]
      · intro e; linarith
      · rw [ip3]; ring
      · rw [ip3]; linear_combination (-1 : ℝ) * hz
  · rw [Set.mem_singleton_iff.1 hj, fB, smv]
    refine slope (1 / w) (1 / w) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · have := mul_ne_zero κ0 w0; intro e; apply this; linarith
    · rw [ip3]; field_simp; ring
    · rw [ip3]; field_simp; ring

/-- **Drop A, D** and prescribe the axis of `A`; the first slopes are multiplied by `U = 1 + ad`.  `P`, `Q` are those of 064zw. -/
theorem Sb.ad (h : Sb t v w z d e a c) {P Q : ℝ} (hP : P = z * (1 + v ^ 2) - t - v) (hQ : Q = z - t) (P0 : P ≠ 0) (Q0 : Q ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (b3 : -n₂ ≤ t) (b4 : t ≤ l₂) (a1 : -n₁ ≤ (1 + a * d) * (1 - t * v) / P) (a2 : (1 + a * d) * (1 - t * v) / P ≤ l₁) (a3 : -n₂ ≤ t + (1 + d ^ 2 + t ^ 2) / P) (a4 : t + (1 + d ^ 2 + t ^ 2) / P ≤ l₂)
    (e1 : -n₁ ≤ (1 + a * d) / Q) (e2 : (1 + a * d) / Q ≤ l₁) (e3 : -n₂ ≤ t + (1 + d ^ 2 + t ^ 2) / Q) (e4 : t + (1 + d ^ 2 + t ^ 2) / Q ≤ l₂)
    (f1 : -n₁ ≤ (1 + t * w) / (w - t)) (f2 : (1 + t * w) / (w - t) ≤ l₁) (f3 : -n₂ ≤ (1 + t * w) / (w - t)) (f4 : (1 + t * w) / (w - t) ≤ l₂)
    (c11 : n₁ * l₁ < 1 + a * d) (c22 : n₂ * l₂ < 1 + d ^ 2) (c12 : n₁ * l₂ < 1 + d ^ 2) (c21 : n₂ * l₁ < 1 + d ^ 2) : False := by
  obtain ⟨a0, c0, z0, tw, -⟩ := h.basic
  obtain ⟨d0, e0, ha, hc, hz, hw, ⟨t0, v0, w0⟩, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, -⟩ := h
  have G0 : 0 < 1 + a * d := by positivity
  have V0 : 0 < 1 + d ^ 2 := by positivity
  have n0 : 0 < 1 + t ^ 2 := by positivity
  have hG : (1 + a * d) * (1 + t ^ 2) = 1 + d ^ 2 + t ^ 2 := by linear_combination d * ha
  have wv : w - t ≠ 0 := fun e => by rw [show t - w = -(w - t) by ring, e, neg_zero, zero_mul] at tw; exact lt_irrefl _ tw
  have NN : d * d + -1 * -1 + -t * -t = (1 + a * d) * (1 + t ^ 2) := by rw [hG]; ring
  have w11 : (0 : ℝ) * 0 + -t * -t + 1 * 1 = 1 + t ^ 2 := by ring
  have w12 : 0 * (d * t) + -t * -t + 1 * (1 + d ^ 2) = (1 + a * d) * (1 + t ^ 2) := by rw [hG]; ring
  have w22 : d * t * (d * t) + -t * -t + (1 + d ^ 2) * (1 + d ^ 2) = (1 + d ^ 2) * ((1 + a * d) * (1 + t ^ 2)) := by rw [hG]; ring
  refine drop_bounds k (m := 0) (n := 3) (by decide) (G := {0}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨0, rfl⟩) (N := !₂[d, -1, -t]) (w₁ := !₂[0, -t, 1]) (w₂ := !₂[d * t, -t, 1 + d ^ 2])
    (nz (Or.inl d0.ne')) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inr V0.ne')))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y0, ip3]; linear_combination (-1 : ℝ) * ha) (by rw [y3, ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [ip3, w12]; positivity) (l₁ / (1 + a * d)) (n₁ / (1 + a * d)) l₂ n₂ (by positivity) hl₂ ?_ ?_ ?_ ?_ ?_
  rotate_left
  · rw [ip3, ip3, NN, w11]
    have e : n₁ / (1 + a * d) * (l₁ / (1 + a * d)) * ((1 + a * d) * (1 + t ^ 2)) = n₁ * l₁ / (1 + a * d) * (1 + t ^ 2) := by field_simp
    rw [e]; have : n₁ * l₁ / (1 + a * d) < 1 := by rw [div_lt_one G0]; exact c11
    have := mul_lt_mul_of_pos_right this n0; linarith
  · rw [ip3, ip3, NN, w22]; exact mul_lt_mul_of_pos_right c22 (by positivity)
  · rw [ip3, ip3, ip3, ip3, NN, w11, w12, w22]
    have e : n₁ / (1 + a * d) * l₂ * ((1 + a * d) * (1 + t ^ 2)) * ((1 + a * d) * (1 + t ^ 2)) = n₁ * l₂ * ((1 + t ^ 2) * ((1 + a * d) * (1 + t ^ 2))) := by field_simp
    rw [e]; have := mul_lt_mul_of_pos_right c12 (by positivity : 0 < (1 + t ^ 2) * ((1 + a * d) * (1 + t ^ 2))); linarith
  · rw [ip3, ip3, ip3, ip3, NN, w11, w12, w22]
    have e : n₂ * (l₁ / (1 + a * d)) * ((1 + a * d) * (1 + t ^ 2)) * ((1 + a * d) * (1 + t ^ 2)) = n₂ * l₁ * ((1 + t ^ 2) * ((1 + a * d) * (1 + t ^ 2))) := by field_simp
    rw [e]; have := mul_lt_mul_of_pos_right c21 (by positivity : 0 < (1 + t ^ 2) * ((1 + a * d) * (1 + t ^ 2))); linarith
  have up : ∀ r s : ℝ, -n₁ ≤ r → r ≤ l₁ → s = r / (1 + a * d) → -(n₁ / (1 + a * d)) ≤ s ∧ s ≤ l₁ / (1 + a * d) := fun r s h1 h2 h3 => by
    rw [h3, ← neg_div]; exact ⟨div_le_div_of_nonneg_right h1 G0.le, div_le_div_of_nonneg_right h2 G0.le⟩
  rintro x (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 1)); rw [y1]
      have j1 : 0 ≤ n₁ / (1 + a * d) := by positivity
      refine slope 0 t ?_ ?_ ?_ (by linarith) (by positivity) b3 b4 <;> rw [ip3]
      · intro e; linarith
      · rw [ip3]; ring
      · rw [ip3]; ring
    · change Bd _ _ _ _ _ _ _ (y (q 2)); rw [y2]
      obtain ⟨i1, i2⟩ := up _ ((1 - t * v) / P) a1 a2 (by field_simp)
      have e' : 1 * d + c * v * -1 + c * -t = c * P := by rw [hP]; linear_combination hz - z * hc
      refine slope ((1 - t * v) / P) (t + (1 + d ^ 2 + t ^ 2) / P) ?_ ?_ ?_ i1 i2 a3 a4 <;> rw [ip3]
      · rw [e']; exact mul_ne_zero c0.ne' P0
      · rw [ip3, e']; field_simp; ring
      · rw [ip3, e']; field_simp; rw [hP]; linear_combination t * hz - t * z * hc
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 4)); rw [y4]
      obtain ⟨i1, i2⟩ := up _ (1 / Q) e1 e2 (by field_simp)
      have e' : 1 * d + 0 * -1 + e * -t = e * Q := by rw [hQ]; linear_combination hz
      refine slope (1 / Q) (t + (1 + d ^ 2 + t ^ 2) / Q) ?_ ?_ ?_ i1 i2 e3 e4 <;> rw [ip3]
      · rw [e']; exact mul_ne_zero e0.ne' Q0
      · rw [ip3, e']; field_simp; ring
      · rw [ip3, e']; field_simp; rw [hQ]; linear_combination t * hz
  · rw [Set.mem_singleton_iff.1 hj, fA, smv]
    obtain ⟨i1, i2⟩ := up _ ((1 + t * w) / (w - t) / (1 + a * d)) f1 f2 rfl
    have e : κ * (a * (t - w)) * d + κ * w * -1 + κ * -1 * -t = -(κ * (w - t) * (1 + a * d)) := by ring
    refine slope ((1 + t * w) / (w - t) / (1 + a * d)) ((1 + t * w) / (w - t)) ?_ ?_ ?_ i1 i2 f3 f4 <;> rw [ip3]
    · rw [e]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero κ0 wv) G0.ne')
    · rw [ip3, e]; field_simp; ring
    · rw [ip3, e]; field_simp; linear_combination d * ha

end SameBlocker
