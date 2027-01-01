import CycleOfBlockers.Exclude

/-! # Type 14 (064zy): coordinates and tests on two stars -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice CycleOfBlockers

namespace PathTwoInteriors

/-- The coordinates of 064zy; `t = l / b`. -/
def Pa (b u a T n t : ℝ) : Prop := 0 < b ∧ a ≠ 0 ∧ T * (1 + a ^ 2) = a - u ∧ t * (1 + u * (u - b ^ 2 * T)) = n * (1 + u * (u + T)) + T ∧ (u ≠ 0 ∧ T ≠ 0 ∧ n ≠ 0 ∧ t ≠ 0) ∧
  ∃ (Y : Type) (y : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (z' : Fin 5 → Y) (ax : Fin 3 → Y), Five y F t₀ single z' ax ∧
  y (z' 0) = !₂[b * T, u, 1] ∧ y (z' 1) = !₂[1, 0, 0] ∧ y (z' 2) = !₂[1, b, 0] ∧ y (z' 3) = !₂[b * (t - n), b ^ 2 * t + n, 1] ∧ y (z' 4) = !₂[1, 0, b * n] ∧
  (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[1 + a ^ 2, b, -(a * b)]) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[0, a, 1]) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[b, -1, a]

variable {b u a T n t : ℝ}

/-- Reflection in the plane of `B, C`. -/
theorem Pa.mirror (h : Pa b u a T n t) : Pa b (-u) (-a) (-T) (-n) (-t) := by
  obtain ⟨hb, a0, ht, hn, ⟨n1, n2, n3, n4⟩, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, ⟨κ', κ0', fB⟩, κ'', κ0'', fC⟩ := h
  let y' : Y → E := fun v => !₂[y v 0, y v 1, -y v 2]
  have e : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [y']⟩
  obtain ⟨w, k', w5, w3⟩ := FirstTypes.rescale (k.same e) (fun n => if n = 0 ∨ n = 3 then -1 else 1) (fun n => by split_ifs <;> norm_num)
  refine ⟨hb, neg_ne_zero.2 a0, by linear_combination (-1 : ℝ) * ht, by linear_combination (-1 : ℝ) * hn, ⟨neg_ne_zero.2 n1, neg_ne_zero.2 n2, neg_ne_zero.2 n3, neg_ne_zero.2 n4⟩, Y, w, F, t₀, q, ax, k', ?_, ?_, ?_, ?_, ?_, ⟨κ, κ0, ?_⟩, ⟨-κ', neg_ne_zero.2 κ0', ?_⟩, ⟨κ'', κ0'', ?_⟩⟩
  · rw [w5]; simp only [show ((0 : Fin 5) = 0 ∨ (0 : Fin 5) = 3) by decide, ite_true, y', y0, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w5]; simp [y', y1]
  · rw [w5]; simp [y', y2]
  · rw [w5]; simp only [show ((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 3) by decide, ite_true, y', y3, smv]; exact v3 (by simp; ring) (by simp; ring) (by simp)
  · rw [w5]; simp [y', y4]
  · rw [w3]; simp only [y', fA, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w3]; simp only [y', fB, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w3]; simp only [y', fC, smv]; exact v3 (by simp) (by simp) (by simp)

/-- **Drop A, D** and prescribe the axis of `A`. -/
theorem Pa.ad (h : Pa b u a T n t) {q Z L Δ J H c : ℝ} (hL : L = 1 + u ^ 2) (hq : q = L - b ^ 2 * (n * T)) (hZ : Z = L + b ^ 2 * T ^ 2) (hΔ : Δ = 1 + u * (u - b ^ 2 * T)) (hJ : J = 1 + (1 + b ^ 2) * n * u) (hc : c * J = (1 + b ^ 2) * n - (u - b ^ 2 * T))
    (hH : H * (1 + a ^ 2) = 1 + u * a) (q0 : q ≠ 0) (Δ0 : Δ ≠ 0) (J0 : J ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (b3 : -n₂ ≤ -(T * c)) (b4 : -(T * c) ≤ l₂) (c1 : -n₁ ≤ Z / Δ) (c2 : Z / Δ ≤ l₁) (c3 : -n₂ ≤ (Z - c * L * (u + T)) / Δ) (c4 : (Z - c * L * (u + T)) / Δ ≤ l₂)
    (e1 : -n₁ ≤ -(n * u * Z) / q) (e2 : -(n * u * Z) / q ≤ l₁) (e3 : -n₂ ≤ -(n * u * Z + c * L * (T + n)) / q) (e4 : -(n * u * Z + c * L * (T + n)) / q ≤ l₂) (f1 : -n₁ ≤ H) (f2 : H ≤ l₁) (f3 : -n₂ ≤ H) (f4 : H ≤ l₂)
    (c11 : n₁ * l₁ * b ^ 2 < Z) (c22 : n₂ * l₂ * b ^ 2 < Z + L * c ^ 2) (c12 : n₁ * l₂ * b ^ 2 < Z + L * c ^ 2) (c21 : n₂ * l₁ * b ^ 2 < Z + L * c ^ 2) : False := by
  obtain ⟨hb, a0, ht, hn, -, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, -, -⟩ := h
  have L0 : 0 < L := by rw [hL]; positivity
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have hN : ⟪(!₂[L, -(b * T * u), -(b * T)] : E), !₂[L, -(b * T * u), -(b * T)]⟫_ℝ = Z * L := by rw [ip3, hZ, hL]; ring
  have h11 : ⟪(!₂[0, Z / b, -(u * Z / b)] : E), !₂[0, Z / b, -(u * Z / b)]⟫_ℝ = Z ^ 2 * L / b ^ 2 := by rw [ip3, hL]; field_simp; ring
  have h22 : ⟪(!₂[-(c * L * T), Z / b - c * L * u / b, -(u * Z / b) - c * L / b] : E), !₂[-(c * L * T), Z / b - c * L * u / b, -(u * Z / b) - c * L / b]⟫_ℝ = Z * L / b ^ 2 * (Z + L * c ^ 2) := by
    have : -(c * L * T) * -(c * L * T) + (Z / b - c * L * u / b) * (Z / b - c * L * u / b) + (-(u * Z / b) - c * L / b) * (-(u * Z / b) - c * L / b) = (Z / b) ^ 2 * (1 + u ^ 2) + (L * c / b) ^ 2 * (1 + u ^ 2 + b ^ 2 * T ^ 2) := by field_simp; ring
    rw [ip3, this, ← hL, ← hZ]; field_simp
  have h12 : ⟪(!₂[0, Z / b, -(u * Z / b)] : E), !₂[-(c * L * T), Z / b - c * L * u / b, -(u * Z / b) - c * L / b]⟫_ℝ = Z ^ 2 * L / b ^ 2 := by rw [ip3, hL]; field_simp; ring
  have X0 : 0 < Z * L := mul_pos Z0 L0
  -- `D` is a multiple of `A + c (0, 1, -u)`
  have tΔ : (t - n) * Δ = T * J := by rw [hΔ, hJ]; linear_combination hn
  have hΔ' : (b ^ 2 * t + n) * Δ = (1 + b ^ 2) * L * n + b ^ 2 * T := by rw [hΔ, hL]; linear_combination b ^ 2 * hn
  refine drop_bounds k (m := 0) (n := 3) (by decide) (G := {0}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨0, rfl⟩) (N := !₂[L, -(b * T * u), -(b * T)]) (w₁ := !₂[0, Z / b, -(u * Z / b)])
    (w₂ := !₂[-(c * L * T), Z / b - c * L * u / b, -(u * Z / b) - c * L / b])
    (nz (Or.inl L0.ne')) (ne_of_sq (by rw [h11]; positivity)) (ne_of_sq (by rw [h22]; positivity))
    ?_ ?_ ?_ ?_ ?_ ?_ (by rw [h12]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_ ?_ ?_ ?_ ?_
  · rw [ip3]; field_simp; ring
  · rw [ip3, hL]; field_simp; ring
  · rw [y0, ip3, hL]; ring
  · rw [y3, ip3, hL]; refine mul_right_cancel₀ Δ0 ?_; rw [hJ] at tΔ; rw [hL] at hΔ'; linear_combination (b * (1 + u ^ 2)) * tΔ - b * T * u * hΔ' - b * T * hΔ
  · rw [y0, ip3]; field_simp; ring
  · rw [y3, ip3]; refine mul_right_cancel₀ Δ0 ?_; rw [zero_mul]
    have e : (b * (t - n) * -(c * L * T) + (b ^ 2 * t + n) * (Z / b - c * L * u / b) + 1 * (-(u * Z / b) - c * L / b)) * Δ = -(b * c * L * T) * ((t - n) * Δ) + (Z / b - c * L * u / b) * ((b ^ 2 * t + n) * Δ) + (-(u * Z / b) - c * L / b) * Δ := by ring
    rw [e, tΔ, hΔ']
    have e2 : -(b * c * L * T) * (T * J) + (Z / b - c * L * u / b) * ((1 + b ^ 2) * L * n + b ^ 2 * T) + (-(u * Z / b) - c * L / b) * Δ = L * Z / b * (((1 + b ^ 2) * n - (u - b ^ 2 * T)) - c * J) := by
      field_simp; rw [hZ, hΔ, hJ, hL]; ring
    rw [e2, hc, sub_self, mul_zero]
  · rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
    · fin_cases p
      · exact (p0 rfl).elim
      · change Bd _ _ _ _ _ _ _ (y (q' 1)); rw [y1]
        refine slope 0 (-(T * c)) ?_ ?_ ?_ (by linarith) hl₁ b3 b4 <;> rw [ip3]
        · intro e; apply L0.ne'; linarith
        · rw [ip3]; ring
        · rw [ip3]; ring
      · change Bd _ _ _ _ _ _ _ (y (q' 2)); rw [y2]
        have e : 1 * L + b * -(b * T * u) + 0 * -(b * T) = Δ := by rw [hL, hΔ]; ring
        refine slope (Z / Δ) ((Z - c * L * (u + T)) / Δ) ?_ ?_ ?_ c1 c2 c3 c4 <;> rw [ip3]
        · rw [e]; exact Δ0
        · rw [ip3, e]; field_simp; ring
        · rw [ip3, e]; field_simp; ring
      · exact (p1 rfl).elim
      · change Bd _ _ _ _ _ _ _ (y (q' 4)); rw [y4]
        have e : 1 * L + 0 * -(b * T * u) + b * n * -(b * T) = q := by rw [hq]; ring
        refine slope (-(n * u * Z) / q) (-(n * u * Z + c * L * (T + n)) / q) ?_ ?_ ?_ e1 e2 e3 e4 <;> rw [ip3]
        · rw [e]; exact q0
        · rw [ip3, e]; field_simp; ring
        · rw [ip3, e]; field_simp; ring
    · rw [Set.mem_singleton_iff.1 hj, fA, smv]
      have e : κ * (1 + a ^ 2) * L + κ * b * -(b * T * u) + κ * -(a * b) * -(b * T) = κ * (Z * (1 + a ^ 2)) := by rw [hZ]; linear_combination (κ * b ^ 2 * T) * (-ht)
      have a1 : 0 < 1 + a ^ 2 := by positivity
      refine slope H H ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
      · rw [e]; exact mul_ne_zero κ0 (mul_ne_zero Z0.ne' a1.ne')
      · rw [ip3, e]; field_simp; linear_combination (-Z) * hH
      · rw [ip3, e]; field_simp; linear_combination (-Z) * hH - c * L * ht
  · rw [hN, h11]; have := mul_lt_mul_of_pos_right c11 (by positivity : 0 < Z * L / b ^ 2); field_simp at this ⊢; linarith
  · rw [hN, h22]; have := mul_lt_mul_of_pos_right c22 (by positivity : 0 < Z * L / b ^ 2)
    have e : n₂ * l₂ * b ^ 2 * (Z * L / b ^ 2) = n₂ * l₂ * (Z * L) := by field_simp
    rw [e] at this; linarith
  · rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c12 (by positivity : 0 < Z * L / b ^ 2 * (Z ^ 2 * L / b ^ 2))
    have e : n₁ * l₂ * b ^ 2 * (Z * L / b ^ 2 * (Z ^ 2 * L / b ^ 2)) = n₁ * l₂ * (Z * L) * (Z ^ 2 * L / b ^ 2) := by field_simp
    rw [e] at this; linarith
  · rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c21 (by positivity : 0 < Z * L / b ^ 2 * (Z ^ 2 * L / b ^ 2))
    have e : n₂ * l₁ * b ^ 2 * (Z * L / b ^ 2 * (Z ^ 2 * L / b ^ 2)) = n₂ * l₁ * (Z * L) * (Z ^ 2 * L / b ^ 2) := by field_simp
    rw [e] at this; linarith

/-- **Drop B, E** and prescribe the axis of `B`. -/
theorem Pa.be (h : Pa b u a T n t) {V : ℝ} (hV : V = 1 + b ^ 2 * n ^ 2) (h0 : b ^ 2 * t + n ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₁ ≤ 1 / u) (a2 : 1 / u ≤ l₁) (a3 : -n₂ ≤ (1 - b ^ 2 * (n * T)) / u) (a4 : (1 - b ^ 2 * (n * T)) / u ≤ l₂) (c3 : -n₂ ≤ -n) (c4 : -n ≤ l₂)
    (d1 : -n₁ ≤ 1 / (b ^ 2 * t + n)) (d2 : 1 / (b ^ 2 * t + n) ≤ l₁) (d3 : -n₂ ≤ (1 - b ^ 2 * (n * (t - n))) / (b ^ 2 * t + n)) (d4 : (1 - b ^ 2 * (n * (t - n))) / (b ^ 2 * t + n) ≤ l₂)
    (f1 : -n₁ ≤ 1 / a) (f2 : 1 / a ≤ l₁) (f3 : -n₂ ≤ 1 / a) (f4 : 1 / a ≤ l₂)
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < V) (c12 : n₁ * l₂ < V) (c21 : n₂ * l₁ < V) : False := by
  obtain ⟨hb, a0, ht, hn, ⟨u0, T0, n0, -⟩, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -, ⟨κ, κ0, fB⟩, -⟩ := h
  have W : 1 + b * n * (b * n) = V := by rw [hV]; ring
  refine drop_bounds k (m := 1) (n := 4) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[0, 1, 0]) (w₁ := !₂[0, 0, 1]) (w₂ := !₂[-(b * n), 0, 1])
    (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero)))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y4, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y4, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith)
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (q' 0)); rw [y0]
      refine slope (1 / u) ((1 - b ^ 2 * (n * T)) / u) ?_ ?_ ?_ a1 a2 a3 a4 <;> rw [ip3]
      · intro e; apply u0; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; field_simp; ring
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q' 2)); rw [y2]
      refine slope 0 (-n) ?_ ?_ ?_ (by linarith) hl₁ c3 c4 <;> rw [ip3]
      · intro e; apply hb.ne'; linarith
      · rw [ip3]; ring
      · rw [ip3]; ring
    · change Bd _ _ _ _ _ _ _ (y (q' 3)); rw [y3]
      obtain ⟨m, hm⟩ : ∃ m, m = b ^ 2 * t + n := ⟨_, rfl⟩
      rw [← hm] at h0 d1 d2 d3 d4 ⊢
      refine slope (1 / m) ((1 - b ^ 2 * (n * (t - n))) / m) ?_ ?_ ?_ d1 d2 d3 d4 <;> rw [ip3]
      · intro e; apply h0; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; field_simp; ring
    · exact (p1 rfl).elim
  · rw [Set.mem_singleton_iff.1 hj, fB, smv]
    refine slope (1 / a) (1 / a) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · have := mul_ne_zero κ0 a0; intro e; apply this; linarith
    · rw [ip3]; field_simp; ring
    · rw [ip3]; field_simp; ring

/-- **Drop C, E** and prescribe the axis of `C`. -/
theorem Pa.ce (h : Pa b u a T n t) {M V W e r : ℝ} (hM : M = 1 + b ^ 2) (hV : V = 1 + b ^ 2 * n ^ 2) (hW : W = 1 + M * n ^ 2) (he : e = 1 + n * (u - b ^ 2 * T)) (hr : r * (M * n - a) = 1 + a * n) (e0 : e ≠ 0) (k0 : M * n - a ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (b1 : -n₁ ≤ 1 / (M * n)) (b2 : 1 / (M * n) ≤ l₁) (b3 : -n₂ ≤ -n) (b4 : -n ≤ l₂) (a1 : -n₁ ≤ -n + (u - b ^ 2 * T) * W / (M * e)) (a2 : -n + (u - b ^ 2 * T) * W / (M * e) ≤ l₁) (a3 : -n₂ ≤ -n + u * W / e) (a4 : -n + u * W / e ≤ l₂)
    (d3 : -n₂ ≤ b ^ 2 * t) (d4 : b ^ 2 * t ≤ l₂) (f1 : -n₁ ≤ r) (f2 : r ≤ l₁) (f3 : -n₂ ≤ r) (f4 : r ≤ l₂)
    (c11 : n₁ * l₁ * M < 1) (c22 : n₂ * l₂ < V) (c12 : n₁ * l₂ < V) (c21 : n₂ * l₁ < V) : False := by
  obtain ⟨hb, a0, ht, hn, ⟨u0, T0, n0, -⟩, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -, -, ⟨κ, κ0, fC⟩⟩ := h
  have M0 : 0 < M := by rw [hM]; positivity
  have W0 : 0 < W := by rw [hW]; positivity
  have V0 : 0 < V := by rw [hV]; positivity
  have eW : W = 1 + (1 + b ^ 2) * n ^ 2 := by rw [hW, hM]
  have hN : ⟪(!₂[-(b * n), n, 1] : E), !₂[-(b * n), n, 1]⟫_ℝ = W := by rw [ip3, eW]; ring
  have h11 : ⟪(!₂[-(b / M), 1 / M, -n] : E), !₂[-(b / M), 1 / M, -n]⟫_ℝ = W / M := by rw [ip3]; field_simp; rw [hW, hM]; ring
  have h22 : ⟪(!₂[b * n ^ 2, V, -n] : E), !₂[b * n ^ 2, V, -n]⟫_ℝ = V * W := by rw [ip3, eW, hV]; ring
  have h12 : ⟪(!₂[-(b / M), 1 / M, -n] : E), !₂[b * n ^ 2, V, -n]⟫_ℝ = W / M := by rw [ip3]; field_simp; rw [hW, hM, hV]; ring
  refine drop_bounds k (m := 2) (n := 4) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[-(b * n), n, 1]) (w₁ := !₂[-(b / M), 1 / M, -n]) (w₂ := !₂[b * n ^ 2, V, -n])
    (nz (Or.inr (Or.inr one_ne_zero))) (ne_of_sq (by rw [h11]; positivity)) (ne_of_sq (by rw [h22]; positivity))
    (by rw [ip3]; field_simp; rw [hM]; ring) (by rw [ip3, hV]; ring) (by rw [y2, ip3]; ring) (by rw [y4, ip3]; ring) (by rw [y2, ip3]; field_simp; ring) (by rw [y4, ip3]; ring) (by rw [h12]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [hN, h11, lt_div_iff₀ M0]; have := mul_lt_mul_of_pos_right c11 W0; linarith) (by rw [hN, h22]; exact mul_lt_mul_of_pos_right c22 W0) (by rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c12 (by positivity : 0 < W * (W / M)); linarith) (by rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c21 (by positivity : 0 < W * (W / M)); linarith)
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (q' 0)); rw [y0]
      have e' : b * T * -(b * n) + u * n + 1 * 1 = e := by rw [he]; ring
      refine slope (-n + (u - b ^ 2 * T) * W / (M * e)) (-n + u * W / e) ?_ ?_ ?_ a1 a2 a3 a4 <;> rw [ip3]
      · rw [e']; exact e0
      · rw [ip3, e']; field_simp; rw [he, hW, hM]; ring
      · rw [ip3, e']; field_simp; rw [he, hW, hM, hV]; ring
    · change Bd _ _ _ _ _ _ _ (y (q' 1)); rw [y1]
      refine slope (1 / (M * n)) (-n) ?_ ?_ ?_ b1 b2 b3 b4 <;> rw [ip3]
      · have := mul_ne_zero hb.ne' n0; intro e; apply this; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; ring
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q' 3)); rw [y3]
      have e' : b * (t - n) * -(b * n) + (b ^ 2 * t + n) * n + 1 * 1 = W := by rw [eW]; ring
      refine slope 0 (b ^ 2 * t) ?_ ?_ ?_ (by linarith) hl₁ d3 d4 <;> rw [ip3]
      · rw [e']; exact W0.ne'
      · rw [ip3]; field_simp; rw [hM]; ring
      · rw [ip3, e', hV, eW]; ring
    · exact (p1 rfl).elim
  · rw [Set.mem_singleton_iff.1 hj, fC, smv]
    have e' : κ * b * -(b * n) + κ * -1 * n + κ * a * 1 = -(κ * (M * n - a)) := by rw [hM]; ring
    refine slope r r ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · rw [e']; exact neg_ne_zero.2 (mul_ne_zero κ0 k0)
    · rw [ip3, e']; have : r * -(κ * (M * n - a)) = -(κ * (1 + a * n)) := by rw [← hr]; ring
      rw [this]; field_simp; rw [hM]; ring
    · rw [ip3, e']; have : r * -(κ * (M * n - a)) = -(κ * (1 + a * n)) := by rw [← hr]; ring
      rw [this, hV]; ring

/-- **Drop C, D** and prescribe the axis of `C`; `s = 1 / (b² M t)`. -/
theorem Pa.cd (h : Pa b u a T n t) {M W e s F : ℝ} (hM : M = 1 + b ^ 2) (hW : W = 1 + M * n ^ 2) (he : e = 1 + n * (u - b ^ 2 * T)) (hs : s * (b ^ 2 * M * t) = 1) (hF : F * (M * (1 + a * n)) = M * n - a) (w0 : u - b ^ 2 * T - M * n ≠ 0) (h0 : 1 + a * n ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (b1 : -n₁ ≤ n) (b2 : n ≤ l₁) (b3 : -n₂ ≤ n + W * s) (b4 : n + W * s ≤ l₂) (a1 : -n₁ ≤ e / (u - b ^ 2 * T - M * n)) (a2 : e / (u - b ^ 2 * T - M * n) ≤ l₁) (a3 : -n₂ ≤ (e - b ^ 2 * (u + T) * W * s) / (u - b ^ 2 * T - M * n)) (a4 : (e - b ^ 2 * (u + T) * W * s) / (u - b ^ 2 * T - M * n) ≤ l₂)
    (e3 : -n₂ ≤ s) (e4 : s ≤ l₂) (f1 : -n₁ ≤ F) (f2 : F ≤ l₁) (f3 : -n₂ ≤ F) (f4 : F ≤ l₂)
    (c11 : n₁ * l₁ * M < 1) (c22 : n₂ * l₂ * M < 1 + b ^ 2 * M * W * s ^ 2) (c12 : n₁ * l₂ * M < 1 + b ^ 2 * M * W * s ^ 2) (c21 : n₂ * l₁ * M < 1 + b ^ 2 * M * W * s ^ 2) : False := by
  obtain ⟨hb, a0, ht, hn, ⟨u0, T0, n0, t0⟩, Y, y, F', t₀, q', ax, k, y0, y1, y2, y3, y4, -, -, ⟨κ, κ0, fC⟩⟩ := h
  have M0 : 0 < M := by rw [hM]; positivity
  have W0 : 0 < W := by rw [hW]; positivity
  have eW : W = 1 + (1 + b ^ 2) * n ^ 2 := by rw [hW, hM]
  have D0 : 0 < 1 + b ^ 2 * M * W * s ^ 2 := by positivity
  have hN : ⟪(!₂[-b, 1, -(M * n)] : E), !₂[-b, 1, -(M * n)]⟫_ℝ = M * W := by rw [ip3, hW, hM]; ring
  have h11 : ⟪(!₂[-(b * n), n, 1] : E), !₂[-(b * n), n, 1]⟫_ℝ = W := by rw [ip3, eW]; ring
  have h22 : ⟪(!₂[-(b * n) - b * W * s, n - b ^ 2 * W * s, 1] : E), !₂[-(b * n) - b * W * s, n - b ^ 2 * W * s, 1]⟫_ℝ = W * (1 + b ^ 2 * M * W * s ^ 2) := by
    have : (-(b * n) - b * W * s) * (-(b * n) - b * W * s) + (n - b ^ 2 * W * s) * (n - b ^ 2 * W * s) + 1 * 1 = (1 + (1 + b ^ 2) * n ^ 2) + b ^ 2 * (1 + b ^ 2) * W ^ 2 * s ^ 2 := by ring
    rw [ip3, this, ← eW, ← hM]; ring
  have h12 : ⟪(!₂[-(b * n), n, 1] : E), !₂[-(b * n) - b * W * s, n - b ^ 2 * W * s, 1]⟫_ℝ = W := by rw [ip3, eW]; ring
  refine drop_bounds k (m := 2) (n := 3) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[-b, 1, -(M * n)]) (w₁ := !₂[-(b * n), n, 1]) (w₂ := !₂[-(b * n) - b * W * s, n - b ^ 2 * W * s, 1])
    (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero)))
    (by rw [ip3, hM]; ring) (by rw [ip3, hM]; ring) (by rw [y2, ip3]; ring) (by rw [y3, ip3, hM]; ring) (by rw [y2, ip3]; ring) (by rw [y3, ip3]; rw [hM] at hs; have e1 := eW; linear_combination (-W) * hs - e1) (by rw [h12]; exact W0.le) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [hN, h11]; have := mul_lt_mul_of_pos_right c11 W0; linarith) (by rw [hN, h22]; have := mul_lt_mul_of_pos_right c22 W0; linarith) (by rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c12 (mul_pos W0 W0); linarith) (by rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c21 (mul_pos W0 W0); linarith)
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (q' 0)); rw [y0]
      obtain ⟨G, hG⟩ : ∃ G, G = u - b ^ 2 * T - M * n := ⟨_, rfl⟩
      rw [← hG] at w0 a1 a2 a3 a4
      have e' : b * T * -b + u * 1 + 1 * -(M * n) = G := by rw [hG]; ring
      refine slope (e / G) ((e - b ^ 2 * (u + T) * W * s) / G) ?_ ?_ ?_ a1 a2 a3 a4 <;> rw [ip3]
      · rw [e']; exact w0
      · rw [ip3, e']; field_simp; rw [he]; ring
      · rw [ip3, e']; field_simp; rw [he]; ring
    · change Bd _ _ _ _ _ _ _ (y (q' 1)); rw [y1]
      refine slope n (n + W * s) ?_ ?_ ?_ b1 b2 b3 b4 <;> rw [ip3]
      · intro e; apply hb.ne'; linarith
      · rw [ip3]; ring
      · rw [ip3]; ring
    · exact (p0 rfl).elim
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q' 4)); rw [y4]
      have e' : 1 * -b + 0 * 1 + b * n * -(M * n) = -(b * W) := by rw [hW]; ring
      refine slope 0 s ?_ ?_ ?_ (by linarith) hl₁ e3 e4 <;> rw [ip3]
      · rw [e']; exact neg_ne_zero.2 (mul_ne_zero hb.ne' W0.ne')
      · rw [ip3]; ring
      · rw [ip3, e']; ring
  · rw [Set.mem_singleton_iff.1 hj, fC, smv]
    have e' : κ * b * -b + κ * -1 * 1 + κ * a * -(M * n) = -(κ * (M * (1 + a * n))) := by rw [hM]; ring
    have e2 : F * -(κ * (M * (1 + a * n))) = -(κ * (M * n - a)) := by rw [← hF]; ring
    refine slope F F ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · rw [e']; exact neg_ne_zero.2 (mul_ne_zero κ0 (mul_ne_zero M0.ne' h0))
    · rw [ip3, e', e2, hM]; ring
    · rw [ip3, e', e2, hM]; ring

end PathTwoInteriors
