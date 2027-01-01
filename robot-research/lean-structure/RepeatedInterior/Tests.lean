import SameBlocker.Fourth

/-! # Type 13 (064zzd2): coordinates and tests on two stars -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace RepeatedInterior

/-- The coordinates of 064zzd2; `1 - b² n T` is `q = u Q`. -/
def Re (b u a T n s : ℝ) : Prop := 0 < b ∧ a ≠ 0 ∧ T * (1 + a ^ 2) = a - u ∧ (1 + b ^ 2) * n = u - b ^ 2 * T ∧ (u ≠ 0 ∧ T ≠ 0 ∧ n ≠ 0 ∧ s ≠ 0) ∧
  ∃ (Y : Type) (y : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (z' : Fin 5 → Y) (ax : Fin 3 → Y), Five y F t₀ single z' ax ∧
  y (z' 0) = !₂[1, 0, 0] ∧ y (z' 1) = !₂[1, b, 0] ∧ y (z' 2) = !₂[b * T, u, 1] ∧ y (z' 3) = !₂[1, 0, b * n] ∧ y (z' 4) = !₂[b * (s * T - u * n), s * u - (1 - b ^ 2 * (n * T)), s + u] ∧
  (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[0, a, 1]) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[b, -1, a]) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[1 + a ^ 2, b, -(a * b)]

variable {b u a T n s : ℝ}

theorem ne_of_sq {v : E} (h : 0 < ⟪v, v⟫_ℝ) : v ≠ 0 := fun e => by rw [e, inner_zero_left] at h; exact lt_irrefl _ h

/-- Reflection in the plane of `A, B`. -/
theorem Re.mirror (h : Re b u a T n s) : Re b (-u) (-a) (-T) (-n) (-s) := by
  obtain ⟨hb, a0, ht, hn, ⟨n1, n2, n3, n4⟩, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, ⟨κ', κ0', fB⟩, κ'', κ0'', fC⟩ := h
  let y' : Y → E := fun v => !₂[y v 0, y v 1, -y v 2]
  have e : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [y']⟩
  obtain ⟨w, k', w5, w3⟩ := FirstTypes.rescale (k.same e) (fun n => if n = 2 then -1 else 1) (fun n => by split_ifs <;> norm_num)
  refine ⟨hb, neg_ne_zero.2 a0, by linear_combination (-1 : ℝ) * ht, by linear_combination (-1 : ℝ) * hn, ⟨neg_ne_zero.2 n1, neg_ne_zero.2 n2, neg_ne_zero.2 n3, neg_ne_zero.2 n4⟩, Y, w, F, t₀, q, ax, k', ?_, ?_, ?_, ?_, ?_, ⟨-κ, neg_ne_zero.2 κ0, ?_⟩, ⟨κ', κ0', ?_⟩, ⟨κ'', κ0'', ?_⟩⟩
  · rw [w5]; simp [y', y0]
  · rw [w5]; simp [y', y1]
  · rw [w5]; simp only [ite_true, y', y2, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w5]; simp [y', y3]
  · rw [w5]; simp only [show ¬(4 : Fin 5) = 2 by decide, ite_false, one_smul, y', y4]; exact v3 (by simp) (by simp) (by simp; ring)
  · rw [w3]; simp only [y', fA, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w3]; simp only [y', fB, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w3]; simp only [y', fC, smv]; exact v3 (by simp) (by simp) (by simp)

/-- **Drop A, D** and prescribe the axis of `A`. -/
theorem Re.ad (h : Re b u a T n s) {q V : ℝ} (hq : q = 1 - b ^ 2 * (n * T)) (hV : V = 1 + b ^ 2 * n ^ 2) (e0 : s * u - q ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (b1 : -n₂ ≤ -n) (b2 : -n ≤ l₂) (c1 : -n₁ ≤ 1 / u) (c2 : 1 / u ≤ l₁) (c3 : -n₂ ≤ q / u) (c4 : q / u ≤ l₂) (e1 : -n₁ ≤ (s + u) / (s * u - q)) (e2 : (s + u) / (s * u - q) ≤ l₁) (e3 : -n₂ ≤ (s * q + u * V) / (s * u - q)) (e4 : (s * q + u * V) / (s * u - q) ≤ l₂)
    (f1 : -n₁ ≤ 1 / a) (f2 : 1 / a ≤ l₁) (f3 : -n₂ ≤ 1 / a) (f4 : 1 / a ≤ l₂)
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < V) (c12 : n₁ * l₂ < V) (c21 : n₂ * l₁ < V) : False := by
  obtain ⟨hb, a0, ht, hn, ⟨u0, T0, n0, s0⟩, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, -, -⟩ := h
  have W : 1 + b * n * (b * n) = V := by rw [hV]; ring
  refine drop_bounds k (m := 0) (n := 3) (by decide) (G := {0}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨0, rfl⟩) (N := !₂[0, 1, 0]) (w₁ := !₂[0, 0, 1]) (w₂ := !₂[-(b * n), 0, 1])
    (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero)))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith)
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q' 1)); rw [y1]
      refine slope 0 (-n) ?_ ?_ ?_ (by linarith) hl₁ b1 b2 <;> rw [ip3]
      · intro e; apply hb.ne'; linarith
      · rw [ip3]; ring
      · rw [ip3]; ring
    · change Bd _ _ _ _ _ _ _ (y (q' 2)); rw [y2]
      refine slope (1 / u) (q / u) ?_ ?_ ?_ c1 c2 c3 c4 <;> rw [ip3]
      · intro e; apply u0; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; field_simp; rw [hq]; ring
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q' 4)); rw [y4, ← hq]
      refine slope ((s + u) / (s * u - q)) ((s * q + u * V) / (s * u - q)) ?_ ?_ ?_ e1 e2 e3 e4 <;> rw [ip3]
      · intro e; apply e0; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; field_simp; rw [hV]; rw [hq]; ring
  · rw [Set.mem_singleton_iff.1 hj, fA, smv]
    refine slope (1 / a) (1 / a) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · have := mul_ne_zero κ0 a0; intro e; apply this; linarith
    · rw [ip3]; field_simp; ring
    · rw [ip3]; field_simp; ring

/-- **Drop B, D** and prescribe the axis of `B`; the first slope of `f_B` is `(1 + b²)` times the second. -/
theorem Re.bd (h : Re b u a T n s) {V : ℝ} (hV : V = 1 + b ^ 2 * n ^ 2) (e0 : s + (u - n) ≠ 0) (w0 : (1 + b ^ 2) * n - a ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₁ ≤ 1 / n) (a2 : 1 / n ≤ l₁) (a3 : -n₂ ≤ -n) (a4 : -n ≤ l₂) (c3 : -n₂ ≤ u - n) (c4 : u - n ≤ l₂) (e1 : -n₁ ≤ -(1 / (s + (u - n)))) (e2 : -(1 / (s + (u - n))) ≤ l₁)
    (e3 : -n₂ ≤ ((u - n) * s - V) / (s + (u - n))) (e4 : ((u - n) * s - V) / (s + (u - n)) ≤ l₂)
    (f1 : -n₁ ≤ (1 + b ^ 2) * ((1 + a * n) / ((1 + b ^ 2) * n - a))) (f2 : (1 + b ^ 2) * ((1 + a * n) / ((1 + b ^ 2) * n - a)) ≤ l₁) (f3 : -n₂ ≤ (1 + a * n) / ((1 + b ^ 2) * n - a)) (f4 : (1 + a * n) / ((1 + b ^ 2) * n - a) ≤ l₂)
    (c11 : n₁ * l₁ < 1 + b ^ 2) (c22 : n₂ * l₂ < V) (c12 : n₁ * l₂ < (1 + b ^ 2) * V) (c21 : n₂ * l₁ < (1 + b ^ 2) * V) : False := by
  obtain ⟨hb, a0, ht, hn, ⟨u0, T0, n0, s0⟩, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -, ⟨κ, κ0, fB⟩, -⟩ := h
  obtain ⟨J, hJ⟩ : ∃ J, J = 1 + (1 + b ^ 2) * n ^ 2 := ⟨_, rfl⟩
  have J0 : 0 < J := by rw [hJ]; positivity
  have hJ' : J = 1 + n * (u - b ^ 2 * T) := by rw [hJ, ← hn]; ring
  have hN : ⟪(!₂[b * n, -n, -1] : E), !₂[b * n, -n, -1]⟫_ℝ = J := by rw [ip3, hJ]; ring
  have h11 : ⟪(!₂[b, -1, n * (1 + b ^ 2)] : E), !₂[b, -1, n * (1 + b ^ 2)]⟫_ℝ = (1 + b ^ 2) * J := by rw [ip3, hJ]; ring
  have h22 : ⟪(!₂[-(b * n ^ 2), -V, n] : E), !₂[-(b * n ^ 2), -V, n]⟫_ℝ = V * J := by rw [ip3, hJ, hV]; ring
  have h12 : ⟪(!₂[b, -1, n * (1 + b ^ 2)] : E), !₂[-(b * n ^ 2), -V, n]⟫_ℝ = J := by rw [ip3, hJ, hV]; ring
  refine drop_bounds k (m := 1) (n := 3) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[b * n, -n, -1]) (w₁ := !₂[b, -1, n * (1 + b ^ 2)]) (w₂ := !₂[-(b * n ^ 2), -V, n])
    (nz (Or.inr (Or.inl (neg_ne_zero.2 n0)))) (nz (Or.inl hb.ne')) (nz (Or.inr (Or.inr n0)))
    (by rw [ip3]; ring) (by rw [ip3, hV]; ring) (by rw [y1, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [h12]; exact J0.le) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [hN, h11]; exact mul_lt_mul_of_pos_right c11 J0) (by rw [hN, h22]; exact mul_lt_mul_of_pos_right c22 J0) (by rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c12 (mul_pos J0 J0); linarith) (by rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c21 (mul_pos J0 J0); linarith)
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (q' 0)); rw [y0]
      refine slope (1 / n) (-n) ?_ ?_ ?_ a1 a2 a3 a4 <;> rw [ip3]
      · have := mul_ne_zero hb.ne' n0; intro e; apply this; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; ring
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q' 2)); rw [y2]
      have e : b * T * (b * n) + u * -n + 1 * -1 = -J := by rw [hJ']; ring
      refine slope 0 (u - n) ?_ ?_ ?_ (by linarith) hl₁ c3 c4 <;> rw [ip3]
      · rw [e]; exact neg_ne_zero.2 J0.ne'
      · rw [ip3]; linear_combination hn
      · rw [ip3, e, hJ', hV]; linear_combination (-(n * u)) * hn
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q' 4)); rw [y4]
      have e : b * (s * T - u * n) * (b * n) + (s * u - (1 - b ^ 2 * (n * T))) * -n + (s + u) * -1 = -(J * (s + (u - n))) := by rw [hJ]; linear_combination (n * s - n ^ 2) * hn
      refine slope (-(1 / (s + (u - n)))) (((u - n) * s - V) / (s + (u - n))) ?_ ?_ ?_ e1 e2 e3 e4 <;> rw [ip3]
      · rw [e]; exact neg_ne_zero.2 (mul_ne_zero J0.ne' e0)
      · rw [ip3, e]; field_simp; rw [hJ]; linear_combination (s - n) * hn
      · rw [ip3, e]; field_simp; rw [hJ, hV]; linear_combination (-(s * n ^ 2) - n - b ^ 2 * n ^ 3) * hn
  · rw [Set.mem_singleton_iff.1 hj, fB, smv]
    obtain ⟨W, hW⟩ : ∃ W, W = (1 + b ^ 2) * n - a := ⟨_, rfl⟩
    rw [← hW] at w0 f1 f2 f3 f4
    have e : κ * b * (b * n) + κ * -1 * -n + κ * a * -1 = κ * W := by rw [hW]; ring
    refine slope ((1 + b ^ 2) * ((1 + a * n) / W)) ((1 + a * n) / W) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · rw [e]; exact mul_ne_zero κ0 w0
    · rw [ip3, e]; field_simp; ring
    · rw [ip3, e]; field_simp; rw [hV]; ring

/-- **Drop C, E** and prescribe the axis of `C`. -/
theorem Re.ce (h : Re b u a T n s) {q V Z U J m δ H : ℝ} (hq : q = 1 - b ^ 2 * (n * T)) (hV : V = 1 + b ^ 2 * n ^ 2) (hZ : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2) (hU : U = u ^ 2 + q) (hJ : J = u * n + q) (hm : m = u ^ 2 * V + q ^ 2)
    (hδ : δ = 1 + a ^ 2 - b ^ 2 * (n * a)) (hH : H = u * n * (1 + a ^ 2) + q + u * a) (U0 : U ≠ 0) (J0 : J ≠ 0) (δ0 : δ ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₁ ≤ u * n * Z / U) (a2 : u * n * Z / U ≤ l₁) (a3 : -n₂ ≤ (u * n * Z + m * T / s) / U) (a4 : (u * n * Z + m * T / s) / U ≤ l₂) (b2 : Z ≤ l₁) (b3 : -n₂ ≤ Z + m * (u + T) / (s * J)) (b4 : Z + m * (u + T) / (s * J) ≤ l₂)
    (d3 : -n₂ ≤ (n + T) / s) (d4 : (n + T) / s ≤ l₂) (f1 : -n₁ ≤ H / δ) (f2 : H / δ ≤ l₁) (f3 : -n₂ ≤ H / δ) (f4 : H / δ ≤ l₂)
    (c11 : n₁ * l₁ * b ^ 2 < Z) (c22 : n₂ * l₂ * b ^ 2 < Z + m / s ^ 2) (c12 : n₁ * l₂ * b ^ 2 < Z + m / s ^ 2) (c21 : n₂ * l₁ * b ^ 2 < Z + m / s ^ 2) : False := by
  obtain ⟨hb, a0, ht, hn, ⟨u0, T0, n0, s0⟩, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -, -, ⟨κ, κ0, fC⟩⟩ := h
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have V0 : 0 < V := by rw [hV]; positivity
  have m0 : 0 < m := by rw [hm]; positivity
  have b2' : 0 < b ^ 2 := by positivity
  have hJ2 : U - b ^ 2 * ((n + T) * u) = J := by rw [hU, hJ, hq]; linear_combination (-u) * hn
  have mm : ⟪(!₂[b * n * u, q, -u] : E), !₂[b * n * u, q, -u]⟫_ℝ = m := by rw [ip3, hm, hV]; ring
  have hN : ⟪(!₂[U, -(b * (n + T) * u), b * (Z * n - (n + T))] : E), !₂[U, -(b * (n + T) * u), b * (Z * n - (n + T))]⟫_ℝ = Z * m := by rw [ip3, hm, hU, hV, hZ, hq]; linear_combination (-(b ^ 2 * (n + T) ^ 2 * 0)) * hn
  have h11 : ⟪(!₂[Z / b * (b * n * u), Z / b * q, Z / b * -u] : E), !₂[Z / b * (b * n * u), Z / b * q, Z / b * -u]⟫_ℝ = Z ^ 2 * m / b ^ 2 := by rw [ip3, hm, hV]; field_simp; ring
  have h22 : ⟪(!₂[Z / b * (b * n * u) + m / (b * s) * (b * T), Z / b * q + m / (b * s) * u, Z / b * -u + m / (b * s)] : E), !₂[Z / b * (b * n * u) + m / (b * s) * (b * T), Z / b * q + m / (b * s) * u, Z / b * -u + m / (b * s)]⟫_ℝ = Z * m / b ^ 2 * (Z + m / s ^ 2) := by
    have e1 : b * n * u * (b * n * u) + q * q + -u * -u = m := by rw [hm, hV]; ring
    have e2 : b * T * (b * T) + u * u + 1 = Z := by rw [hZ]; ring
    have e3 : b * n * u * (b * T) + q * u - u = 0 := by rw [hq]; ring
    rw [ip3]
    have : (Z / b * (b * n * u) + m / (b * s) * (b * T)) * (Z / b * (b * n * u) + m / (b * s) * (b * T)) + (Z / b * q + m / (b * s) * u) * (Z / b * q + m / (b * s) * u) + (Z / b * -u + m / (b * s)) * (Z / b * -u + m / (b * s)) =
        (Z / b) ^ 2 * (b * n * u * (b * n * u) + q * q + -u * -u) + (m / (b * s)) ^ 2 * (b * T * (b * T) + u * u + 1) + 2 * (Z / b) * (m / (b * s)) * (b * n * u * (b * T) + q * u - u) := by ring
    rw [this, e1, e2, e3]; field_simp; ring
  have h12 : ⟪(!₂[Z / b * (b * n * u), Z / b * q, Z / b * -u] : E), !₂[Z / b * (b * n * u) + m / (b * s) * (b * T), Z / b * q + m / (b * s) * u, Z / b * -u + m / (b * s)]⟫_ℝ = Z ^ 2 * m / b ^ 2 := by
    have e1 : b * n * u * (b * n * u) + q * q + -u * -u = m := by rw [hm, hV]; ring
    have e3 : b * n * u * (b * T) + q * u - u = 0 := by rw [hq]; ring
    rw [ip3]
    have : Z / b * (b * n * u) * (Z / b * (b * n * u) + m / (b * s) * (b * T)) + Z / b * q * (Z / b * q + m / (b * s) * u) + Z / b * -u * (Z / b * -u + m / (b * s)) = (Z / b) ^ 2 * (b * n * u * (b * n * u) + q * q + -u * -u) + (Z / b) * (m / (b * s)) * (b * n * u * (b * T) + q * u - u) := by ring
    rw [this, e1, e3]; field_simp; ring
  have X0 : 0 < Z * m := mul_pos Z0 m0
  refine drop_bounds k (m := 2) (n := 4) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[U, -(b * (n + T) * u), b * (Z * n - (n + T))]) (w₁ := !₂[Z / b * (b * n * u), Z / b * q, Z / b * -u])
    (w₂ := !₂[Z / b * (b * n * u) + m / (b * s) * (b * T), Z / b * q + m / (b * s) * u, Z / b * -u + m / (b * s)])
    (nz (Or.inl U0)) (ne_of_sq (by rw [h11]; positivity)) (ne_of_sq (by rw [h22]; positivity))
    ?_ ?_ ?_ ?_ ?_ ?_ (by rw [h12]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_ ?_ ?_ ?_ ?_
  · rw [ip3]; field_simp; rw [hU, hZ, hq]; ring
  · rw [ip3]; field_simp; rw [hU, hZ, hq]; ring
  · rw [y2, ip3, hU, hZ, hq]; ring
  · rw [y4, ← hq, ip3, hU, hZ, hq]; ring
  · rw [y2, ip3]; field_simp; rw [hq]; ring
  · rw [y4, ← hq, ip3]; field_simp; rw [hZ, hm, hV, hq]; ring
  · rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
    · fin_cases p
      · change Bd _ _ _ _ _ _ _ (y (q' 0)); rw [y0]
        refine slope (u * n * Z / U) ((u * n * Z + m * T / s) / U) ?_ ?_ ?_ a1 a2 a3 a4 <;> rw [ip3]
        · intro e; apply U0; linarith
        · rw [ip3]; field_simp; ring
        · rw [ip3]; field_simp; ring
      · change Bd _ _ _ _ _ _ _ (y (q' 1)); rw [y1]
        have e : 1 * U + b * -(b * (n + T) * u) + 0 * (b * (Z * n - (n + T))) = J := by rw [← hJ2]; ring
        refine slope Z (Z + m * (u + T) / (s * J)) ?_ ?_ ?_ (by linarith) b2 b3 b4 <;> rw [ip3]
        · rw [e]; exact J0
        · rw [ip3, e, hJ]; field_simp; ring
        · rw [ip3, e]; field_simp; rw [hJ]; ring
      · exact (p0 rfl).elim
      · change Bd _ _ _ _ _ _ _ (y (q' 3)); rw [y3]
        have e : 1 * U + 0 * -(b * (n + T) * u) + b * n * (b * (Z * n - (n + T))) = m := by rw [hU, hm, hV, hZ, hq]; linear_combination (b ^ 2 * n * 0) * hn
        refine slope 0 ((n + T) / s) ?_ ?_ ?_ (by linarith) hl₁ d3 d4 <;> rw [ip3]
        · rw [e]; exact m0.ne'
        · rw [ip3]; ring
        · rw [ip3, e]; field_simp; ring
      · exact (p1 rfl).elim
    · rw [Set.mem_singleton_iff.1 hj, fC, smv]
      have e : κ * (1 + a ^ 2) * U + κ * b * -(b * (n + T) * u) + κ * -(a * b) * (b * (Z * n - (n + T))) = κ * (Z * δ) := by rw [hU, hZ, hq, hδ]; linear_combination (κ * b ^ 2 * (n + T)) * (-ht)
      refine slope (H / δ) (H / δ) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
      · rw [e]; exact mul_ne_zero κ0 (mul_ne_zero Z0.ne' δ0)
      · rw [ip3, e]; field_simp; rw [hH]; ring
      · rw [ip3, e]; field_simp; rw [hH]; linear_combination (m * ht)
  · rw [hN, h11]; have := mul_lt_mul_of_pos_right c11 (by positivity : 0 < Z * m / b ^ 2); field_simp at this ⊢; linarith
  · rw [hN, h22]; have := mul_lt_mul_of_pos_right c22 (by positivity : 0 < Z * m / b ^ 2)
    have e : n₂ * l₂ * b ^ 2 * (Z * m / b ^ 2) = n₂ * l₂ * (Z * m) := by field_simp
    rw [e] at this; linarith
  · rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c12 (by positivity : 0 < Z * m / b ^ 2 * (Z ^ 2 * m / b ^ 2))
    have e : n₁ * l₂ * b ^ 2 * (Z * m / b ^ 2 * (Z ^ 2 * m / b ^ 2)) = n₁ * l₂ * (Z * m) * (Z ^ 2 * m / b ^ 2) := by field_simp
    rw [e] at this; linarith
  · rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c21 (by positivity : 0 < Z * m / b ^ 2 * (Z ^ 2 * m / b ^ 2))
    have e : n₂ * l₁ * b ^ 2 * (Z * m / b ^ 2 * (Z ^ 2 * m / b ^ 2)) = n₂ * l₁ * (Z * m) * (Z ^ 2 * m / b ^ 2) := by field_simp
    rw [e] at this; linarith

/-- **Drop C, D** and prescribe the axis of `C`; `p` is `P g = n + T`. -/
theorem Re.cd (h : Re b u a T n s) {q V Z U J m δ H p : ℝ} (hq : q = 1 - b ^ 2 * (n * T)) (hV : V = 1 + b ^ 2 * n ^ 2) (hZ : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2) (hU : U = u ^ 2 + q) (hJ : J = u * n + q) (hm : m = u ^ 2 * V + q ^ 2)
    (hδ : δ = 1 + a ^ 2 - b ^ 2 * (n * a)) (hH : H = u * n * (1 + a ^ 2) + q + u * a) (hp : p = n + T) (J0 : J ≠ 0) (H0 : H ≠ 0) (p0 : p ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₁ ≤ p * U / (Z * (u * n))) (a2 : p * U / (Z * (u * n)) ≤ l₁) (a3 : -n₂ ≤ q / u) (a4 : q / u ≤ l₂) (b1 : -n₁ ≤ p / Z) (b2 : p / Z ≤ l₁) (b3 : -n₂ ≤ -(u - n)) (b4 : -(u - n) ≤ l₂)
    (d3 : -n₂ ≤ s) (d4 : s ≤ l₂) (f1 : -n₁ ≤ p * δ / H) (f2 : p * δ / H ≤ l₁) (f3 : -n₂ ≤ p * δ / H) (f4 : p * δ / H ≤ l₂)
    (c11 : n₁ * l₁ * Z < b ^ 2 * p ^ 2) (c22 : n₂ * l₂ < V) (c12 : n₁ * l₂ < V) (c21 : n₂ * l₁ < V) : False := by
  obtain ⟨hb, a0, ht, hn, ⟨u0, T0, n0, s0⟩, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -, -, ⟨κ, κ0, fC⟩⟩ := h
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have V0 : 0 < V := by rw [hV]; positivity
  have m0 : 0 < m := by rw [hm]; positivity
  have b2' : 0 < b ^ 2 := by positivity
  have p2 : 0 < p ^ 2 := by positivity
  have hJ2 : U - b ^ 2 * (p * u) = J := by rw [hU, hJ, hq, hp]; linear_combination (-u) * hn
  have NN : U * U + -(b * p * u) * -(b * p * u) + b * (Z * n - p) * (b * (Z * n - p)) = Z * m := by rw [hm, hU, hV, hZ, hq, hp]; ring
  have hN : ⟪(!₂[b * n * u, q, -u] : E), !₂[b * n * u, q, -u]⟫_ℝ = m := by rw [ip3, hm, hV]; ring
  have h11 : ⟪(!₂[b * p / Z * U, b * p / Z * -(b * p * u), b * p / Z * (b * (Z * n - p))] : E), !₂[b * p / Z * U, b * p / Z * -(b * p * u), b * p / Z * (b * (Z * n - p))]⟫_ℝ = b ^ 2 * p ^ 2 * m / Z := by
    rw [ip3]
    have : b * p / Z * U * (b * p / Z * U) + b * p / Z * -(b * p * u) * (b * p / Z * -(b * p * u)) + b * p / Z * (b * (Z * n - p)) * (b * p / Z * (b * (Z * n - p))) = (b * p / Z) ^ 2 * (U * U + -(b * p * u) * -(b * p * u) + b * (Z * n - p) * (b * (Z * n - p))) := by ring
    rw [this, NN]; field_simp
  have h22 : ⟪(!₂[b * n * q, -(u * V), -q] : E), !₂[b * n * q, -(u * V), -q]⟫_ℝ = V * m := by rw [ip3, hm, hV]; ring
  have h12 : ⟪(!₂[b * p / Z * U, b * p / Z * -(b * p * u), b * p / Z * (b * (Z * n - p))] : E), !₂[b * n * q, -(u * V), -q]⟫_ℝ = b ^ 2 * p ^ 2 * m / Z := by
    rw [ip3]
    have e1 : U * (b * n * q) + -(b * p * u) * -(u * V) + b * (Z * n - p) * -q = b * p * m := by rw [hm, hU, hV, hZ, hq, hp]; ring
    have : b * p / Z * U * (b * n * q) + b * p / Z * -(b * p * u) * -(u * V) + b * p / Z * (b * (Z * n - p)) * -q = b * p / Z * (U * (b * n * q) + -(b * p * u) * -(u * V) + b * (Z * n - p) * -q) := by ring
    rw [this, e1]; field_simp
  refine drop_bounds k (m := 2) (n := 3) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[b * n * u, q, -u]) (w₁ := !₂[b * p / Z * U, b * p / Z * -(b * p * u), b * p / Z * (b * (Z * n - p))]) (w₂ := !₂[b * n * q, -(u * V), -q])
    (nz (Or.inr (Or.inr (neg_ne_zero.2 u0)))) (ne_of_sq (by rw [h11]; positivity)) (ne_of_sq (by rw [h22]; positivity))
    ?_ ?_ ?_ ?_ ?_ ?_ (by rw [h12]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_ ?_ ?_ ?_ ?_
  · rw [ip3]; field_simp; rw [hU, hZ, hq, hp]; ring
  · rw [ip3, hV]; ring
  · rw [y2, ip3, hq]; ring
  · rw [y3, ip3]; ring
  · rw [y2, ip3]; field_simp; rw [hU, hZ, hq, hp]; ring
  · rw [y3, ip3]; ring
  · rintro v (⟨p', p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
    · fin_cases p'
      · change Bd _ _ _ _ _ _ _ (y (q' 0)); rw [y0]
        refine slope (p * U / (Z * (u * n))) (q / u) ?_ ?_ ?_ a1 a2 a3 a4 <;> rw [ip3]
        · have := mul_ne_zero (mul_ne_zero hb.ne' n0) u0; intro e; apply this; linarith
        · rw [ip3]; field_simp; ring
        · rw [ip3]; field_simp; ring
      · change Bd _ _ _ _ _ _ _ (y (q' 1)); rw [y1]
        have e : 1 * (b * n * u) + b * q + 0 * -u = b * J := by rw [hJ]; ring
        refine slope (p / Z) (-(u - n)) ?_ ?_ ?_ b1 b2 b3 b4 <;> rw [ip3]
        · rw [e]; exact mul_ne_zero hb.ne' J0
        · rw [ip3, e, ← hJ2]; field_simp; ring
        · rw [ip3, e, hJ, hV, hq]; linear_combination (-(b * n * u)) * hn
      · exact (p0' rfl).elim
      · exact (p1 rfl).elim
      · change Bd _ _ _ _ _ _ _ (y (q' 4)); rw [y4, ← hq]
        have e : b * (s * T - u * n) * (b * n * u) + (s * u - q) * q + (s + u) * -u = -m := by rw [hm, hV, hq]; ring
        refine slope 0 s ?_ ?_ ?_ (by linarith) hl₁ d3 d4 <;> rw [ip3]
        · rw [e]; exact neg_ne_zero.2 m0.ne'
        · rw [ip3]; field_simp; rw [hU, hZ, hq, hp]; ring
        · rw [ip3, e, hm, hV, hq]; ring
    · rw [Set.mem_singleton_iff.1 hj, fC, smv]
      have e : κ * (1 + a ^ 2) * (b * n * u) + κ * b * q + κ * -(a * b) * -u = κ * b * H := by rw [hH]; ring
      refine slope (p * δ / H) (p * δ / H) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
      · rw [e]; exact mul_ne_zero (mul_ne_zero κ0 hb.ne') H0
      · rw [ip3, e]; field_simp; rw [hU, hZ, hq, hp, hδ]; linear_combination (b ^ 2 * (n + T)) * (-ht)
      · rw [ip3, e]; field_simp; rw [hV, hq, hp, hδ]; linear_combination (-(1 + b ^ 2 * n ^ 2)) * ht
  · rw [hN, h11]; have := mul_lt_mul_of_pos_right c11 (by positivity : 0 < m / Z)
    have e : n₁ * l₁ * Z * (m / Z) = n₁ * l₁ * m := by field_simp
    rw [e] at this; have e' : b ^ 2 * p ^ 2 * m / Z = b ^ 2 * p ^ 2 * (m / Z) := by ring
    rw [e']; exact this
  · rw [hN, h22]; exact mul_lt_mul_of_pos_right c22 m0
  · rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c12 (by positivity : 0 < m * (b ^ 2 * p ^ 2 * m / Z)); linarith
  · rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c21 (by positivity : 0 < m * (b ^ 2 * p ^ 2 * m / Z)); linarith

end RepeatedInterior
