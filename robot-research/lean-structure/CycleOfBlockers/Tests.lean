import ConicBlockers.Exclude
import SecondReturn.Abc

/-! # Type 12 (064zz, 064zx, 064zzb): coordinates and tests on two stars -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace CycleOfBlockers

/-- The coordinates of 064zz. -/
def Cy (b u a T n l : ℝ) : Prop := 0 < b ∧ a ≠ 0 ∧ T * (1 + a ^ 2) = a - u ∧ (1 + b ^ 2) * n = u - b ^ 2 * T ∧ (u ≠ 0 ∧ T ≠ 0 ∧ n ≠ 0 ∧ l ≠ 0) ∧
  ∃ (Y : Type) (y : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (z' : Fin 5 → Y) (ax : Fin 3 → Y), Five y F t₀ single z' ax ∧
  y (z' 0) = !₂[1, 0, 0] ∧ y (z' 1) = !₂[1, b, 0] ∧ y (z' 2) = !₂[b * T, u, 1] ∧ y (z' 3) = !₂[1, 0, b * n] ∧ y (z' 4) = !₂[b * (l * T), l * u - 1, l + u] ∧
  (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[0, a, 1]) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[b, -1, a]) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[1 + a ^ 2, b, -(a * b)]

variable {b u a T n l : ℝ}

theorem ne_of_sq {v : E} (h : 0 < ⟪v, v⟫_ℝ) : v ≠ 0 := fun e => by rw [e, inner_zero_left] at h; exact lt_irrefl _ h

/-- Reflection in the plane of `A, B`. -/
theorem Cy.mirror (h : Cy b u a T n l) : Cy b (-u) (-a) (-T) (-n) (-l) := by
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
theorem Cy.ad (h : Cy b u a T n l) {q V : ℝ} (hq : q = 1 - b ^ 2 * (n * T)) (hV : V = 1 + b ^ 2 * n ^ 2) (e0 : l * u - 1 ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (b1 : -n₂ ≤ -n) (b2 : -n ≤ l₂) (c1 : -n₁ ≤ 1 / u) (c2 : 1 / u ≤ l₁) (c3 : -n₂ ≤ q / u) (c4 : q / u ≤ l₂) (e1 : -n₁ ≤ (l + u) / (l * u - 1)) (e2 : (l + u) / (l * u - 1) ≤ l₁) (e3 : -n₂ ≤ (q * l + u) / (l * u - 1)) (e4 : (q * l + u) / (l * u - 1) ≤ l₂)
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
    · change Bd _ _ _ _ _ _ _ (y (q' 4)); rw [y4]
      refine slope ((l + u) / (l * u - 1)) ((q * l + u) / (l * u - 1)) ?_ ?_ ?_ e1 e2 e3 e4 <;> rw [ip3]
      · intro e; apply e0; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; field_simp; rw [hq]; ring
  · rw [Set.mem_singleton_iff.1 hj, fA, smv]
    refine slope (1 / a) (1 / a) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · have := mul_ne_zero κ0 a0; intro e; apply this; linarith
    · rw [ip3]; field_simp; ring
    · rw [ip3]; field_simp; ring

/-- **Drop B, D** and prescribe the axis of `B`; the first slope of `f_B` is `(1 + b²)` times the second. -/
theorem Cy.bd (h : Cy b u a T n l) {V J Δ : ℝ} (hV : V = 1 + b ^ 2 * n ^ 2) (hJ : J = 1 + (1 + b ^ 2) * n ^ 2) (hΔ : Δ = 1 + u * ((1 + b ^ 2) * n)) (e0 : J * l + (u - n) ≠ 0) (w0 : (1 + b ^ 2) * n - a ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₁ ≤ 1 / n) (a2 : 1 / n ≤ l₁) (a3 : -n₂ ≤ -n) (a4 : -n ≤ l₂) (c3 : -n₂ ≤ u - n) (c4 : u - n ≤ l₂) (e1 : -n₁ ≤ -(Δ / (J * l + (u - n)))) (e2 : -(Δ / (J * l + (u - n))) ≤ l₁)
    (e3 : -n₂ ≤ ((u - n) * (J * l) - V - n * u) / (J * l + (u - n))) (e4 : ((u - n) * (J * l) - V - n * u) / (J * l + (u - n)) ≤ l₂)
    (f1 : -n₁ ≤ (1 + b ^ 2) * ((1 + a * n) / ((1 + b ^ 2) * n - a))) (f2 : (1 + b ^ 2) * ((1 + a * n) / ((1 + b ^ 2) * n - a)) ≤ l₁) (f3 : -n₂ ≤ (1 + a * n) / ((1 + b ^ 2) * n - a)) (f4 : (1 + a * n) / ((1 + b ^ 2) * n - a) ≤ l₂)
    (c11 : n₁ * l₁ < 1 + b ^ 2) (c22 : n₂ * l₂ < V) (c12 : n₁ * l₂ < (1 + b ^ 2) * V) (c21 : n₂ * l₁ < (1 + b ^ 2) * V) : False := by
  obtain ⟨hb, a0, ht, hn, ⟨u0, T0, n0, s0⟩, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -, ⟨κ, κ0, fB⟩, -⟩ := h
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
      have e : b * (l * T) * (b * n) + (l * u - 1) * -n + (l + u) * -1 = -(J * l + (u - n)) := by rw [hJ]; linear_combination (n * l) * hn
      obtain ⟨W, hW⟩ : ∃ W, W = J * l + (u - n) := ⟨_, rfl⟩
      rw [← hW] at e0 e e1 e2 e3 e4
      refine slope (-(Δ / W)) (((u - n) * (J * l) - V - n * u) / W) ?_ ?_ ?_ e1 e2 e3 e4 <;> rw [ip3]
      · rw [e]; exact neg_ne_zero.2 e0
      · have e' : -(Δ / W) * -W = Δ := by field_simp
        rw [ip3, e, e', hΔ]; linear_combination l * hn
      · have e' : ((u - n) * (J * l) - V - n * u) / W * -W = -((u - n) * (J * l) - V - n * u) := by field_simp
        rw [ip3, e, e', hV, hJ]; linear_combination (-(l * n ^ 2)) * hn
  · rw [Set.mem_singleton_iff.1 hj, fB, smv]
    obtain ⟨W, hW⟩ : ∃ W, W = (1 + b ^ 2) * n - a := ⟨_, rfl⟩
    rw [← hW] at w0 f1 f2 f3 f4
    have e : κ * b * (b * n) + κ * -1 * -n + κ * a * -1 = κ * W := by rw [hW]; ring
    refine slope ((1 + b ^ 2) * ((1 + a * n) / W)) ((1 + a * n) / W) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · rw [e]; exact mul_ne_zero κ0 w0
    · rw [ip3, e]; field_simp; ring
    · rw [ip3, e]; field_simp; rw [hV]; ring

/-- **Drop C, E** and prescribe the axis of `C`. -/
theorem Cy.ce (h : Cy b u a T n l) {q Z U L Δ H : ℝ} (hq : q = 1 - b ^ 2 * (n * T)) (hL : L = 1 + u ^ 2) (hZ : Z = L + b ^ 2 * T ^ 2) (hU : U = u ^ 2 + q) (hΔ : Δ = 1 + u * (u - b ^ 2 * T))
    (hH : H * (1 + a ^ 2) = 1 + u * a) (U0 : U ≠ 0) (Δ0 : Δ ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a3 : -n₂ ≤ T / l) (a4 : T / l ≤ l₂) (b1 : -n₁ ≤ Z / Δ) (b2 : Z / Δ ≤ l₁) (b3 : -n₂ ≤ (Z + L * (u + T) / l) / Δ) (b4 : (Z + L * (u + T) / l) / Δ ≤ l₂)
    (d1 : -n₁ ≤ -(u * n * Z) / U) (d2 : -(u * n * Z) / U ≤ l₁) (d3 : -n₂ ≤ (-(u * n * Z) + L * (n + T) / l) / U) (d4 : (-(u * n * Z) + L * (n + T) / l) / U ≤ l₂) (f1 : -n₁ ≤ H) (f2 : H ≤ l₁) (f3 : -n₂ ≤ H) (f4 : H ≤ l₂)
    (c11 : n₁ * l₁ * b ^ 2 < Z) (c22 : n₂ * l₂ * b ^ 2 < Z + L / l ^ 2) (c12 : n₁ * l₂ * b ^ 2 < Z + L / l ^ 2) (c21 : n₂ * l₁ * b ^ 2 < Z + L / l ^ 2) : False := by
  obtain ⟨hb, a0, ht, hn, ⟨u0, T0, n0, s0⟩, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -, -, ⟨κ, κ0, fC⟩⟩ := h
  have L0 : 0 < L := by rw [hL]; positivity
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have hN : ⟪(!₂[L, -(b * T * u), -(b * T)] : E), !₂[L, -(b * T * u), -(b * T)]⟫_ℝ = Z * L := by rw [ip3, hZ, hL]; ring
  have h11 : ⟪(!₂[0, Z / b, -(u * Z / b)] : E), !₂[0, Z / b, -(u * Z / b)]⟫_ℝ = Z ^ 2 * L / b ^ 2 := by rw [ip3, hL]; field_simp; ring
  have h22 : ⟪(!₂[L * T / l, Z / b + L * u / (b * l), -(u * Z / b) + L / (b * l)] : E), !₂[L * T / l, Z / b + L * u / (b * l), -(u * Z / b) + L / (b * l)]⟫_ℝ = Z * L / b ^ 2 * (Z + L / l ^ 2) := by
    have : L * T / l * (L * T / l) + (Z / b + L * u / (b * l)) * (Z / b + L * u / (b * l)) + (-(u * Z / b) + L / (b * l)) * (-(u * Z / b) + L / (b * l)) = (Z / b) ^ 2 * (1 + u ^ 2) + (L / (b * l)) ^ 2 * (1 + u ^ 2 + b ^ 2 * T ^ 2) := by field_simp; ring
    rw [ip3, this, ← hL, ← hZ]; field_simp
  have h12 : ⟪(!₂[0, Z / b, -(u * Z / b)] : E), !₂[L * T / l, Z / b + L * u / (b * l), -(u * Z / b) + L / (b * l)]⟫_ℝ = Z ^ 2 * L / b ^ 2 := by rw [ip3, hL]; field_simp; ring
  have X0 : 0 < Z * L := mul_pos Z0 L0
  refine drop_bounds k (m := 2) (n := 4) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[L, -(b * T * u), -(b * T)]) (w₁ := !₂[0, Z / b, -(u * Z / b)])
    (w₂ := !₂[L * T / l, Z / b + L * u / (b * l), -(u * Z / b) + L / (b * l)])
    (nz (Or.inl L0.ne')) (ne_of_sq (by rw [h11]; positivity)) (ne_of_sq (by rw [h22]; positivity))
    ?_ ?_ ?_ ?_ ?_ ?_ (by rw [h12]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_ ?_ ?_ ?_ ?_
  · rw [ip3]; field_simp; ring
  · rw [ip3, hL]; field_simp; ring
  · rw [y2, ip3, hL]; ring
  · rw [y4, ip3, hL]; ring
  · rw [y2, ip3]; field_simp; ring
  · rw [y4, ip3]; field_simp; rw [hZ, hL]; ring
  · rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
    · fin_cases p
      · change Bd _ _ _ _ _ _ _ (y (q' 0)); rw [y0]
        refine slope 0 (T / l) ?_ ?_ ?_ (by linarith) hl₁ a3 a4 <;> rw [ip3]
        · intro e; apply L0.ne'; linarith
        · rw [ip3]; ring
        · rw [ip3]; field_simp; ring
      · change Bd _ _ _ _ _ _ _ (y (q' 1)); rw [y1]
        have e : 1 * L + b * -(b * T * u) + 0 * -(b * T) = Δ := by rw [hL, hΔ]; ring
        refine slope (Z / Δ) ((Z + L * (u + T) / l) / Δ) ?_ ?_ ?_ b1 b2 b3 b4 <;> rw [ip3]
        · rw [e]; exact Δ0
        · rw [ip3, e]; field_simp; ring
        · rw [ip3, e]; field_simp; ring
      · exact (p0 rfl).elim
      · change Bd _ _ _ _ _ _ _ (y (q' 3)); rw [y3]
        have e : 1 * L + 0 * -(b * T * u) + b * n * -(b * T) = U := by rw [hL, hU, hq]; ring
        refine slope (-(u * n * Z) / U) ((-(u * n * Z) + L * (n + T) / l) / U) ?_ ?_ ?_ d1 d2 d3 d4 <;> rw [ip3]
        · rw [e]; exact U0
        · rw [ip3, e]; field_simp; ring
        · rw [ip3, e]; field_simp; ring
      · exact (p1 rfl).elim
    · rw [Set.mem_singleton_iff.1 hj, fC, smv]
      have e : κ * (1 + a ^ 2) * L + κ * b * -(b * T * u) + κ * -(a * b) * -(b * T) = κ * (Z * (1 + a ^ 2)) := by rw [hZ]; linear_combination (κ * b ^ 2 * T) * (-ht)
      have a1 : 0 < 1 + a ^ 2 := by positivity
      refine slope H H ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
      · rw [e]; exact mul_ne_zero κ0 (mul_ne_zero Z0.ne' a1.ne')
      · rw [ip3, e]; field_simp; linear_combination (-Z) * hH
      · rw [ip3, e]; field_simp; linear_combination (-(Z * l)) * hH + L * ht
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

end CycleOfBlockers
