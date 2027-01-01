import PairTypes.FiveEnd

/-! # Type 2, the tests (064zg, sections 1 and 2): `R(A,B,C)`, `R(B,A,D)`, `R(C,B,D)` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes

namespace PointsBack

/-- The coordinates of section 1: `E = (1, b x, c y)`, `D = (1, b, c V)`. -/
def Two (b c V x y : ℝ) : Prop := 0 < b ∧ 0 < c ∧ c ^ 2 * V = b ^ 2 + c ^ 2 + b ^ 2 * c ^ 2 ∧ ∃ (Y : Type) (u : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (z : Fin 5 → Y) (ax : Fin 3 → Y), Five u F t₀ single z ax ∧
  u (z 0) = !₂[1, 0, 0] ∧ u (z 1) = !₂[1, b, 0] ∧ u (z 2) = !₂[1, 0, c] ∧ u (z 3) = !₂[1, b, c * V] ∧ u (z 4) = !₂[1, b * x, c * y]

theorem nz {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : (!₂[a, b, c] : E) ≠ 0 := fun e => by
  have e0 := congrArg (fun v : E => v 0) e; have e1 := congrArg (fun v : E => v 1) e; have e2 := congrArg (fun v : E => v 2) e; simp at e0 e1 e2
  rcases h with h | h | h; exacts [h e0, h e1, h e2]

theorem Two.bc {b c V x y : ℝ} (h : Two b c V x y) : 2 ≤ b * c := by
  obtain ⟨hb, hc, hV, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -⟩ := axes k hb hc y0 y1 y2
  refine le_of_mul_le_mul_right ?_ t0; have := sq_nonneg (t - 1); linarith

theorem Two.V0 {b c V x y : ℝ} (h : Two b c V x y) : 1 + b ^ 2 < V := by
  obtain ⟨hb, hc, hV, -⟩ := h
  have c2 := pow_pos hc 2; have b2 := pow_pos hb 2
  refine lt_of_mul_lt_mul_left (?_ : c ^ 2 * _ < c ^ 2 * _) c2.le; linarith

theorem scale {m : ℝ} (m0 : 0 < m) {n l α : ℝ} (h1 : -n ≤ α) (h2 : α ≤ l) {u v : ℝ} (e1 : v = m * u ^ 2) (e2 : α * v = α * (m * u ^ 2)) (u0 : u ≠ 0) : -n * v ≤ α * v ∧ α * v ≤ l * v := by
  have : 0 ≤ v := by rw [e1]; positivity
  exact ⟨mul_le_mul_of_nonneg_right h1 this, mul_le_mul_of_nonneg_right h2 this⟩

/-- **First test**: drop `A`, `B`. -/
theorem Two.ab {b c V x y : ℝ} (h : Two b c V x y) (f0 : y ≠ 0) (p l : ℝ) (p0 : 0 ≤ p) (l0 : 0 ≤ l) (pl : b ^ 2 * (p * l) < c ^ 2) (h1 : 1 ≤ p * V) (h2 : 1 ≤ l * (1 + b ^ 2))
    (h3 : x * y ≤ p * y ^ 2) (h4 : (x - 1) * y ≤ p * y ^ 2) (h5 : -l * y ^ 2 ≤ x * y) (h6 : -((1 + b ^ 2) * l) * y ^ 2 ≤ (x - 1) * y) : False := by
  have V1 := h.V0
  obtain ⟨hb, hc, hV, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  have b2 := pow_pos hb 2; have c2 := pow_pos hc 2
  have V0 : 0 < V := by linarith
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have hbc := mul_pos hb hc
  have D2 : 0 < b ^ 2 * c ^ 2 := by positivity
  have pl0 := mul_nonneg p0 l0
  have q1 := mul_lt_mul_of_pos_left pl H0
  refine drop_bounds k (m := 0) (n := 1) (by decide) (G := ∅) Set.subsingleton_empty (fun j h => h.elim) (Or.inr ⟨by decide, by decide⟩) (N := !₂[0, 0, b]) (w₁ := !₂[0, c, 0]) (w₂ := !₂[-(b * c), c, 0])
    (nz (Or.inr (Or.inr hb.ne'))) (nz (Or.inr (Or.inl hc.ne'))) (nz (Or.inr (Or.inl hc.ne')))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [ip3]; linarith) p l p ((1 + b ^ 2) * l) p0 p0 ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right pl c2; have : 0 < c ^ 2 * (b ^ 2 * c ^ 2) := by positivity
                                                                  linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right q1 c2; linarith)
  rintro a (⟨q, p0', p1, rfl⟩ | ⟨j, h, -⟩)
  · fin_cases q
    · exact (p0' rfl).elim
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (u (z 2)); rw [y2]; unfold Bd; rw [ip3, ip3, ip3]
      have a1 := mul_nonneg l0 D2.le; have a2 := mul_nonneg p0 D2.le; have a3 := mul_le_mul_of_nonneg_right h2 D2.le
      refine ⟨by simpa using ⟨hc.ne', hb.ne'⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
    · change Bd _ _ _ _ _ _ _ (u (z 3)); rw [y3]; unfold Bd; rw [ip3, ip3, ip3]
      have D3 : 0 < b ^ 2 * c ^ 2 * V := by positivity
      have a1 := mul_nonneg l0 (mul_pos D3 V0).le; have a2 := mul_nonneg p0 (mul_pos D3 V0).le; have a3 := mul_le_mul_of_nonneg_right h1 D3.le; have a4 := mul_nonneg b2.le a1
      refine ⟨by simpa using ⟨⟨hc.ne', V0.ne'⟩, hb.ne'⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
    · change Bd _ _ _ _ _ _ _ (u (z 4)); rw [y4]; unfold Bd; rw [ip3, ip3, ip3]
      have a3 := mul_le_mul_of_nonneg_right h3 D2.le; have a4 := mul_le_mul_of_nonneg_right h4 D2.le; have a5 := mul_le_mul_of_nonneg_right h5 D2.le; have a6 := mul_le_mul_of_nonneg_right h6 D2.le
      refine ⟨by simpa using ⟨⟨hc.ne', f0⟩, hb.ne'⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
  · exact h.elim

/-- **Second test**: drop `C`, `D`; `S = 1 + (V-1)x - y > 0`, `W = (1+b²)(1+c²) + V`. -/
theorem Two.cd {b c V x y : ℝ} (h : Two b c V x y) (S0 : 0 < 1 + (V - 1) * x - y) (n₁ n₂ l : ℝ) (l0 : 0 ≤ l) (h1 : 1 ≤ n₁) (h2 : (1 + b ^ 2) * (1 + c ^ 2) + V ≤ n₂)
    (e1 : -n₁ * (1 + (V - 1) * x - y) ≤ x + y - 1) (e2 : x + y - 1 ≤ l * (1 + (V - 1) * x - y))
    (e3 : -n₂ * (1 + (V - 1) * x - y) ≤ (1 + b ^ 2) * (1 + c ^ 2) * x + y - ((1 + b ^ 2) * (1 + c ^ 2) + V)) (e4 : (1 + b ^ 2) * (1 + c ^ 2) * x + y - ((1 + b ^ 2) * (1 + c ^ 2) + V) ≤ (1 + b ^ 2) * (1 + c ^ 2) * l * (1 + (V - 1) * x - y))
    (c11 : n₁ * l * (V - 1) < 1) (c22 : n₂ * l * ((1 + b ^ 2) * (V - 1)) < 1 + b ^ 2 + c ^ 2 * V ^ 2) (c12 : n₁ * l * ((1 + b ^ 2) ^ 2 * (1 + c ^ 2) * (V - 1)) < 1 + b ^ 2 + c ^ 2 * V ^ 2) : False := by
  have V1 := h.V0
  obtain ⟨hb, hc, hV, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, -, κ, κ0, hf⟩ := axes k hb hc y0 y1 y2
  have b2 := pow_pos hb 2; have c2 := pow_pos hc 2
  have V0 : 0 < V := by linarith
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have hbc := mul_pos hb hc
  have D2 : 0 < b ^ 2 * c ^ 2 := by positivity
  have V' : 0 < V - 1 := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + (V - 1) * x - y := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (1 + b ^ 2) * (1 + c ^ 2) + V := ⟨_, rfl⟩
  have HJ := mul_pos H0 J0
  have W0 : 0 < W := by linarith
  rw [← hS] at S0 e1 e2 e3 e4; rw [← hW] at h2 e3 e4
  have n10 : 0 < n₁ := by linarith
  have n20 : 0 < n₂ := by linarith
  have cV : c ^ 2 * (V - 1) = b ^ 2 * (1 + c ^ 2) := by linarith
  have eJ : (1 + b ^ 2) * (1 + c ^ 2) = 1 + c ^ 2 * V := by linarith
  have w12 : b ^ 2 * c ^ 2 * W + c ^ 2 * ((1 + b ^ 2) * (1 + c ^ 2)) + b ^ 2 = (1 + b ^ 2) * (1 + c ^ 2) * (c ^ 2 * V) := by rw [hW]; linear_combination (-(1 + b ^ 2) * (1 + c ^ 2) + b ^ 2) * hV
  have w22 : b ^ 2 * c ^ 2 * W ^ 2 + c ^ 2 * ((1 + b ^ 2) * (1 + c ^ 2)) ^ 2 + b ^ 2 = (1 + b ^ 2 + c ^ 2 * V ^ 2) * (c ^ 2 * V * (1 + c ^ 2)) := by
    have e : b ^ 2 = (c ^ 2 * V - c ^ 2) / (1 + c ^ 2) := by field_simp; linarith
    rw [hW, e]; field_simp; ring
  have N2 : b ^ 2 * c ^ 2 + (c * (V - 1)) ^ 2 + b ^ 2 = c ^ 2 * V * (V - 1) := by linear_combination (-1 : ℝ) * cV
  have w11 : b ^ 2 * c ^ 2 + c ^ 2 + b ^ 2 = c ^ 2 * V := by linarith
  have cVp : 0 < c ^ 2 * V := by positivity
  refine drop_bounds k (m := 2) (n := 3) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[b * c, c * (V - 1), -b]) (w₁ := !₂[-(b * c), c, b]) (w₂ := !₂[-(b * c * W), c * ((1 + b ^ 2) * (1 + c ^ 2)), b])
    (nz (Or.inl hbc.ne')) (nz (Or.inr (Or.inr hb.ne'))) (nz (Or.inr (Or.inr hb.ne')))
    (by rw [ip3]; linear_combination cV) (by rw [ip3, hW]; linear_combination ((1 + b ^ 2) * (1 + c ^ 2)) * cV - b ^ 2 * hV) (by rw [y2, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y2, ip3]; ring) (by rw [y3, ip3, hW]; ring)
    (by rw [ip3]; have : 0 < (1 + b ^ 2) * (1 + c ^ 2) * (c ^ 2 * V) := by positivity
        linarith) l n₁ ((1 + b ^ 2) * (1 + c ^ 2) * l) n₂ l0 (by positivity) ?_ ?_ ?_ ?_ ?_
  rotate_left
  · rw [ip3, ip3]
    have := mul_lt_mul_of_pos_right c11 cVp
    have e : n₁ * l * (b * c * (b * c) + c * (V - 1) * (c * (V - 1)) + -b * -b) = n₁ * l * (V - 1) * (c ^ 2 * V) := by linear_combination (n₁ * l) * N2
    rw [e]; linarith
  · rw [ip3, ip3]
    have := mul_lt_mul_of_pos_right c22 (mul_pos cVp J0)
    have e : n₂ * ((1 + b ^ 2) * (1 + c ^ 2) * l) * (b * c * (b * c) + c * (V - 1) * (c * (V - 1)) + -b * -b) = n₂ * l * ((1 + b ^ 2) * (V - 1)) * (c ^ 2 * V * (1 + c ^ 2)) := by linear_combination (n₂ * ((1 + b ^ 2) * (1 + c ^ 2) * l)) * N2
    rw [e]; linarith
  · rw [ip3, ip3, ip3, ip3]
    have := mul_lt_mul_of_pos_right c12 (mul_pos (mul_pos cVp cVp) J0)
    have e : n₁ * ((1 + b ^ 2) * (1 + c ^ 2) * l) * (b * c * (b * c) + c * (V - 1) * (c * (V - 1)) + -b * -b) * (-(b * c) * -(b * c * W) + c * (c * ((1 + b ^ 2) * (1 + c ^ 2))) + b * b) = n₁ * l * ((1 + b ^ 2) ^ 2 * (1 + c ^ 2) * (V - 1)) * (c ^ 2 * V * (c ^ 2 * V) * (1 + c ^ 2)) := by
      rw [show b * c * (b * c) + c * (V - 1) * (c * (V - 1)) + -b * -b = c ^ 2 * V * (V - 1) by rw [← N2]; ring, show -(b * c) * -(b * c * W) + c * (c * ((1 + b ^ 2) * (1 + c ^ 2))) + b * b = (1 + b ^ 2) * (1 + c ^ 2) * (c ^ 2 * V) by rw [← w12]; ring]; ring
    have e' : (-(b * c) * -(b * c) + c * c + b * b) * (-(b * c * W) * -(b * c * W) + c * ((1 + b ^ 2) * (1 + c ^ 2)) * (c * ((1 + b ^ 2) * (1 + c ^ 2))) + b * b) = c ^ 2 * V * ((1 + b ^ 2 + c ^ 2 * V ^ 2) * (c ^ 2 * V * (1 + c ^ 2))) := by rw [← w22, ← w11]; ring
    rw [e, e']; linarith
  · rw [ip3, ip3, ip3, ip3]
    have := mul_lt_mul_of_pos_right c22 (mul_pos (mul_pos cVp cVp) J0)
    have e : n₂ * l * (b * c * (b * c) + c * (V - 1) * (c * (V - 1)) + -b * -b) * (-(b * c) * -(b * c * W) + c * (c * ((1 + b ^ 2) * (1 + c ^ 2))) + b * b) = n₂ * l * ((1 + b ^ 2) * (V - 1)) * (c ^ 2 * V * (c ^ 2 * V) * (1 + c ^ 2)) := by
      rw [show b * c * (b * c) + c * (V - 1) * (c * (V - 1)) + -b * -b = c ^ 2 * V * (V - 1) by rw [← N2]; ring, show -(b * c) * -(b * c * W) + c * (c * ((1 + b ^ 2) * (1 + c ^ 2))) + b * b = (1 + b ^ 2) * (1 + c ^ 2) * (c ^ 2 * V) by rw [← w12]; ring]; ring
    have e' : (-(b * c) * -(b * c) + c * c + b * b) * (-(b * c * W) * -(b * c * W) + c * ((1 + b ^ 2) * (1 + c ^ 2)) * (c * ((1 + b ^ 2) * (1 + c ^ 2))) + b * b) = c ^ 2 * V * ((1 + b ^ 2 + c ^ 2 * V ^ 2) * (c ^ 2 * V * (1 + c ^ 2))) := by rw [← w22, ← w11]; ring
    rw [e, e']; linarith
  -- slopes from `u = N·a`, `w₁·a = s₁`, `w₂·a = s₂`
  have mk : ∀ v : E, ∀ m s s₁ s₂ : ℝ, 0 < m → 0 < s → ⟪v, !₂[b * c, c * (V - 1), -b]⟫_ℝ = m * s → ⟪v, !₂[-(b * c), c, b]⟫_ℝ = m * s₁ → ⟪v, !₂[-(b * c * W), c * ((1 + b ^ 2) * (1 + c ^ 2)), b]⟫_ℝ = m * s₂ →
      -n₁ * s ≤ s₁ → s₁ ≤ l * s → -n₂ * s ≤ s₂ → s₂ ≤ (1 + b ^ 2) * (1 + c ^ 2) * l * s → Bd !₂[b * c, c * (V - 1), -b] !₂[-(b * c), c, b] !₂[-(b * c * W), c * ((1 + b ^ 2) * (1 + c ^ 2)), b] l n₁ ((1 + b ^ 2) * (1 + c ^ 2) * l) n₂ v := by
    intro v m s s₁ s₂ m0 s0 g1 g2 g3 i1 i2 i3 i4
    have M := mul_pos (pow_pos m0 2) s0
    have j1 := mul_le_mul_of_nonneg_left i1 M.le; have j2 := mul_le_mul_of_nonneg_left i2 M.le; have j3 := mul_le_mul_of_nonneg_left i3 M.le; have j4 := mul_le_mul_of_nonneg_left i4 M.le
    unfold Bd; rw [g1, g2, g3]; refine ⟨by positivity, ?_, ?_, ?_, ?_⟩ <;> linarith
  have lJ : 0 ≤ (1 + b ^ 2) * (1 + c ^ 2) * l := by positivity
  rintro a (⟨q, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases q
    · refine mk _ (b * c) 1 (-1) (-W) hbc one_pos ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪u (z 0), _⟫_ℝ = _; rw [y0, ip3]; ring)
    · refine mk _ (b * c) V 0 (-V) hbc V0 ?_ ?_ ?_ (by have := mul_pos n10 V0; linarith) (by have := mul_nonneg l0 V0.le; linarith) (by have := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ n₂) V0.le; linarith) (by have := mul_nonneg lJ V0.le; linarith) <;> (change ⟪u (z 1), _⟫_ℝ = _; rw [y1, ip3]; (try rw [hW]); ring)
    · exact (p0' rfl).elim
    · exact (p1 rfl).elim
    · refine mk _ (b * c) S (x + y - 1) ((1 + b ^ 2) * (1 + c ^ 2) * x + y - W) hbc S0 ?_ ?_ ?_ e1 e2 e3 e4 <;> (change ⟪u (z 4), _⟫_ℝ = _; rw [y4, ip3]; (try rw [hS]); (try rw [hW]); ring)
  · rw [Set.mem_singleton_iff.1 hj, hf]
    -- `f_C = (ct, 1, -t)`
    have bt := mul_pos hb t0
    have cb : c ≤ b * t * c ^ 2 := by have : b * t * c ^ 2 = c * (1 + t ^ 2) := by rw [← tt]; ring
                                      rw [this]; have := mul_pos hc (pow_pos t0 2); linarith
    have cW : c * ((1 + b ^ 2) * (1 + c ^ 2)) ≤ b * t * (c ^ 2 * W) := by
      have g1 := mul_le_mul_of_nonneg_right cb W0.le; have g2 : c * ((1 + b ^ 2) * (1 + c ^ 2)) ≤ c * W := mul_le_mul_of_nonneg_left (by linarith) hc.le; linarith
    have hs : 0 < b * t * (1 + c ^ 2) + c * (V - 1) := by positivity
    have pc := mul_pos hc V'
    have hc' := mul_pos hc HJ
    have key := mk !₂[c * t, 1, -t] 1 (b * t * (1 + c ^ 2) + c * (V - 1)) (c - b * t * (1 + c ^ 2)) (c * ((1 + b ^ 2) * (1 + c ^ 2)) - b * t * (c ^ 2 * W + 1)) one_pos hs (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
      (by have := mul_le_mul_of_nonneg_right h1 hs.le; linarith) (by have := mul_nonneg l0 hs.le; linarith)
      (by have := mul_le_mul_of_nonneg_right h2 hs.le; have g1 := mul_pos W0 pc; have g2 := mul_pos bt (by linarith : 0 < W - 1); linarith) (by have := mul_nonneg lJ hs.le; linarith)
    obtain ⟨g0, g1, g2, g3, g4⟩ := key
    unfold Bd; simp only [real_inner_smul_left]
    have κ2 : 0 ≤ κ ^ 2 := by positivity
    have g1 := mul_le_mul_of_nonneg_left g1 κ2; have g2 := mul_le_mul_of_nonneg_left g2 κ2; have g3 := mul_le_mul_of_nonneg_left g3 κ2; have g4 := mul_le_mul_of_nonneg_left g4 κ2
    refine ⟨mul_ne_zero κ0 g0, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Third test**: drop `B`, `D`. -/
theorem Two.bd {b c V x y : ℝ} (h : Two b c V x y) (x1 : x ≠ 1) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (h1 : 1 ≤ n₁) (h2 : V ≤ l₂) (h3 : b ^ 2 ≤ n₂)
    (e1 : -n₁ * (x - 1) ^ 2 ≤ y * (x - 1)) (e2 : y * (x - 1) ≤ l₁ * (x - 1) ^ 2) (e3 : -n₂ * (x - 1) ^ 2 ≤ ((1 + b ^ 2) * y - V * (1 + b ^ 2 * x)) * (x - 1)) (e4 : ((1 + b ^ 2) * y - V * (1 + b ^ 2 * x)) * (x - 1) ≤ l₂ * (x - 1) ^ 2)
    (c11 : n₁ * l₁ * (c ^ 2 * (1 + b ^ 2)) < b ^ 2) (c22 : n₂ * l₂ * c ^ 2 < b ^ 2 * (1 + b ^ 2 + c ^ 2 * V ^ 2)) (c12 : n₁ * l₂ * (c ^ 2 * (1 + b ^ 2)) < b ^ 2 * (1 + b ^ 2 + c ^ 2 * V ^ 2)) (c21 : n₂ * l₁ * (c ^ 2 * (1 + b ^ 2)) < b ^ 2 * (1 + b ^ 2 + c ^ 2 * V ^ 2)) : False := by
  have V1 := h.V0
  obtain ⟨hb, hc, hV, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, ⟨κ, κ0, hf⟩, -⟩ := axes k hb hc y0 y1 y2
  have b2 := pow_pos hb 2; have c2 := pow_pos hc 2
  have V0 : 0 < V := by linarith
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have hbc := mul_pos hb hc
  have D2 : 0 < b ^ 2 * c ^ 2 := by positivity
  have bH := mul_pos b2 H0
  refine drop_bounds k (m := 1) (n := 3) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[-(b * c), c, 0]) (w₁ := !₂[0, 0, b]) (w₂ := !₂[-(b * c * V), -(b ^ 2 * c * V), b * (1 + b ^ 2)])
    (nz (Or.inr (Or.inl hc.ne'))) (nz (Or.inr (Or.inr hb.ne'))) (nz (Or.inr (Or.inr (by positivity))))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ (by linarith) ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_right c22 H0; linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c12 bH; linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c21 bH; linarith)
  have n10 : 0 < n₁ := by linarith
  have n20 : 0 < n₂ := by linarith
  have l20 : 0 < l₂ := by linarith
  have a1 := mul_le_mul_of_nonneg_right h1 D2.le; have a2 := mul_le_mul_of_nonneg_right h2 D2.le; have a3 := mul_nonneg hl₁ D2.le; have a4 := mul_pos n20 D2; have a5 := mul_pos V0 D2; have a7 := mul_pos b2 D2
  rintro a (⟨q, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases q
    · change Bd _ _ _ _ _ _ _ (u (z 0)); rw [y0]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨by simpa using ⟨hb.ne', hc.ne'⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (p0' rfl).elim
    · change Bd _ _ _ _ _ _ _ (u (z 2)); rw [y2]; unfold Bd; rw [ip3, ip3, ip3]
      have a6 := mul_pos (by linarith : 0 < V - (1 + b ^ 2)) D2
      refine ⟨by simpa using ⟨hb.ne', hc.ne'⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (u (z 4)); rw [y4]; unfold Bd; rw [ip3, ip3, ip3]
      have e1 := mul_le_mul_of_nonneg_right e1 D2.le; have e2 := mul_le_mul_of_nonneg_right e2 D2.le; have e3 := mul_le_mul_of_nonneg_right e3 D2.le; have e4 := mul_le_mul_of_nonneg_right e4 D2.le
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have : b * c * (x - 1) ≠ 0 := mul_ne_zero hbc.ne' (sub_ne_zero.2 x1)
        intro e; exact this (by linarith)
      all_goals linarith
  · rw [Set.mem_singleton_iff.1 hj, hf]; unfold Bd; simp only [real_inner_smul_left, ip3]
    have tb : t ≤ b * c := by refine le_of_mul_le_mul_right ?_ t0; linarith
    have K : 0 < κ ^ 2 * (c * (1 + b ^ 2)) := by positivity
    have g1 := mul_le_mul_of_nonneg_left tb (mul_pos K hb).le
    have g2 := mul_le_mul_of_nonneg_left tb (mul_pos (mul_pos K hb) H0).le
    have K2 : 0 < κ ^ 2 * (c * (1 + b ^ 2)) ^ 2 := by positivity
    have g3 := mul_le_mul_of_nonneg_right h1 K2.le; have g4 := mul_le_mul_of_nonneg_right h3 K2.le; have g5 := mul_nonneg hl₁ K2.le; have g6 := mul_pos l20 K2
    have g7 := mul_pos (mul_pos K hb) t0; have g8 := mul_pos g7 H0; have g9 := mul_pos K hc
    refine ⟨mul_ne_zero κ0 (by have := mul_pos hc H0; intro e; linarith), ?_, ?_, ?_, ?_⟩ <;> linarith

end PointsBack
