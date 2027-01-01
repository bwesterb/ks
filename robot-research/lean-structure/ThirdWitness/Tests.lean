import CycleOfBlockers.Exclude
import SecondInterior.End

/-! # Type 4, the tests (064zk, sections 1 and 2): `R(A;B,C)`, `R(B;A,D)`, `R(C;D,E)` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior

namespace ThirdWitness

/-- The coordinates of section 1 without the third right angle: `D = (1, b, c V)`, `E = (1, b x, c y)`. -/
def Cor (b c V x y : ℝ) : Prop := 0 < b ∧ 0 < c ∧ ∃ (Y : Type) (u : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (z : Fin 5 → Y) (ax : Fin 3 → Y), Five u F t₀ single z ax ∧
  u (z 0) = !₂[1, 0, 0] ∧ u (z 1) = !₂[1, b, 0] ∧ u (z 2) = !₂[1, 0, c] ∧ u (z 3) = !₂[1, b, c * V] ∧ u (z 4) = !₂[1, b * x, c * y]

theorem Cor.bc {b c V x y : ℝ} (h : Cor b c V x y) : 2 ≤ b * c ∧ V ≠ 0 ∧ 1 + c ^ 2 * y ≠ 0 ∧ 1 + c ^ 2 * V ≠ 0 ∧ 1 + b ^ 2 * x ≠ 0 := by
  obtain ⟨hb, hc, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -⟩ := axes k hb hc y0 y1 y2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ t0; have := sq_nonneg (t - 1); linarith
  · rintro rfl; rw [mul_zero] at y3; exact k.sys.rays.not_parallel (z 1) (z 3) (k.inj _ _ (by decide)) 1 (by rw [y1, y3, one_smul])
  · have := k.non 2 4 (by decide)
    rw [y2, y4, ip3] at this; intro e; exact this (by linarith)
  · have := k.non 2 3 (by decide)
    rw [y2, y3, ip3] at this; intro e; exact this (by linarith)
  · have := k.non 1 4 (by decide)
    rw [y1, y4, ip3] at this; intro e; exact this (by linarith)

/-- **Test A, B**, without a prescribed axis (064zj, section 1). -/
theorem Cor.ab {b c V x y : ℝ} (h : Cor b c V x y) (V0 : V ≠ 0) (f0 : y ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (h1 : 1 ≤ n₂)
    (d1 : -n₁ * V ^ 2 ≤ V) (d2 : V ≤ l₁ * V ^ 2) (e1 : -n₁ * y ^ 2 ≤ x * y) (e2 : x * y ≤ l₁ * y ^ 2) (e3 : -n₂ * y ^ 2 ≤ (x - 1) * y) (e4 : (x - 1) * y ≤ l₂ * y ^ 2)
    (c11 : n₁ * l₁ * b ^ 2 < c ^ 2) (c22 : n₂ * l₂ * b ^ 2 < c ^ 2 * (1 + b ^ 2)) (c12 : n₁ * l₂ * b ^ 2 < c ^ 2 * (1 + b ^ 2)) (c21 : n₂ * l₁ * b ^ 2 < c ^ 2 * (1 + b ^ 2)) : False := by
  obtain ⟨hb, hc, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  have b2 := pow_pos hb 2; have c2 := pow_pos hc 2
  have hbc := mul_pos hb hc
  refine drop_bounds k (m := 0) (n := 1) (by decide) (G := ∅) Set.subsingleton_empty (fun j h => h.elim) (Or.inr ⟨by decide, by decide⟩) (N := !₂[0, 0, b]) (w₁ := !₂[0, c, 0]) (w₂ := !₂[-(b * c), c, 0])
    (nz (Or.inr (Or.inr hb.ne'))) (nz (Or.inr (Or.inl hc.ne'))) (nz (Or.inr (Or.inl hc.ne')))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c12 c2; linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c21 c2; linarith)
  rintro a (⟨q, p0', p1, rfl⟩ | ⟨j, h, -⟩)
  · fin_cases q
    · exact (p0' rfl).elim
    · exact (p1 rfl).elim
    · refine mkBd (m := b * c) (s := 1) (s₁ := 0) (s₂ := -1) hbc.ne' one_ne_zero ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪u (z 2), _⟫_ℝ = _; rw [y2, ip3]; ring)
    · refine mkBd (m := b * c) (s := V) (s₁ := 1) (s₂ := 0) hbc.ne' V0 ?_ ?_ ?_ (by linarith) (by linarith) (by have := mul_nonneg (by linarith : 0 ≤ n₂) (sq_nonneg V); linarith) (by have := mul_nonneg hl₂ (sq_nonneg V); linarith) <;> (change ⟪u (z 3), _⟫_ℝ = _; rw [y3, ip3]; ring)
    · refine mkBd (m := b * c) (s := y) (s₁ := x) (s₂ := x - 1) hbc.ne' f0 ?_ ?_ ?_ e1 e2 e3 e4 <;> (change ⟪u (z 4), _⟫_ℝ = _; rw [y4, ip3]; ring)
  · exact h.elim

/-- **Test B, D.** -/
theorem Cor.bd {b c V x y : ℝ} (h : Cor b c V x y) (x1 : x ≠ 1) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (h1 : 1 ≤ n₁) (h2 : V ≤ l₂) (h3 : b ^ 2 ≤ n₂) (h4 : 1 + b ^ 2 - V ≤ n₂)
    (e1 : -n₁ * (x - 1) ^ 2 ≤ y * (x - 1)) (e2 : y * (x - 1) ≤ l₁ * (x - 1) ^ 2) (e3 : -n₂ * (x - 1) ^ 2 ≤ ((1 + b ^ 2) * y - V * (1 + b ^ 2 * x)) * (x - 1)) (e4 : ((1 + b ^ 2) * y - V * (1 + b ^ 2 * x)) * (x - 1) ≤ l₂ * (x - 1) ^ 2)
    (c11 : n₁ * l₁ * (c ^ 2 * (1 + b ^ 2)) < b ^ 2) (c22 : n₂ * l₂ * c ^ 2 < b ^ 2 * (1 + b ^ 2 + c ^ 2 * V ^ 2)) (c12 : n₁ * l₂ * (c ^ 2 * (1 + b ^ 2)) < b ^ 2 * (1 + b ^ 2 + c ^ 2 * V ^ 2)) (c21 : n₂ * l₁ * (c ^ 2 * (1 + b ^ 2)) < b ^ 2 * (1 + b ^ 2 + c ^ 2 * V ^ 2)) : False := by
  obtain ⟨hb, hc, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, ⟨κ, κ0, hf⟩, -⟩ := axes k hb hc y0 y1 y2
  have b2 := pow_pos hb 2; have c2 := pow_pos hc 2
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have hbc := mul_pos hb hc
  have bH := mul_pos b2 H0
  have n20 : 0 < n₂ := by linarith
  refine drop_bounds k (m := 1) (n := 3) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[-(b * c), c, 0]) (w₁ := !₂[0, 0, b]) (w₂ := !₂[-(b * c * V), -(b ^ 2 * c * V), b * (1 + b ^ 2)])
    (nz (Or.inr (Or.inl hc.ne'))) (nz (Or.inr (Or.inr hb.ne'))) (nz (Or.inr (Or.inr (by positivity))))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_right c22 H0; linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c12 bH; linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c21 bH; linarith)
  rintro a (⟨q, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases q
    · refine mkBd (m := -(b * c)) (s := 1) (s₁ := 0) (s₂ := V) (neg_ne_zero.2 hbc.ne') one_ne_zero ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪u (z 0), _⟫_ℝ = _; rw [y0, ip3]; ring)
    · exact (p0' rfl).elim
    · refine mkBd (m := -(b * c)) (s := 1) (s₁ := -1) (s₂ := V - (1 + b ^ 2)) (neg_ne_zero.2 hbc.ne') one_ne_zero ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪u (z 2), _⟫_ℝ = _; rw [y2, ip3]; ring)
    · exact (p1 rfl).elim
    · refine mkBd (m := b * c) (s := x - 1) (s₁ := y) (s₂ := (1 + b ^ 2) * y - V * (1 + b ^ 2 * x)) hbc.ne' (sub_ne_zero.2 x1) ?_ ?_ ?_ e1 e2 e3 e4 <;> (change ⟪u (z 4), _⟫_ℝ = _; rw [y4, ip3]; ring)
  · rw [Set.mem_singleton_iff.1 hj, hf]
    have tb : t ≤ b * c := by refine le_of_mul_le_mul_right ?_ t0; linarith
    have cH := mul_pos hc H0
    have g1 := mul_le_mul_of_nonneg_left tb hb.le
    have g2 := mul_pos hb t0
    have g3 := mul_le_mul_of_nonneg_right h1 (mul_pos cH cH).le
    have g4 := mul_le_mul_of_nonneg_right h3 (mul_pos cH cH).le
    have g5 := mul_le_mul_of_nonneg_left g1 cH.le
    have g6 := mul_le_mul_of_nonneg_left g5 H0.le
    have g7 := mul_pos g2 cH
    have g8 := mul_pos g7 H0
    have g9 := mul_pos (mul_pos hc hc) H0
    refine mkBd (m := κ) (s := -(c * (1 + b ^ 2))) (s₁ := b * t) (s₂ := b * t * (1 + b ^ 2)) κ0 (neg_ne_zero.2 cH.ne') ?_ ?_ ?_ (by linarith) (by have := mul_nonneg hl₁ (mul_pos cH cH).le; linarith) (by linarith) (by have := mul_nonneg hl₂ (mul_pos cH cH).le; linarith) <;> (rw [real_inner_smul_left, ip3]; ring)

/-- The third right angle: `b² = c² l`, `x = (1-V) n`, `y = 1 + (1+c²) l n`. -/
def Fou (b c V l n : ℝ) : Prop := b ^ 2 = c ^ 2 * l ∧ Cor b c V ((1 - V) * n) (1 + (1 + c ^ 2) * l * n)

/-- **Test C, E**, for `V < 1`; `s = 1 + b² n`, `q = J y + L x`, where `J = 1+c²`, `L = 1-V`. The second column is multiplied by `J s`. -/
theorem Fou.ce {b c V l n : ℝ} (h : Fou b c V l n) (V1 : V < 1) (n0 : n ≠ 0) (s q : ℝ) (hs : s = 1 + b ^ 2 * n) (s0 : s ≠ 0) (hq : q = (1 + c ^ 2) * (1 + (1 + c ^ 2) * l * n) + (1 - V) ^ 2 * n)
    (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (a1 : 1 ≤ l₁ * (1 - V)) (a0 : 0 ≤ n₁) (b1 : -n₁ * ((1 + c ^ 2) * l + (1 - V)) ≤ V) (b2 : V ≤ l₁ * ((1 + c ^ 2) * l + (1 - V)))
    (A1 : -n₂ * (1 - V) ≤ s * q) (A2 : s * q ≤ l₂ * (1 - V)) (B1 : -n₂ * ((1 + c ^ 2) * l + (1 - V)) ≤ s * (q - (1 - V) * ((1 + c ^ 2) * s))) (B2 : s * (q - (1 - V) * ((1 + c ^ 2) * s)) ≤ l₂ * ((1 + c ^ 2) * l + (1 - V)))
    (D1 : -n₂ ≤ s * (n * (1 + c ^ 2 * V))) (D2 : s * (n * (1 + c ^ 2 * V)) ≤ l₂) (F1 : (1 + c ^ 2) * s ^ 2 ≤ l₂ * (1 - V)) (F2 : -n₂ * ((1 + c ^ 2) * l + (1 - V)) ≤ (1 + c ^ 2) * s ^ 2 * V) (n20 : 0 ≤ n₂)
    (c11 : n₁ * l₁ * ((1 + c ^ 2) * l) < 1) (c22 : n₂ * l₂ * l < s ^ 2 * (1 + b ^ 2 * ((1 - V) * n) ^ 2 + c ^ 2 * (1 + (1 + c ^ 2) * l * n) ^ 2))
    (c12 : n₁ * l₂ * ((1 + c ^ 2) * l) < 1 + b ^ 2 * ((1 - V) * n) ^ 2 + c ^ 2 * (1 + (1 + c ^ 2) * l * n) ^ 2) (c21 : n₂ * l₁ * ((1 + c ^ 2) * l) < 1 + b ^ 2 * ((1 - V) * n) ^ 2 + c ^ 2 * (1 + (1 + c ^ 2) * l * n) ^ 2) : False := by
  obtain ⟨hB, hb, hc, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, -, κ, κ0, hf⟩ := axes k hb hc y0 y1 y2
  have b2' := pow_pos hb 2; have c2 := pow_pos hc 2
  have l0 : 0 < l := pos_of_mul_pos_right (by rw [← hB]; exact b2') c2.le
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have L0 : 0 < 1 - V := by linarith
  have hbc := mul_pos hb hc
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + b ^ 2 * ((1 - V) * n) ^ 2 + c ^ 2 * (1 + (1 + c ^ 2) * l * n) ^ 2 := ⟨_, rfl⟩
  rw [← hT] at c22 c12 c21
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = 1 - V := ⟨_, rfl⟩
  have hV : V = 1 - L := by linarith
  subst hV
  rw [sub_sub_cancel] at *
  clear hL
  obtain ⟨G, hG⟩ : ∃ G, G = (1 + c ^ 2) * l + L ^ 2 := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  have P0 : 0 < (1 + c ^ 2) * l + L := by positivity
  have s2 : 0 < s ^ 2 := by positivity
  have N2 : b * c * L * (b * c * L) + c * ((1 + c ^ 2) * l) * (c * ((1 + c ^ 2) * l)) + -(b * L) * -(b * L) = c ^ 2 * ((1 + c ^ 2) * l) * G := by rw [hG]; linear_combination (L ^ 2 * (1 + c ^ 2)) * hB
  have w11 : b * c * (b * c) + -(c * L) * -(c * L) + -b * -b = c ^ 2 * G := by rw [hG]; linear_combination (1 + c ^ 2) * hB
  have w12 : b * c * (s * (b * c * q)) + -(c * L) * (s * -(c * L * ((1 + c ^ 2) * s))) + -b * (s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n))) = s ^ 2 * (1 + c ^ 2) * (c ^ 2 * G) := by
    have e : b * c * (s * (b * c * q)) + -(c * L) * (s * -(c * L * ((1 + c ^ 2) * s))) + -b * (s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n))) = b ^ 2 * (s * (c ^ 2 * q + (1 + c ^ 2 - c ^ 2 * L ^ 2 * n))) + c ^ 2 * L ^ 2 * (1 + c ^ 2) * s ^ 2 := by ring
    rw [e, hG, hq, hs, hB]; ring
  have w22 : s * (b * c * q) * (s * (b * c * q)) + s * -(c * L * ((1 + c ^ 2) * s)) * (s * -(c * L * ((1 + c ^ 2) * s))) + s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n)) * (s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n))) = s ^ 2 * (c ^ 2 * G * ((1 + c ^ 2) * T)) := by
    have e : s * (b * c * q) * (s * (b * c * q)) + s * -(c * L * ((1 + c ^ 2) * s)) * (s * -(c * L * ((1 + c ^ 2) * s))) + s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n)) * (s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n))) = s ^ 2 * (b ^ 2 * (c ^ 2 * q ^ 2 + (1 + c ^ 2 - c ^ 2 * L ^ 2 * n) ^ 2) + c ^ 2 * L ^ 2 * (1 + c ^ 2) ^ 2 * s ^ 2) := by ring
    rw [e, hG, hq, hs, hT, hB]; ring
  have Nw : ⟪(!₂[b * c * L, c * ((1 + c ^ 2) * l), -(b * L)] : E), !₂[s * (b * c * q), s * -(c * L * ((1 + c ^ 2) * s)), s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n))]⟫_ℝ = 0 := by
    have e : b * c * L * (s * (b * c * q)) + c * ((1 + c ^ 2) * l) * (s * -(c * L * ((1 + c ^ 2) * s))) + -(b * L) * (s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n))) = b ^ 2 * (s * L * (c ^ 2 * q + (1 + c ^ 2 - c ^ 2 * L ^ 2 * n))) - c ^ 2 * l * (1 + c ^ 2) ^ 2 * L * s ^ 2 := by ring
    rw [ip3, e, hq, hs, hB]; ring
  have Ew : ⟪u (z 4), (!₂[s * (b * c * q), s * -(c * L * ((1 + c ^ 2) * s)), s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n))] : E)⟫_ℝ = 0 := by
    have e : 1 * (s * (b * c * q)) + b * (L * n) * (s * -(c * L * ((1 + c ^ 2) * s))) + c * (1 + (1 + c ^ 2) * l * n) * (s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n))) = b * c * s * (q - L ^ 2 * n * (1 + c ^ 2) * s - (1 + c ^ 2 - c ^ 2 * L ^ 2 * n) * (1 + (1 + c ^ 2) * l * n)) := by ring
    have e' : q - L ^ 2 * n * (1 + c ^ 2) * s - (1 + c ^ 2 - c ^ 2 * L ^ 2 * n) * (1 + (1 + c ^ 2) * l * n) = 0 := by rw [hq, hs, hB]; ring
    rw [y4, ip3, e, e', mul_zero]
  refine drop_bounds k (m := 2) (n := 4) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[b * c * L, c * ((1 + c ^ 2) * l), -(b * L)]) (w₁ := !₂[b * c, -(c * L), -b]) (w₂ := !₂[s * (b * c * q), s * -(c * L * ((1 + c ^ 2) * s)), s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n))])
    (nz (Or.inl (by positivity))) (nz (Or.inl hbc.ne')) (nz (Or.inr (Or.inl (mul_ne_zero s0 (neg_ne_zero.2 (mul_ne_zero (by positivity) (mul_ne_zero J0.ne' s0)))))))
    (by rw [ip3]; linear_combination (L * (1 + c ^ 2)) * hB) Nw (by rw [y2, ip3]; ring) (by rw [y4, ip3]; ring) (by rw [y2, ip3]; ring) Ew
    (by rw [ip3, w12]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_ ?_ ?_ ?_ ?_
  rotate_left
  · rw [ip3, ip3, N2, w11]; have := mul_lt_mul_of_pos_right c11 (mul_pos c2 G0); linarith
  · rw [ip3, ip3, N2, w22]; have := mul_lt_mul_of_pos_right c22 (mul_pos J0 (mul_pos c2 G0)); linarith
  · rw [ip3, ip3, ip3, ip3, N2, w11, w12, w22]; have := mul_lt_mul_of_pos_right c12 (mul_pos (mul_pos s2 J0) (mul_pos (mul_pos c2 G0) (mul_pos c2 G0))); linarith
  · rw [ip3, ip3, ip3, ip3, N2, w11, w12, w22]; have := mul_lt_mul_of_pos_right c21 (mul_pos (mul_pos s2 J0) (mul_pos (mul_pos c2 G0) (mul_pos c2 G0))); linarith
  rintro a (⟨p, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · have g1 := mul_le_mul_of_nonneg_right a1 L0.le; have g2 := mul_le_mul_of_nonneg_right A1 L0.le; have g3 := mul_le_mul_of_nonneg_right A2 L0.le
      have g4 := mul_nonneg a0 (sq_nonneg L)
      refine mkBd (m := b * c) (s := L) (s₁ := 1) (s₂ := s * q) hbc.ne' L0.ne' ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪u (z 0), _⟫_ℝ = _; rw [y0, ip3]; ring)
    · have g1 := mul_le_mul_of_nonneg_right b1 P0.le; have g2 := mul_le_mul_of_nonneg_right b2 P0.le; have g3 := mul_le_mul_of_nonneg_right B1 P0.le; have g4 := mul_le_mul_of_nonneg_right B2 P0.le
      refine mkBd (m := b * c) (s := (1 + c ^ 2) * l + L) (s₁ := 1 - L) (s₂ := s * (q - L * ((1 + c ^ 2) * s))) hbc.ne' P0.ne' ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪u (z 1), _⟫_ℝ = _; rw [y1, ip3]; ring)
    · exact (p0' rfl).elim
    · have g1 := mul_le_mul_of_nonneg_right D1 (mul_pos G0 G0).le; have g2 := mul_le_mul_of_nonneg_right D2 (mul_pos G0 G0).le
      have g3 := mul_nonneg a0 (mul_pos G0 G0).le; have g4 := mul_nonneg hl₁ (mul_pos G0 G0).le
      have e2 : s * (b * c * q) * 1 + s * -(c * L * ((1 + c ^ 2) * s)) * b + s * -(b * (1 + c ^ 2 - c ^ 2 * L ^ 2 * n)) * (c * (1 - L)) = b * c * (s * (n * (1 + c ^ 2 * (1 - L))) * G) := by
        have : q - L * ((1 + c ^ 2) * s) - (1 + c ^ 2 - c ^ 2 * L ^ 2 * n) * (1 - L) = n * (1 + c ^ 2 * (1 - L)) * G := by rw [hG, hq, hs, hB]; ring
        linear_combination (b * c * s) * this
      refine mkBd (m := b * c) (s := G) (s₁ := 0) (s₂ := s * (n * (1 + c ^ 2 * (1 - L))) * G) hbc.ne' G0.ne' ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith)
      · change ⟪u (z 3), _⟫_ℝ = _; rw [y3, ip3, hG]; ring
      · change ⟪u (z 3), _⟫_ℝ = _; rw [y3, ip3]; ring
      · change ⟪u (z 3), _⟫_ℝ = _; rw [y3, ip3]; linarith [e2]
    · exact (p1 rfl).elim
  · rw [Set.mem_singleton_iff.1 hj, hf]
    obtain ⟨P, hP⟩ : ∃ P, P = 1 + t ^ 2 := ⟨_, rfl⟩
    have P1 : 1 ≤ P := by rw [hP]; have := sq_nonneg t; linarith
    have bt : b * c * t = P := by rw [hP]; linarith
    obtain ⟨g, hg⟩ : ∃ g, g = (1 + c ^ 2) * (L * P + b ^ 2) := ⟨_, rfl⟩
    have g0 : 0 < g := by rw [hg]; positivity
    obtain ⟨r, hr⟩ : ∃ r, r = (1 + c ^ 2) * P - c ^ 2 * L := ⟨_, rfl⟩
    have up : r * L ≤ g := by
      have : 0 ≤ (1 + c ^ 2) * b ^ 2 + c ^ 2 * L ^ 2 := by positivity
      rw [hr, hg]; linarith
    have lo : (1 - L) * g ≤ r * ((1 + c ^ 2) * l + L) := by
      have e : r * ((1 + c ^ 2) * l + L) - (1 - L) * g = G * ((1 + c ^ 2) * P - c ^ 2) := by rw [hr, hg, hG, hB]; ring
      have : 0 ≤ G * ((1 + c ^ 2) * P - c ^ 2) := mul_nonneg G0.le (by have := mul_le_mul_of_nonneg_left P1 J0.le; linarith)
      linarith
    have i1 : -n₁ * g ≤ r := by
      refine le_of_mul_le_mul_right ?_ P0; have := mul_le_mul_of_nonneg_right b1 g0.le; linarith
    have i2 : r ≤ l₁ * g := by
      refine le_of_mul_le_mul_right ?_ L0; have := mul_le_mul_of_nonneg_right a1 g0.le; linarith
    have X0 : 0 < (1 + c ^ 2) * s ^ 2 := by positivity
    have i3 : -n₂ * g ≤ (1 + c ^ 2) * s ^ 2 * r := by
      refine le_of_mul_le_mul_right ?_ P0; have := mul_le_mul_of_nonneg_right F2 g0.le; have := mul_le_mul_of_nonneg_left lo X0.le; linarith
    have i4 : (1 + c ^ 2) * s ^ 2 * r ≤ l₂ * g := by
      refine le_of_mul_le_mul_right ?_ L0; have := mul_le_mul_of_nonneg_right F1 g0.le; have := mul_le_mul_of_nonneg_left up X0.le; linarith
    have j1 := mul_le_mul_of_nonneg_right i1 g0.le; have j2 := mul_le_mul_of_nonneg_right i2 g0.le; have j3 := mul_le_mul_of_nonneg_right i3 g0.le; have j4 := mul_le_mul_of_nonneg_right i4 g0.le
    refine mkBd (m := κ / c) (s := g) (s₁ := r) (s₂ := (1 + c ^ 2) * s ^ 2 * r) (div_ne_zero κ0 hc.ne') g0.ne' ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (rw [real_inner_smul_left, ip3, div_mul_eq_mul_div, eq_div_iff hc.ne'])
    · rw [hg]; linear_combination (κ * L * (1 + c ^ 2)) * bt - (κ * (1 + c ^ 2)) * hB
    · rw [hr]; linear_combination (κ * (1 + c ^ 2)) * bt
    · rw [hr, hq, hs]; linear_combination (κ * (1 + b ^ 2 * n) * (c ^ 2 * ((1 + c ^ 2) * (1 + (1 + c ^ 2) * l * n) + L ^ 2 * n) + 1 + c ^ 2 - c ^ 2 * L ^ 2 * n)) * bt - (κ * (1 + b ^ 2 * n) * P * (1 + c ^ 2) ^ 2 * n) * hB

end ThirdWitness
