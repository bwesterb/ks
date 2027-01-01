import PointsBack.Narrow

/-! # Type 3, the tests (064zi, section 1): `R(A,B,C)`, `R(B,A,D)`, `R(C,B,E)` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack

namespace SecondInterior

/-- The coordinates of section 1: `D = (1, b, c V)`, `E = (1, b x, c y)`, `c² y = c² + b²(1+c²) x`. -/
def Thr (b c V x y : ℝ) : Prop := 0 < b ∧ 0 < c ∧ c ^ 2 * y = c ^ 2 + b ^ 2 * (1 + c ^ 2) * x ∧ ∃ (Y : Type) (u : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (z : Fin 5 → Y) (ax : Fin 3 → Y), Five u F t₀ single z ax ∧
  u (z 0) = !₂[1, 0, 0] ∧ u (z 1) = !₂[1, b, 0] ∧ u (z 2) = !₂[1, 0, c] ∧ u (z 3) = !₂[1, b, c * V] ∧ u (z 4) = !₂[1, b * x, c * y]

theorem Thr.bc {b c V x y : ℝ} (h : Thr b c V x y) : 2 ≤ b * c ∧ V ≠ 0 ∧ x ≠ 0 ∧ 1 + b ^ 2 * x ≠ 0 := by
  obtain ⟨hb, hc, hy, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -⟩ := axes k hb hc y0 y1 y2
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ t0; have := sq_nonneg (t - 1); linarith
  · rintro rfl; rw [mul_zero] at y3; exact k.sys.rays.not_parallel (z 1) (z 3) (k.inj _ _ (by decide)) 1 (by rw [y1, y3, one_smul])
  · rintro rfl
    have : y = 1 := by refine mul_left_cancel₀ (pow_pos hc 2).ne' ?_; linarith
    rw [this, mul_zero, mul_one] at y4
    exact k.sys.rays.not_parallel (z 2) (z 4) (k.inj _ _ (by decide)) 1 (by rw [y2, y4, one_smul])
  · have := k.non 1 4 (by decide)
    rw [y1, y4, ip3] at this; intro e; exact this (by linarith)

/-- From a common scale: slopes `s₁/s`, `s₂/s`. -/
theorem mkBd {N w₁ w₂ v : E} {m s s₁ s₂ l₁ n₁ l₂ n₂ : ℝ} (m0 : m ≠ 0) (s0 : s ≠ 0) (g1 : ⟪v, N⟫_ℝ = m * s) (g2 : ⟪v, w₁⟫_ℝ = m * s₁) (g3 : ⟪v, w₂⟫_ℝ = m * s₂)
    (i1 : -n₁ * s ^ 2 ≤ s₁ * s) (i2 : s₁ * s ≤ l₁ * s ^ 2) (i3 : -n₂ * s ^ 2 ≤ s₂ * s) (i4 : s₂ * s ≤ l₂ * s ^ 2) : Bd N w₁ w₂ l₁ n₁ l₂ n₂ v := by
  have M : 0 ≤ m ^ 2 := sq_nonneg m
  have j1 := mul_le_mul_of_nonneg_left i1 M; have j2 := mul_le_mul_of_nonneg_left i2 M; have j3 := mul_le_mul_of_nonneg_left i3 M; have j4 := mul_le_mul_of_nonneg_left i4 M
  unfold Bd; rw [g1, g2, g3]; refine ⟨mul_ne_zero m0 s0, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Test A, B**, without a prescribed axis (064zj, section 1). -/
theorem Thr.ab {b c V x y : ℝ} (h : Thr b c V x y) (f0 : y ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (h1 : 1 ≤ n₂)
    (d1 : -n₁ * V ^ 2 ≤ V) (d2 : V ≤ l₁ * V ^ 2) (e1 : -n₁ * y ^ 2 ≤ x * y) (e2 : x * y ≤ l₁ * y ^ 2) (e3 : -n₂ * y ^ 2 ≤ (x - 1) * y) (e4 : (x - 1) * y ≤ l₂ * y ^ 2)
    (c11 : n₁ * l₁ * b ^ 2 < c ^ 2) (c22 : n₂ * l₂ * b ^ 2 < c ^ 2 * (1 + b ^ 2)) (c12 : n₁ * l₂ * b ^ 2 < c ^ 2 * (1 + b ^ 2)) (c21 : n₂ * l₁ * b ^ 2 < c ^ 2 * (1 + b ^ 2)) : False := by
  have V0 := h.bc.2.1
  obtain ⟨hb, hc, hy, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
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
theorem Thr.bd {b c V x y : ℝ} (h : Thr b c V x y) (x1 : x ≠ 1) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (h1 : 1 ≤ n₁) (h2 : V ≤ l₂) (h3 : b ^ 2 ≤ n₂) (h4 : 1 + b ^ 2 - V ≤ n₂)
    (e1 : -n₁ * (x - 1) ^ 2 ≤ y * (x - 1)) (e2 : y * (x - 1) ≤ l₁ * (x - 1) ^ 2) (e3 : -n₂ * (x - 1) ^ 2 ≤ ((1 + b ^ 2) * y - V * (1 + b ^ 2 * x)) * (x - 1)) (e4 : ((1 + b ^ 2) * y - V * (1 + b ^ 2 * x)) * (x - 1) ≤ l₂ * (x - 1) ^ 2)
    (c11 : n₁ * l₁ * (c ^ 2 * (1 + b ^ 2)) < b ^ 2) (c22 : n₂ * l₂ * c ^ 2 < b ^ 2 * (1 + b ^ 2 + c ^ 2 * V ^ 2)) (c12 : n₁ * l₂ * (c ^ 2 * (1 + b ^ 2)) < b ^ 2 * (1 + b ^ 2 + c ^ 2 * V ^ 2)) (c21 : n₂ * l₁ * (c ^ 2 * (1 + b ^ 2)) < b ^ 2 * (1 + b ^ 2 + c ^ 2 * V ^ 2)) : False := by
  obtain ⟨hb, hc, hV, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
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

/-- **Test C, E**, for `V < V₀`; `m (1+c²)(1+b²x) = V₀ x`, `c² V₀ = b² + c² + b²c²`. -/
theorem Thr.ce {b c V x y : ℝ} (h : Thr b c V x y) (W m : ℝ) (hW : c ^ 2 * W = b ^ 2 + c ^ 2 + b ^ 2 * c ^ 2) (hm : m * ((1 + c ^ 2) * (1 + b ^ 2 * x)) = W * x) (VW : V < W) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂)
    (a1 : 1 + m ≤ n₂) (a2 : -(1 + m) ≤ l₂) (b1 : m ≤ n₂ * W) (b2' : -m ≤ l₂ * W) (d1 : -n₁ * (W - V) ≤ V) (d2 : V ≤ l₁ * (W - V)) (d3 : -n₂ * (W - V) ≤ V - m * (1 + c ^ 2 * V)) (d4 : V - m * (1 + c ^ 2 * V) ≤ l₂ * (W - V))
    (c11 : n₁ * l₁ * (W - 1) < 1) (c22 : n₂ * l₂ * (W - 1) * W < W + b ^ 2 * (1 + c ^ 2) * m ^ 2) (c12 : n₁ * l₂ * (W - 1) * W < W + b ^ 2 * (1 + c ^ 2) * m ^ 2) (c21 : n₂ * l₁ * (W - 1) * W < W + b ^ 2 * (1 + c ^ 2) * m ^ 2) : False := by
  obtain ⟨hb, hc, hy, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, -, κ, κ0, hf⟩ := axes k hb hc y0 y1 y2
  have b2 := pow_pos hb 2; have c2 := pow_pos hc 2
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have hbc := mul_pos hb hc
  have W1 : 1 < W := by refine lt_of_mul_lt_mul_left (?_ : c ^ 2 * _ < c ^ 2 * _) c2.le; have := mul_pos b2 c2; linarith
  have W0 : 0 < W := by linarith
  have cW0 := mul_pos c2 W0
  have yx : y = 1 + (W - 1) * x := by refine mul_left_cancel₀ c2.ne' ?_; linear_combination hy - x * hW
  have N2 : b * c * (b * c) + c * (W - 1) * (c * (W - 1)) + -b * -b = c ^ 2 * W * (W - 1) := by linear_combination (-1 : ℝ) * hW
  have w11 : -(b * c) * -(b * c) + c * c + b * b = c ^ 2 * W := by linear_combination (-1 : ℝ) * hW
  have w12 : -(b * c) * -(b * c * (1 + m)) + c * c + b * (b - b * c ^ 2 * m) = c ^ 2 * W := by linear_combination (-1 : ℝ) * hW
  have w22 : -(b * c * (1 + m)) * -(b * c * (1 + m)) + c * c + (b - b * c ^ 2 * m) * (b - b * c ^ 2 * m) = c ^ 2 * (W + b ^ 2 * (1 + c ^ 2) * m ^ 2) := by linear_combination (-1 : ℝ) * hW
  refine drop_bounds k (m := 2) (n := 4) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[b * c, c * (W - 1), -b]) (w₁ := !₂[-(b * c), c, b]) (w₂ := !₂[-(b * c * (1 + m)), c, b - b * c ^ 2 * m])
    (nz (Or.inl hbc.ne')) (nz (Or.inr (Or.inl hc.ne'))) (nz (Or.inr (Or.inl hc.ne')))
    (by rw [ip3]; linear_combination hW) (by rw [ip3]; linear_combination hW) (by rw [y2, ip3]; ring) (by rw [y4, ip3, yx]; ring) (by rw [y2, ip3]; ring) (by rw [y4, ip3]; linear_combination (-(b * c)) * hm + (b * c) * yx - (b * c * m) * hy)
    (by rw [ip3, w12]; exact cW0.le) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_ ?_ ?_ ?_ ?_
  rotate_left
  · rw [ip3, ip3, N2, w11]; have := mul_lt_mul_of_pos_right c11 cW0; linarith
  · rw [ip3, ip3, N2, w22]; have := mul_lt_mul_of_pos_right c22 c2; linarith
  · rw [ip3, ip3, ip3, ip3, N2, w11, w12, w22]; have := mul_lt_mul_of_pos_right c12 (mul_pos cW0 c2); linarith
  · rw [ip3, ip3, ip3, ip3, N2, w11, w12, w22]; have := mul_lt_mul_of_pos_right c21 (mul_pos cW0 c2); linarith
  rintro a (⟨q, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases q
    · refine mkBd (m := b * c) (s := 1) (s₁ := -1) (s₂ := -(1 + m)) hbc.ne' one_ne_zero ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪u (z 0), _⟫_ℝ = _; rw [y0, ip3]; ring)
    · have g1 := mul_le_mul_of_nonneg_right b1 W0.le; have g2 := mul_le_mul_of_nonneg_right b2' W0.le
      refine mkBd (m := b * c) (s := W) (s₁ := 0) (s₂ := -m) hbc.ne' W0.ne' ?_ ?_ ?_ (by have := mul_nonneg (by linarith : 0 ≤ n₁) (sq_nonneg W); linarith) (by have := mul_nonneg hl₁ (sq_nonneg W); linarith) (by linarith) (by linarith) <;> (change ⟪u (z 1), _⟫_ℝ = _; rw [y1, ip3]; ring)
    · exact (p0' rfl).elim
    · have V' : 0 < W - V := by linarith
      have g1 := mul_le_mul_of_nonneg_right d1 V'.le; have g2 := mul_le_mul_of_nonneg_right d2 V'.le; have g3 := mul_le_mul_of_nonneg_right d3 V'.le; have g4 := mul_le_mul_of_nonneg_right d4 V'.le
      refine mkBd (m := b * c) (s := W - V) (s₁ := V) (s₂ := V - m * (1 + c ^ 2 * V)) hbc.ne' V'.ne' ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪u (z 3), _⟫_ℝ = _; rw [y3, ip3]; ring)
    · exact (p1 rfl).elim
  · rw [Set.mem_singleton_iff.1 hj, hf]
    have bt := mul_pos hb t0
    have cb : c ≤ b * t * c ^ 2 := by
      have : b * t * c ^ 2 = c * (1 + t ^ 2) := by rw [← tt]; ring
      rw [this]; have := mul_pos hc (pow_pos t0 2); linarith
    have pc := mul_pos hc (by linarith : 0 < W - 1)
    obtain ⟨g, hg⟩ : ∃ g, g = b * t * (1 + c ^ 2) + c * (W - 1) := ⟨_, rfl⟩
    have g0 : 0 < g := by rw [hg]; positivity
    have i1 : c - b * t * (1 + c ^ 2) ≤ 0 := by linarith
    have i2 : -g ≤ c - b * t * (1 + c ^ 2) := by rw [hg]; linarith
    have i3 := mul_le_mul_of_nonneg_right i1 g0.le; have i4 := mul_le_mul_of_nonneg_right i2 g0.le
    have i5 := mul_le_mul_of_nonneg_right h1 (mul_pos g0 g0).le; have i6 := mul_le_mul_of_nonneg_right h2 (mul_pos g0 g0).le
    have i7 := mul_nonneg hl₁ (mul_pos g0 g0).le; have i8 := mul_nonneg hl₂ (mul_pos g0 g0).le
    refine mkBd (m := κ) (s := g) (s₁ := c - b * t * (1 + c ^ 2)) (s₂ := c - b * t * (1 + c ^ 2)) κ0 g0.ne' ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (rw [real_inner_smul_left, ip3]; (try rw [hg]); ring)

/-- The interval test with the interior `(1,-a,f)` on the other side of `A`, `1 - a b ≥ 0`: again the cross projections are automatic. -/
theorem near_test {V : Type} {y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five y F t₀ single z ax) {m n o : Fin 5} (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o) {j : Fin 3} (hj : ∀ p, p ≠ m → p ≠ n → p ≠ o → single p ≠ some j)
    {b a f M Q : ℝ} (y0 : y (z m) = !₂[1, 0, 0]) (y1 : y (z n) = !₂[1, b, 0]) (y4 : y (z o) = !₂[1, -a, f]) (hb : 0 < b) (a0 : 0 < a) (ab1 : a * b ≤ 1) (M0 : 0 ≤ M) (Q0 : 0 ≤ Q) (MQ : M * Q < 1)
    (g1 : -f ≤ M * a) (g2 : f ≤ Q * a) (g4 : (1 + b ^ 2) * f ≤ Q * (a + b))
    (r : ℝ) (r1 : -M ≤ r) (hf : (r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax j) = κ • !₂[0, r, 1]) ∨ ((1 + b ^ 2) * r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax j) = κ • !₂[-(b * r), r, 1]))
    (ε α β γ : Fin 5 → ℝ) (ε0 : ∀ p, ε p ≠ 0) (ev : ∀ p, p ≠ m → p ≠ n → p ≠ o → ε p • y (z p) = !₂[α p, β p, γ p]) (ok : ∀ p, p ≠ m → p ≠ n → p ≠ o → Ok b (-a) f M Q (α p) (β p) (γ p))
    (pos : ∀ p q, p ≠ m → p ≠ n → p ≠ o → q ≠ m → q ≠ n → q ≠ o → p < q → 0 < (1 + (-a) ^ 2 + f ^ 2) * (α p * α q + β p * β q + γ p * γ q) - (α p + -a * β p + f * γ p) * (α q + -a * β q + f * γ q)) : False := by
  have b2 : 0 < b ^ 2 := by positivity
  have g0 : 0 < a + b := by linarith
  have HM : ∀ T : ℝ, 0 < T → -M * (1 + b ^ 2) * T ≤ -M * T := fun T h => by have := mul_nonneg (mul_nonneg M0 b2.le) h.le; linarith
  have fq : ∀ q, -M ≤ q → q ≤ Q → 0 < a + f * q := fun q q1 q2 => by
    have m := mul_lt_mul_of_pos_right MQ a0
    rcases le_total 0 f with s | s
    · have := mul_le_mul_of_nonneg_left q1 s; have := mul_le_mul_of_nonneg_right g2 M0; linarith
    · have := mul_le_mul_of_nonneg_left q2 (neg_nonneg.2 s); have := mul_le_mul_of_nonneg_right g1 Q0; linarith
  have le : ∀ q, -M ≤ q → (1 + b ^ 2) * q ≤ Q → q ≤ Q := fun q _ h => by
    rcases le_total 0 q with s | s
    · have := mul_nonneg b2.le s; linarith
    · linarith
  have d1 : ∀ q, -M ≤ q → q ≤ Q → 0 < 1 + a * (a + f * q) := fun q q1 q2 => by have := mul_pos a0 (fq q q1 q2); linarith
  have d2 : ∀ q, -M ≤ q → q ≤ Q → 0 < 1 + a ^ 2 + f * (a + b) * q := fun q q1 q2 => by have := mul_pos g0 (fq q q1 q2); linarith
  have s1 : -M ≤ f / a := by rw [le_div_iff₀ a0]; linarith
  have s2 : f / a ≤ Q := by rw [div_le_iff₀ a0]; exact g2
  have s3 : -M ≤ f / (a + b) := by rw [le_div_iff₀ g0]; have := mul_nonneg M0 hb.le; linarith
  have s4 : (1 + b ^ 2) * (f / (a + b)) ≤ Q := by rw [← mul_div_assoc, div_le_iff₀ g0]; exact g4
  have d0 : 0 ≤ 1 - a * b := by linarith
  refine interval k mn mo no hj y0 y1 y4 M0 Q0 MQ (f / a) (f / (a + b)) (by field_simp) s1 s2 (by field_simp; ring) s3 s4 (fun q q1 q2 => by have := d1 q q1 q2; linarith)
    (fun q q1 q2 => by have := d2 q q1 (le q q1 q2); linarith) (fun q q1 q2 => ?_) (fun q q1 q2 => ?_) r r1 hf ε α β γ ε0 ev ok pos
  · have q3 := le q q1 q2
    obtain ⟨i1, i2⟩ := betw (val := (1 + f ^ 2 - a * b) * q + a * f) (s := f / (a + b)) (k₁ := 1 - a * b) (k₂ := (a + f * q) * (a + b)) (d2 q q1 q3) (by field_simp; ring) (by field_simp; ring) d0 (mul_pos (fq q q1 q3) g0).le q1 q3 s3 (le _ s3 s4)
    constructor <;> linarith
  · have T := d1 q q1 q2
    obtain ⟨i1, i2⟩ := betw (val := (1 + f ^ 2 - a * b) * q + f * (a + b)) (s := f / a) (k₁ := 1 - a * b) (k₂ := (a + b + f * q) * a) T (by field_simp; ring) (by field_simp; ring) d0 (mul_nonneg (by linarith [fq q q1 q2]) a0.le) q1 q2 s1 s2
    have i3 := HM _ T
    constructor <;> linarith

end SecondInterior
