import FirstTypes.Tests

/-! # Type 1 is impossible (064zc): `R(A,B,C)`, `R(B,A,D)`, `R(C,A,E)` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools

namespace FirstTypes

/-- The coordinates of 064zc, section 1. -/
def One (b c d e : ℝ) : Prop := ∃ (V : Type) (y : V → E) (F : Finset (Finset V)) (t₀ : Finset V) (z : Fin 5 → V) (ax : Fin 3 → V), Five y F t₀ single z ax ∧
  y (z 0) = !₂[1, 0, 0] ∧ y (z 1) = !₂[1, b, 0] ∧ y (z 2) = !₂[1, 0, c] ∧ y (z 3) = !₂[1, b, d] ∧ y (z 4) = !₂[1, e, c]

theorem sm {κ a b c : ℝ} {v : E} (h1 : v 0 = κ * a) (h2 : v 1 = κ * b) (h3 : v 2 = κ * c) : v = κ • (!₂[a, b, c] : E) := by
  ext i; fin_cases i
  exacts [by simpa using h1, by simpa using h2, by simpa using h3]

/-- The axes for `A = (1,0,0)`, `B = (1,b,0)`, `C = (1,0,c)`. -/
theorem axes {V : Type} {y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five y F t₀ single z ax) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (yA : y (z 0) = !₂[1, 0, 0]) (yB : y (z 1) = !₂[1, b, 0]) (yC : y (z 2) = !₂[1, 0, c]) :
    ∃ t : ℝ, 0 < t ∧ b * c * t = 1 + t ^ 2 ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[0, t, 1]) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[b, -1, t]) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[c * t, 1, -t] := by
  have hx := k.sys.rays
  have A0 := (k.block 0 0).2 rfl
  have B1 := (k.block 1 1).2 rfl
  have C2 := (k.block 2 2).2 rfl
  have B0 : ⟪y (z 1), y (ax 0)⟫_ℝ ≠ 0 := fun h => by have := (k.block 1 0).1 h; revert this; decide
  have C0 : ⟪y (z 2), y (ax 0)⟫_ℝ ≠ 0 := fun h => by have := (k.block 2 0).1 h; revert this; decide
  have p01 := k.perp 0 1 (by decide); have p02 := k.perp 0 2 (by decide); have p12 := k.perp 1 2 (by decide)
  have n1 := hx.ne_zero (ax 1); have n2 := hx.ne_zero (ax 2)
  rw [yA, inner_eq] at A0; rw [yB, inner_eq] at B1 B0; rw [yC, inner_eq] at C2 C0
  rw [inner_eq] at p01 p02 p12
  simp at A0 B1 B0 C2 C0
  rw [A0] at B0 C0 p01 p02
  have q0 : y (ax 0) 1 ≠ 0 := fun h => B0 (by rw [h]; ring)
  have r0 : y (ax 0) 2 ≠ 0 := fun h => C0 (by rw [h]; ring)
  obtain ⟨t, ht⟩ : ∃ t, t = y (ax 0) 1 / y (ax 0) 2 := ⟨_, rfl⟩
  have e0 : y (ax 0) 1 = y (ax 0) 2 * t := by rw [ht]; field_simp
  rw [e0] at p01 p02
  have f1 : y (ax 1) 2 = -t * y (ax 1) 1 := mul_left_cancel₀ r0 (by linarith)
  have f2 : y (ax 2) 2 = -t * y (ax 2) 1 := mul_left_cancel₀ r0 (by linarith)
  have g1 : y (ax 1) 0 = -b * y (ax 1) 1 := by linarith
  have g2 : y (ax 2) 0 = c * t * y (ax 2) 1 := by rw [f2] at C2; linarith
  have s1 : y (ax 1) 1 ≠ 0 := fun h => n1 (by ext i; fin_cases i; exacts [by simp [g1, h], by simp [h], by simp [f1, h]])
  have s2 : y (ax 2) 1 ≠ 0 := fun h => n2 (by ext i; fin_cases i; exacts [by simp [g2, h], by simp [h], by simp [f2, h]])
  rw [f1, f2, g1, g2] at p12
  have key : b * c * t = 1 + t ^ 2 := by
    refine mul_left_cancel₀ (mul_ne_zero s1 s2) ?_; linarith
  have t0 : 0 < t := by
    by_contra n; have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hb hc).le (not_lt.1 n); have := sq_nonneg t; linarith
  exact ⟨t, t0, key, ⟨_, r0, sm (by rw [A0]; ring) e0 (by ring)⟩, ⟨-y (ax 1) 1, neg_ne_zero.2 s1, sm (by rw [g1]; ring) (by ring) (by rw [f1]; ring)⟩, ⟨_, s2, sm (by rw [g2]; ring) (by ring) (by rw [f2]; ring)⟩⟩

/-- Exchange of the last two coordinates. -/
theorem One.swap {b c d e : ℝ} (h : One b c d e) : One c b e d := by
  obtain ⟨V, y, F, t₀, z, ax, k, h0, h1, h2, h3, h4⟩ := h
  let y' : V → E := fun v => !₂[y v 0, y v 2, y v 1]
  have s : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [y']; ring⟩
  have k' := (k.same s).perm (pat' := single) (σ := ![0, 2, 1, 4, 3]) (τ := ![0, 2, 1]) (by decide) (by decide) (by decide) (by decide)
  refine ⟨V, y', F, t₀, _, _, k', ?_, ?_, ?_, ?_, ?_⟩
  · change y' (z 0) = _; simp [y', h0]
  · change y' (z 2) = _; simp [y', h2]
  · change y' (z 1) = _; simp [y', h1]
  · change y' (z 4) = _; simp [y', h4]
  · change y' (z 3) = _; simp [y', h3]

/-- **Test A, B** of 064zc ((1) of the text). -/
theorem One.ab {b c d e : ℝ} (h : One b c d e) (hb : 0 < b) (hc : 0 < c) (d0 : d ≠ 0) (P L : ℝ) (P0 : 0 ≤ P) (L0 : 0 ≤ L) (PL : P * L < 1) (h1 : b ≤ (1 + b ^ 2) * L * c) (h2 : -L * d ^ 2 ≤ b * d) (h3 : b * d ≤ P * d ^ 2)
    (h4 : -L * c ≤ e) (h5 : e ≤ P * c) (h6 : -((1 + b ^ 2) * L) * c ≤ e - b) : False := by
  obtain ⟨V, y, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  have H0 : 0 < 1 + b ^ 2 := by positivity
  refine drop_bounds k (m := 0) (n := 1) (by decide) (G := ∅) Set.subsingleton_empty (fun j h => h.elim) (Or.inr ⟨by decide, by decide⟩) (N := !₂[0, 0, 1]) (w₁ := !₂[0, 1, 0]) (w₂ := !₂[-b, 1, 0])
    (fun h => by have := congrArg (fun v : E => v 2) h; simp at this) (fun h => by have := congrArg (fun v : E => v 1) h; simp at this) (fun h => by have := congrArg (fun v : E => v 1) h; simp at this)
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [ip3]; norm_num) P L P ((1 + b ^ 2) * L) P0 P0 ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_left PL H0; linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_pos H0 (sub_pos.2 PL); have := mul_nonneg (mul_nonneg P0 L0) (sq_nonneg b); linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_left PL H0; linarith)
  rintro a (⟨p, p0, p1, rfl⟩ | ⟨j, h, -⟩)
  · have c2 : 0 < c ^ 2 := by positivity
    have d2 : 0 < d ^ 2 := by positivity
    fin_cases p
    · exact (p0 rfl).elim
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (z 2))
      rw [y2]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨by simpa using hc.ne', ?_, ?_, ?_, ?_⟩
      · have := mul_nonneg L0 c2.le; linarith
      · have := mul_nonneg P0 c2.le; linarith
      · have := mul_le_mul_of_nonneg_right h1 hc.le; linarith
      · have := mul_nonneg P0 c2.le; have := mul_pos hb hc; linarith
    · change Bd _ _ _ _ _ _ _ (y (z 3))
      rw [y3]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨by simpa using d0, ?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · have := mul_nonneg (mul_nonneg H0.le L0) d2.le; linarith
      · have := mul_nonneg P0 d2.le; linarith
    · change Bd _ _ _ _ _ _ _ (y (z 4))
      rw [y4]; unfold Bd; rw [ip3, ip3, ip3]
      have a4 := mul_le_mul_of_nonneg_right h4 hc.le; have a5 := mul_le_mul_of_nonneg_right h5 hc.le; have a6 := mul_le_mul_of_nonneg_right h6 hc.le
      have := mul_pos hb hc
      refine ⟨by simpa using hc.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
  · exact h.elim

/-- **Test C, E** with the axis of `C`. -/
theorem One.ce {b c d e : ℝ} (h : One b c d e) (hb : 0 < b) (hc : 0 < c) (dc : d ≠ c) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a2 : -n₂ * c ≤ e) (a3 : e ≤ l₂ * c) (b1 : (1 + c ^ 2) * b ≤ n₁ * c) (b2 : -n₂ * c ≤ e - (1 + c ^ 2) * b) (b3 : e - (1 + c ^ 2) * b ≤ l₂ * c)
    (d1 : -n₁ * (d - c) ^ 2 ≤ (1 + c ^ 2) * b * (d - c)) (d2 : (1 + c ^ 2) * b * (d - c) ≤ l₁ * (d - c) ^ 2)
    (d3 : -n₂ * (d - c) ^ 2 ≤ ((1 + c ^ 2) * b - e * (1 + c * d)) * (d - c)) (d4 : ((1 + c ^ 2) * b - e * (1 + c * d)) * (d - c) ≤ l₂ * (d - c) ^ 2)
    (f1 : b * c ≤ n₁) (f2 : b * c ≤ n₂)
    (c11 : n₁ * l₁ < 1 + c ^ 2) (c22 : n₂ * l₂ < 1 + c ^ 2 + e ^ 2) (c12 : n₁ * l₂ < 1 + c ^ 2 + e ^ 2) (c21 : n₂ * l₁ < 1 + c ^ 2 + e ^ 2) : False := by
  obtain ⟨V, y, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, -, κ, κ0, y7⟩ := axes k hb hc y0 y1 y2
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have N0 : 0 < 1 + c ^ 2 + e ^ 2 := by positivity
  refine drop_bounds k (m := 2) (n := 4) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[-c, 0, 1]) (w₁ := !₂[0, 1 + c ^ 2, 0]) (w₂ := !₂[-e, 1 + c ^ 2, -e * c])
    (fun h => by have := congrArg (fun v : E => v 2) h; simp at this) (fun h => by have := congrArg (fun v : E => v 1) h; simp at this; exact J0.ne' this) (fun h => by have := congrArg (fun v : E => v 1) h; simp at this; exact J0.ne' this)
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y2, ip3]; ring) (by rw [y4, ip3]; ring) (by rw [y2, ip3]; ring) (by rw [y4, ip3]; ring) (by rw [ip3]; have := mul_pos J0 J0; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_left c11 J0; linarith) (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_left c22 J0; linarith)
    (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_left c12 (mul_pos (mul_pos J0 J0) J0); linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_left c21 (mul_pos (mul_pos J0 J0) J0); linarith)
  have c2 : 0 < c ^ 2 := by positivity
  rintro a (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (z 0))
      rw [y0]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨by simpa using hc.ne', ?_, ?_, ?_, ?_⟩
      · have := mul_nonneg hn₁ c2.le; linarith
      · have := mul_nonneg hl₁ c2.le; linarith
      · have := mul_le_mul_of_nonneg_right a2 hc.le; linarith
      · have := mul_le_mul_of_nonneg_right a3 hc.le; linarith
    · change Bd _ _ _ _ _ _ _ (y (z 1))
      rw [y1]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨by simpa using hc.ne', ?_, ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right b1 hc.le; linarith
      · have := mul_nonneg hl₁ c2.le; have := mul_pos (mul_pos J0 hb) hc; linarith
      · have := mul_le_mul_of_nonneg_right b3 hc.le; have := mul_le_mul_of_nonneg_right b2 hc.le; linarith
      · have := mul_le_mul_of_nonneg_right b2 hc.le; have := mul_le_mul_of_nonneg_right b3 hc.le; linarith
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (z 3))
      rw [y3]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨fun h => dc (by linarith), ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (p1 rfl).elim
  · rw [Set.mem_singleton_iff.1 hj, y7]; unfold Bd
    simp only [real_inner_smul_left, ip3]
    have κ2 : 0 < κ ^ 2 := by positivity
    have h0 : c * t * -c + 1 * 0 + -t * 1 = -((1 + c ^ 2) * t) := by ring
    have Jt : 0 < (1 + c ^ 2) * t := by positivity
    have g1 : 1 ≤ b * c * t := by rw [tt]; have := sq_nonneg t; linarith
    have g2 := mul_le_mul_of_nonneg_right f1 t0.le; have g3 := mul_le_mul_of_nonneg_right f2 t0.le
    have W : 0 < κ ^ 2 * ((1 + c ^ 2) ^ 2 * t) := by positivity
    refine ⟨mul_ne_zero κ0 (by rw [h0]; exact neg_ne_zero.2 Jt.ne'), ?_, ?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (g1.trans g2) W.le; linarith
    · have := mul_nonneg hl₁ (sq_nonneg (κ * ((1 + c ^ 2) * t))); linarith
    · have := mul_le_mul_of_nonneg_left (g1.trans g3) W.le; linarith
    · have := mul_nonneg hl₂ (sq_nonneg (κ * ((1 + c ^ 2) * t))); linarith

theorem bc_two {b c d e : ℝ} (h : One b c d e) (hb : 0 < b) (hc : 0 < c) : 2 ≤ b * c ∧ d ≠ 0 ∧ e ≠ 0 := by
  obtain ⟨V, y, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -⟩ := axes k hb hc y0 y1 y2
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ t0; have := sq_nonneg (t - 1); linarith
  · rintro rfl; exact k.sys.rays.not_parallel (z 1) (z 3) (k.inj _ _ (by decide)) 1 (by rw [y1, y3, one_smul])
  · rintro rfl; exact k.sys.rays.not_parallel (z 2) (z 4) (k.inj _ _ (by decide)) 1 (by rw [y2, y4, one_smul])

/-- **Positive `d`, `e`**: what the tests leave is case (2) of 064zc. -/
theorem One.both_pos {b c d e : ℝ} (h : One b c d e) (hb : 0 < b) (hc : 0 < c) (d0 : 0 < d) (e0 : 0 < e) (bc : b ≤ c) : (1 + b ^ 2) * c ^ 2 ≤ e * b ∧ (1 + c ^ 2) * b ^ 2 ≤ c * d := by
  have two := (bc_two h hb hc).1
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have b2 : 0 < b ^ 2 := by positivity
  have c2 : 0 < c ^ 2 := by positivity
  have t1 : (1 + b ^ 2) * c * d ≤ b ^ 2 ∨ (1 + b ^ 2) * c ^ 2 ≤ e * b := by
    by_contra n; push Not at n
    obtain ⟨n1, n2⟩ := n
    refine h.ab hb hc d0.ne' (max (b / d) (e / c)) (b / ((1 + b ^ 2) * c)) (le_max_of_le_left (by positivity)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [max_mul_of_nonneg _ _ (by positivity), max_lt_iff]
      constructor
      · rw [div_mul_div_comm, div_lt_one (by positivity)]; linarith
      · rw [div_mul_div_comm, div_lt_one (by positivity)]; linarith
    · rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
    · have : 0 ≤ b / ((1 + b ^ 2) * c) * d ^ 2 := by positivity
      have := mul_pos hb d0; linarith
    · have := mul_le_mul_of_nonneg_right (le_max_left (b / d) (e / c)) (sq_nonneg d)
      rwa [show b / d * d ^ 2 = b * d by field_simp] at this
    · have : 0 ≤ b / ((1 + b ^ 2) * c) * c := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_right (le_max_right (b / d) (e / c)) hc.le
      rwa [div_mul_cancel₀ _ hc.ne'] at this
    · have : (1 + b ^ 2) * (b / ((1 + b ^ 2) * c)) * c = b := by field_simp
      linarith
  have t2 : (1 + c ^ 2) * b * e ≤ c ^ 2 ∨ (1 + c ^ 2) * b ^ 2 ≤ c * d := by
    by_contra n; push Not at n
    obtain ⟨n1, n2⟩ := n
    refine h.swap.ab hc hb e0.ne' (max (c / e) (d / b)) (c / ((1 + c ^ 2) * b)) (le_max_of_le_left (by positivity)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [max_mul_of_nonneg _ _ (by positivity), max_lt_iff]
      constructor
      · rw [div_mul_div_comm, div_lt_one (by positivity)]; linarith
      · rw [div_mul_div_comm, div_lt_one (by positivity)]; linarith
    · rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
    · have : 0 ≤ c / ((1 + c ^ 2) * b) * e ^ 2 := by positivity
      have := mul_pos hc e0; linarith
    · have := mul_le_mul_of_nonneg_right (le_max_left (c / e) (d / b)) (sq_nonneg e)
      rwa [show c / e * e ^ 2 = c * e by field_simp] at this
    · have : 0 ≤ c / ((1 + c ^ 2) * b) * b := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_right (le_max_right (c / e) (d / b)) hb.le
      rwa [div_mul_cancel₀ _ hb.ne'] at this
    · have : (1 + c ^ 2) * (c / ((1 + c ^ 2) * b)) * b = c := by field_simp
      linarith
  have cb : b ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hb.le bc 2
  have cc2 : 2 ≤ c ^ 2 := by have := mul_le_mul_of_nonneg_right bc hc.le; linarith
  -- small `d` and small `e`: test C, E
  have small : (1 + b ^ 2) * c * d ≤ b ^ 2 → (1 + c ^ 2) * b * e ≤ c ^ 2 → False := fun s1 s2 => by
    have dc2 : 2 * d < c := by
      by_contra n; have n := not_lt.1 n
      have := mul_le_mul_of_nonneg_left n (mul_pos H0 hc).le
      have := mul_pos b2 (by linarith : 0 < c ^ 2 - 1)
      linarith
    have cd0 : 0 < c - d := by linarith
    have u : 0 < (1 + c ^ 2) * b / (c - d) := by positivity
    have q1 : (1 + c ^ 2) * b ≤ (1 + c ^ 2) * b / (c - d) * c := by
      rw [div_mul_eq_mul_div, le_div_iff₀ cd0]; have := mul_pos (mul_pos J0 hb) d0; linarith
    have q2 : (1 + c ^ 2) * b / (c - d) * (d - c) ^ 2 = (1 + c ^ 2) * b * (c - d) := by field_simp; ring
    have q3 : b * c ≤ (1 + c ^ 2) * b / (c - d) := by
      rw [le_div_iff₀ cd0]; have := mul_pos (mul_pos hb hc) d0; linarith
    have q4 : (1 + c ^ 2) * b / (c - d) * (e / c) < 1 + c ^ 2 + e ^ 2 := by
      rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
      have := mul_lt_mul_of_pos_right dc2 hc
      have := mul_le_mul_of_nonneg_right cc2 (mul_pos cd0 hc).le
      have := mul_pos (sq_pos_of_pos e0) (mul_pos cd0 hc)
      have := mul_pos cd0 hc
      linarith
    have q5 : e / c * c = e := div_mul_cancel₀ _ hc.ne'
    have ed : e * d ≤ b := by
      have h1 := mul_le_mul s1 s2 (by positivity) b2.le
      have h3 : (b * c ^ 2) * (e * d) ≤ (b * c ^ 2) * b := by
        have : 0 ≤ (b * c ^ 2) * (e * d) := by positivity
        have h4 : (b * c) * ((1 + b ^ 2) * (1 + c ^ 2) * (e * d)) ≤ (b * c) * (b * c) := by linarith
        have h5 := le_of_mul_le_mul_left h4 (mul_pos hb hc)
        have h6 : 0 ≤ (e * d) * (b ^ 2 + c ^ 2 + b ^ 2 * c ^ 2 - b * c) := mul_nonneg (mul_pos e0 d0).le (by have := sq_nonneg (b - c); have := mul_pos b2 c2; linarith)
        have h7 : (1 + b ^ 2) * (1 + c ^ 2) * (e * d) ≤ b * c := h5
        -- divide by more than `c`
        have h8 : (c ^ 2) * (e * d) ≤ b * c := by have : 0 ≤ (e * d) * (1 + b ^ 2 + b ^ 2 * c ^ 2) := by positivity
                                                  linarith
        have h9 : c * (e * d) ≤ b := le_of_mul_le_mul_left (by linarith : c * (c * (e * d)) ≤ c * b) hc
        have c1 : 1 ≤ c := by nlinarith
        have : e * d ≤ c * (e * d) := by have := mul_nonneg (sub_nonneg.2 c1) (mul_pos e0 d0).le; linarith
        have : e * d ≤ b := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      exact le_of_mul_le_mul_left h3 (by positivity)
    have r1 : 0 ≤ (c - d) * ((1 + c ^ 2) * b - e * (1 + c * d)) := by
      refine mul_nonneg cd0.le ?_
      have g1 : e * (1 + c * d) * b ≤ (1 + c ^ 2) * b * b := by
        have g2 : (1 + c ^ 2) * (b * e) ≤ c ^ 2 := by linarith
        have g3 : b * e ≤ 1 := by
          by_contra m; have := mul_lt_mul_of_pos_left (not_le.1 m) J0; linarith
        have g4 : 1 + c * d ≤ 2 := by
          have : (1 + b ^ 2) * (c * d) ≤ (1 + b ^ 2) * 1 := by linarith
          have := le_of_mul_le_mul_left this H0; linarith
        have g5 : e * (1 + c * d) * b ≤ 2 := by
          have := mul_le_mul_of_nonneg_left g4 (mul_pos hb e0).le; linarith
        have g6 : 4 ≤ b ^ 2 * c ^ 2 := by have := mul_le_mul two two (by norm_num) (mul_pos hb hc).le; linarith
        linarith
      have := le_of_mul_le_mul_right g1 hb; linarith
    refine h.ce hb hc (by linarith) 0 ((1 + c ^ 2) * b / (c - d)) (e / c) ((1 + c ^ 2) * b / (c - d)) le_rfl (by positivity) u.le ?_ q5.ge q1 ?_ ?_ ?_ ?_ ?_ ?_ q3 q3 (by rw [mul_zero]; exact J0) q4 q4 (by rw [mul_zero]; positivity)
    · have := mul_pos u hc; linarith
    · linarith
    · rw [q5]; have := mul_pos J0 hb; linarith
    · linarith
    · have := mul_pos (mul_pos J0 hb) cd0; linarith
    · rw [neg_mul, q2]
      have := mul_pos (mul_pos e0 (by positivity : 0 < 1 + c * d)) cd0; linarith
    · have : 0 ≤ e / c * (d - c) ^ 2 := by positivity
      linarith
  rcases t1 with s1 | s1 <;> rcases t2 with s2 | s2
  · exact (small s1 s2).elim
  · exfalso
    have := mul_le_mul_of_nonneg_left s2 H0.le
    have : 0 < b ^ 2 * (b ^ 2 + c ^ 2 + b ^ 2 * c ^ 2) := by positivity
    linarith
  · exfalso
    have := mul_le_mul_of_nonneg_left s1 J0.le
    have : 0 < c ^ 2 * (b ^ 2 + c ^ 2 + b ^ 2 * c ^ 2) := by positivity
    linarith
  · exact ⟨s1, s2⟩

end FirstTypes
