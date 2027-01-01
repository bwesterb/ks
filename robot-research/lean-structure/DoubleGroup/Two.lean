import DoubleGroup.Setup

/-! # Two of the five selections change (064m section 2, 064n section 2, 064r, 064v section 2)

The ratios of a retained ray at the two dropped centres lie in `[-n₁, l₁]` and `[-n₂, l₂]`; four comparisons of these bounds give a colouring. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes PointsBack SecondInterior

namespace DoubleGroup

/-- `mkBd` for a positive height. -/
theorem bd {N w₁ w₂ v : E} {g s₁ s₂ l₁ n₁ l₂ n₂ : ℝ} (g0 : 0 < g) (h0 : ⟪v, N⟫_ℝ = g) (h1 : ⟪v, w₁⟫_ℝ = s₁) (h2 : ⟪v, w₂⟫_ℝ = s₂)
    (i1 : -s₁ ≤ n₁ * g) (i2 : s₁ ≤ l₁ * g) (i3 : -s₂ ≤ n₂ * g) (i4 : s₂ ≤ l₂ * g) : Bd N w₁ w₂ l₁ n₁ l₂ n₂ v := by
  have a1 := mul_le_mul_of_nonneg_right i1 g0.le; have a2 := mul_le_mul_of_nonneg_right i2 g0.le; have a3 := mul_le_mul_of_nonneg_right i3 g0.le; have a4 := mul_le_mul_of_nonneg_right i4 g0.le
  exact mkBd (m := 1) (s := g) (s₁ := s₁) (s₂ := s₂) one_ne_zero g0.ne' (by rw [h0, one_mul]) (by rw [h1, one_mul]) (by rw [h2, one_mul]) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The same for a multiple of a standard vector. -/
theorem bdm {N w₁ w₂ v : E} {κ g s₁ s₂ l₁ n₁ l₂ n₂ : ℝ} (κ0 : κ ≠ 0) (g0 : 0 < g) (h0 : ⟪v, N⟫_ℝ = κ * g) (h1 : ⟪v, w₁⟫_ℝ = κ * s₁) (h2 : ⟪v, w₂⟫_ℝ = κ * s₂)
    (i1 : -s₁ ≤ n₁ * g) (i2 : s₁ ≤ l₁ * g) (i3 : -s₂ ≤ n₂ * g) (i4 : s₂ ≤ l₂ * g) : Bd N w₁ w₂ l₁ n₁ l₂ n₂ v := by
  have a1 := mul_le_mul_of_nonneg_right i1 g0.le; have a2 := mul_le_mul_of_nonneg_right i2 g0.le; have a3 := mul_le_mul_of_nonneg_right i3 g0.le; have a4 := mul_le_mul_of_nonneg_right i4 g0.le
  exact mkBd (m := κ) (s := g) (s₁ := s₁) (s₂ := s₂) κ0 g0.ne' h0 h1 h2 (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Both blockers of the third axis change**, `e₃` is added; `1 + t s > 0`. -/
theorem Conf.ts {u v y z t s : ℝ} (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (z0 : 0 < z) (p : 0 ≤ 1 + t * s) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (a1 : 1 ≤ n₁ * u) (a2 : 1 ≤ n₂ * u) (b1 : t ≤ l₁ * v) (b2 : -t ≤ n₁ * v) (b3 : s ≤ l₂ * v) (b4 : -s ≤ n₂ * v)
    (e1 : t - y ≤ l₁ * z) (e2 : y - t ≤ n₁ * z) (e3 : s - y ≤ l₂ * z) (e4 : y - s ≤ n₂ * z)
    (c11 : n₁ * l₁ < 1 + t ^ 2) (c22 : n₂ * l₂ < 1 + s ^ 2) (c12 : n₁ * l₂ * (1 + t * s) < (1 + t ^ 2) * (1 + s ^ 2)) (c21 : n₂ * l₁ * (1 + t * s) < (1 + t ^ 2) * (1 + s ^ 2)) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨κ, κ0, hf⟩ := ha 2
  refine drop_bounds k (m := 2) (n := 3) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[0, 0, 1]) (w₁ := !₂[t, -1, 0]) (w₂ := !₂[s, -1, 0])
    (nz (Or.inr (Or.inr (by norm_num)))) (nz (Or.inr (Or.inl (by norm_num)))) (nz (Or.inr (Or.inl (by norm_num))))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [h2, ip3]; ring) (by rw [h3, ip3]; ring) (by rw [h2, ip3]; ring) (by rw [h3, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith)
  rintro a (⟨p, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · refine bd (g := u) (s₁ := -1) (s₂ := -1) u0 ?_ ?_ ?_ (by linarith) (by have := mul_nonneg hl₁ u0.le; linarith) (by linarith) (by have := mul_nonneg hl₂ u0.le; linarith) <;> (change ⟪x (q 0), _⟫_ℝ = _; rw [h0, ip3]; ring)
    · refine bd (g := v) (s₁ := t) (s₂ := s) v0 ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪x (q 1), _⟫_ℝ = _; rw [h1, ip3]; ring)
    · exact (p0' rfl).elim
    · exact (p1 rfl).elim
    · refine bd (g := z) (s₁ := t - y) (s₂ := s - y) z0 ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪x (q 4), _⟫_ℝ = _; rw [h4, ip3]; ring)
  · obtain rfl : j = 2 := hj
    refine bdm (κ := κ) (g := 1) (s₁ := 0) (s₂ := 0) κ0 one_pos ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (rw [hf]; change ⟪κ • (!₂[0, 0, 1] : E), _⟫_ℝ = _; rw [real_inner_smul_left, ip3]; ring)

/-- **Both blockers of the third axis change**, `e₃` is added; `1 + t s < 0`. -/
theorem Conf.ts' {u v y z t s : ℝ} (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (z0 : 0 < z) (p : 1 + t * s ≤ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (a1 : 1 ≤ n₁ * u) (a2 : 1 ≤ l₂ * u) (b1 : t ≤ l₁ * v) (b2 : -t ≤ n₁ * v) (b3 : s ≤ n₂ * v) (b4 : -s ≤ l₂ * v)
    (e1 : t - y ≤ l₁ * z) (e2 : y - t ≤ n₁ * z) (e3 : s - y ≤ n₂ * z) (e4 : y - s ≤ l₂ * z)
    (c11 : n₁ * l₁ < 1 + t ^ 2) (c22 : n₂ * l₂ < 1 + s ^ 2) (c12 : n₁ * l₂ * (-1 - t * s) < (1 + t ^ 2) * (1 + s ^ 2)) (c21 : n₂ * l₁ * (-1 - t * s) < (1 + t ^ 2) * (1 + s ^ 2)) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨κ, κ0, hf⟩ := ha 2
  refine drop_bounds k (m := 2) (n := 3) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[0, 0, 1]) (w₁ := !₂[t, -1, 0]) (w₂ := !₂[-s, 1, 0])
    (nz (Or.inr (Or.inr (by norm_num)))) (nz (Or.inr (Or.inl (by norm_num)))) (nz (Or.inr (Or.inl (by norm_num))))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [h2, ip3]; ring) (by rw [h3, ip3]; ring) (by rw [h2, ip3]; ring) (by rw [h3, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith)
  rintro a (⟨p, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · refine bd (g := u) (s₁ := -1) (s₂ := 1) u0 ?_ ?_ ?_ (by linarith) (by have := mul_nonneg hl₁ u0.le; linarith) (by have := mul_nonneg hn₂ u0.le; linarith) (by linarith) <;> (change ⟪x (q 0), _⟫_ℝ = _; rw [h0, ip3]; ring)
    · refine bd (g := v) (s₁ := t) (s₂ := -s) v0 ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪x (q 1), _⟫_ℝ = _; rw [h1, ip3]; ring)
    · exact (p0' rfl).elim
    · exact (p1 rfl).elim
    · refine bd (g := z) (s₁ := t - y) (s₂ := y - s) z0 ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪x (q 4), _⟫_ℝ = _; rw [h4, ip3]; ring)
  · obtain rfl : j = 2 := hj
    refine bdm (κ := κ) (g := 1) (s₁ := 0) (s₂ := 0) κ0 one_pos ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (rw [hf]; change ⟪κ • (!₂[0, 0, 1] : E), _⟫_ℝ = _; rw [real_inner_smul_left, ip3]; ring)

/-- **`A` and `C` change**, `e₁` is added; `t > 0`, all heights positive. -/
theorem Conf.at {u v y z t s : ℝ} (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (t0 : 0 < t) (st' : s < t) (g0 : 0 < u * (t - y) + z) (l₁ n₁ l₂ n₂ : ℝ) (hn₁ : 0 ≤ n₁) (hl₁ : 0 ≤ l₁) (hn₂ : 0 ≤ n₂)
    (a1 : 1 + u ^ 2 ≤ l₁ * (u * t)) (a2 : 1 ≤ l₂ * u) (b1 : u * t * v - (1 + u ^ 2) ≤ n₁ * (u * t + v)) (b2 : 1 + u ^ 2 - u * t * v ≤ l₁ * (u * t + v)) (b3 : u * v * (1 + t ^ 2) - t ≤ n₂ * (u * t + v)) (b4 : t - u * v * (1 + t ^ 2) ≤ l₂ * (u * t + v))
    (d1 : -(1 + u ^ 2 + u ^ 2 * t * s) ≤ n₁ * (u * (t - s))) (d2 : 1 + u ^ 2 + u ^ 2 * t * s ≤ l₁ * (u * (t - s)))
    (e1 : -(1 + u ^ 2 + u * t * (u * y - z)) ≤ n₁ * (u * (t - y) + z)) (e2 : 1 + u ^ 2 + u * t * (u * y - z) ≤ l₁ * (u * (t - y) + z))
    (e3 : y - t + u * z * (1 + t ^ 2) ≤ n₂ * (u * (t - y) + z)) (e4 : t - y - u * z * (1 + t ^ 2) ≤ l₂ * (u * (t - y) + z))
    (c11 : n₁ * l₁ < 1 + u ^ 2) (c22 : n₂ * l₂ < 1 + t ^ 2) (c12 : n₁ * l₂ * t < (1 + u ^ 2) * (1 + t ^ 2)) (c21 : n₂ * l₁ * t < (1 + u ^ 2) * (1 + t ^ 2)) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨κ, κ0, hf⟩ := ha 0
  have S0 : 0 < 1 + u ^ 2 * (1 + t ^ 2) := by positivity
  have hl₂ : 0 ≤ l₂ := (pos_of_mul_pos_left (by linarith) u0.le).le
  have hs := sub_pos.2 st'
  refine drop_bounds k (m := 0) (n := 2) (by decide) (G := {0}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨0, rfl⟩) (N := !₂[u * t, -u, 1]) (w₁ := !₂[1 + u ^ 2, u ^ 2 * t, -(u * t)]) (w₂ := !₂[t, -1, -(u * (1 + t ^ 2))])
    (nz (Or.inr (Or.inr (by norm_num)))) (nz (Or.inl (by positivity))) (nz (Or.inl t0.ne'))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [h0, ip3]; ring) (by rw [h2, ip3]; ring) (by rw [h0, ip3]; ring) (by rw [h2, ip3]; ring) (by rw [ip3, show (1 + u ^ 2) * t + u ^ 2 * t * -1 + -(u * t) * -(u * (1 + t ^ 2)) = t * (1 + u ^ 2 * (1 + t ^ 2)) by ring]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_right c11 S0; linarith) (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_right c22 S0; linarith)
    (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c12 (mul_pos S0 S0); linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c21 (mul_pos S0 S0); linarith)
  have ut := mul_pos u0 t0
  rintro a (⟨p, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · exact (p0' rfl).elim
    · refine bd (g := u * t + v) (s₁ := 1 + u ^ 2 - u * t * v) (s₂ := t - u * v * (1 + t ^ 2)) (by positivity) ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪x (q 1), _⟫_ℝ = _; rw [h1, ip3]; ring)
    · exact (p1 rfl).elim
    · have a2' := mul_le_mul_of_nonneg_right a2 hs.le
      have := mul_pos u0 hs
      have := mul_nonneg hn₂ this.le
      refine bd (g := u * (t - s)) (s₁ := 1 + u ^ 2 + u ^ 2 * t * s) (s₂ := t - s) (by positivity) ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪x (q 3), _⟫_ℝ = _; rw [h3, ip3]; ring)
    · refine bd (g := u * (t - y) + z) (s₁ := 1 + u ^ 2 + u * t * (u * y - z)) (s₂ := t - y - u * z * (1 + t ^ 2)) g0 ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪x (q 4), _⟫_ℝ = _; rw [h4, ip3]; ring)
  · obtain rfl : j = 0 := hj
    have a2' := mul_le_mul_of_nonneg_right a2 t0.le
    have := mul_nonneg hn₂ ut.le; have := mul_nonneg hn₁ ut.le; have := sq_nonneg u
    refine bdm (κ := κ) (g := u * t) (s₁ := 1 + u ^ 2) (s₂ := t) κ0 ut ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (rw [hf]; change ⟪κ • (!₂[1, 0, 0] : E), _⟫_ℝ = _; rw [real_inner_smul_left, ip3]; ring)

/-- **`A` and the blocker with negative parameter `-d` change**, `e₁` is added; `ud > v`. -/
theorem Conf.ad {u v y z t d : ℝ} (h : Conf u v y z t (-d)) (u0 : 0 < u) (d0 : 0 < d) (dv : v < u * d) (td : 0 < d + t) (g0 : 0 < u * (d + y) - z) (l₁ n₁ l₂ n₂ : ℝ) (hn₁ : 0 ≤ n₁) (hl₁ : 0 ≤ l₁) (hn₂ : 0 ≤ n₂)
    (a1 : 1 + u ^ 2 ≤ l₁ * (u * d)) (a2 : 1 ≤ l₂ * u) (b1 : -(1 + u ^ 2 + u * d * v) ≤ n₁ * (u * d - v)) (b2 : 1 + u ^ 2 + u * d * v ≤ l₁ * (u * d - v)) (b3 : -(d + u * v * (1 + d ^ 2)) ≤ n₂ * (u * d - v)) (b4 : d + u * v * (1 + d ^ 2) ≤ l₂ * (u * d - v))
    (d1 : u ^ 2 * d * t - (1 + u ^ 2) ≤ n₁ * (u * (d + t))) (d2 : 1 + u ^ 2 - u ^ 2 * d * t ≤ l₁ * (u * (d + t)))
    (e1 : u * d * (u * y - z) - (1 + u ^ 2) ≤ n₁ * (u * (d + y) - z)) (e2 : 1 + u ^ 2 - u * d * (u * y - z) ≤ l₁ * (u * (d + y) - z))
    (e3 : -(d + y + u * z * (1 + d ^ 2)) ≤ n₂ * (u * (d + y) - z)) (e4 : d + y + u * z * (1 + d ^ 2) ≤ l₂ * (u * (d + y) - z))
    (c11 : n₁ * l₁ < 1 + u ^ 2) (c22 : n₂ * l₂ < 1 + d ^ 2) (c12 : n₁ * l₂ * d < (1 + u ^ 2) * (1 + d ^ 2)) (c21 : n₂ * l₁ * d < (1 + u ^ 2) * (1 + d ^ 2)) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨κ, κ0, hf⟩ := ha 0
  have S0 : 0 < 1 + u ^ 2 * (1 + d ^ 2) := by positivity
  have hl₂ : 0 ≤ l₂ := (pos_of_mul_pos_left (by linarith) u0.le).le
  refine drop_bounds k (m := 0) (n := 3) (by decide) (G := {0}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨0, rfl⟩) (N := !₂[u * d, u, -1]) (w₁ := !₂[1 + u ^ 2, -(u ^ 2 * d), u * d]) (w₂ := !₂[d, 1, u * (1 + d ^ 2)])
    (nz (Or.inr (Or.inr (by norm_num)))) (nz (Or.inl (by positivity))) (nz (Or.inl d0.ne'))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [h0, ip3]; ring) (by rw [h3, ip3]; ring) (by rw [h0, ip3]; ring) (by rw [h3, ip3]; ring) (by rw [ip3, show (1 + u ^ 2) * d + -(u ^ 2 * d) * 1 + u * d * (u * (1 + d ^ 2)) = d * (1 + u ^ 2 * (1 + d ^ 2)) by ring]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_right c11 S0; linarith) (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_right c22 S0; linarith)
    (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c12 (mul_pos S0 S0); linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c21 (mul_pos S0 S0); linarith)
  have ud := mul_pos u0 d0
  rintro a (⟨p, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · exact (p0' rfl).elim
    · refine bd (g := u * d - v) (s₁ := 1 + u ^ 2 + u * d * v) (s₂ := d + u * v * (1 + d ^ 2)) (by linarith) ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪x (q 1), _⟫_ℝ = _; rw [h1, ip3]; ring)
    · have a2' := mul_le_mul_of_nonneg_right a2 td.le
      have := mul_nonneg hn₂ (mul_pos u0 td).le
      refine bd (g := u * (d + t)) (s₁ := 1 + u ^ 2 - u ^ 2 * d * t) (s₂ := d + t) (by positivity) ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪x (q 2), _⟫_ℝ = _; rw [h2, ip3]; ring)
    · exact (p1 rfl).elim
    · refine bd (g := u * (d + y) - z) (s₁ := 1 + u ^ 2 - u * d * (u * y - z)) (s₂ := d + y + u * z * (1 + d ^ 2)) g0 ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪x (q 4), _⟫_ℝ = _; rw [h4, ip3]; ring)
  · obtain rfl : j = 0 := hj
    have a2' := mul_le_mul_of_nonneg_right a2 d0.le
    have := mul_nonneg hn₂ ud.le; have := mul_nonneg hn₁ ud.le; have := sq_nonneg u
    refine bdm (κ := κ) (g := u * d) (s₁ := 1 + u ^ 2) (s₂ := d) κ0 ud ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (rw [hf]; change ⟪κ • (!₂[1, 0, 0] : E), _⟫_ℝ = _; rw [real_inner_smul_left, ip3]; ring)

section AB
variable {u v y z t s : ℝ}

/-- The bounds for the retained rays when `A` and `B` change, all heights positive. -/
structure AB (u v y z t s l₁ n₁ l₂ n₂ : ℝ) : Prop where
  l1 : 0 ≤ l₁
  l2 : 0 ≤ l₂
  gt : 0 < v + u * t
  gs : 0 < v + u * s
  ge : 0 < v + u * y - z
  c1 : u * v * t - (1 + u ^ 2) ≤ n₁ * (v + u * t)
  c2 : 1 + u ^ 2 - u * v * t ≤ l₁ * (v + u * t)
  c3 : (1 + v ^ 2) * t - u * v ≤ n₂ * (v + u * t)
  c4 : u * v - (1 + v ^ 2) * t ≤ l₂ * (v + u * t)
  d1 : u * v * s - (1 + u ^ 2) ≤ n₁ * (v + u * s)
  d2 : 1 + u ^ 2 - u * v * s ≤ l₁ * (v + u * s)
  d3 : (1 + v ^ 2) * s - u * v ≤ n₂ * (v + u * s)
  d4 : u * v - (1 + v ^ 2) * s ≤ l₂ * (v + u * s)
  e1 : v * (u * y - z) - (1 + u ^ 2) ≤ n₁ * (v + u * y - z)
  e2 : 1 + u ^ 2 - v * (u * y - z) ≤ l₁ * (v + u * y - z)
  e3 : (1 + v ^ 2) * y - u * (v - z) ≤ n₂ * (v + u * y - z)
  e4 : u * (v - z) - (1 + v ^ 2) * y ≤ l₂ * (v + u * y - z)
  m1 : n₁ * l₁ < 1 + u ^ 2
  m2 : n₂ * l₂ < 1 + v ^ 2
  m3 : n₁ * l₂ * (u * v) < (1 + u ^ 2) * (1 + v ^ 2)
  m4 : n₂ * l₁ * (u * v) < (1 + u ^ 2) * (1 + v ^ 2)

/-- **`A` and `B` change**: without an axis, or with `e₁`, or with `e₂`. -/
theorem Conf.ab (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) {l₁ n₁ l₂ n₂ : ℝ} (b : AB u v y z t s l₁ n₁ l₂ n₂) (G : Set (Fin 3)) (G1 : G.Subsingleton) (G2 : (2 : Fin 3) ∉ G)
    (g0 : (0 : Fin 3) ∈ G → 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 1 + u ^ 2 ≤ l₁ * v ∧ u ≤ l₂) (g1 : (1 : Fin 3) ∈ G → v ≤ n₁ ∧ 1 + v ^ 2 ≤ n₂ * u) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  have S0 : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
  have uv := mul_pos u0 v0
  refine drop_bounds k (m := 0) (n := 1) (by decide) (G := G) G1 (fun j hj p => by fin_cases j <;> first | exact (G2 hj).elim | (revert p; decide)) (Or.inr ⟨by decide, by decide⟩) (N := !₂[v, u, -1]) (w₁ := !₂[1 + u ^ 2, -(u * v), v]) (w₂ := !₂[u * v, -(1 + v ^ 2), -u])
    (nz (Or.inr (Or.inr (by norm_num)))) (nz (Or.inl (by positivity))) (nz (Or.inl uv.ne'))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [h0, ip3]; ring) (by rw [h1, ip3]; ring) (by rw [h0, ip3]; ring) (by rw [h1, ip3]; ring) (by rw [ip3, show (1 + u ^ 2) * (u * v) + -(u * v) * -(1 + v ^ 2) + v * -u = (u * v) * (1 + u ^ 2 + v ^ 2) by ring]; positivity) l₁ n₁ l₂ n₂ b.l1 b.l2 ?_
    (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_right b.m1 S0; linarith) (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_right b.m2 S0; linarith)
    (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right b.m3 (mul_pos S0 S0); linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right b.m4 (mul_pos S0 S0); linarith)
  rintro a (⟨p, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · exact (p0' rfl).elim
    · exact (p1 rfl).elim
    · refine bd (g := v + u * t) (s₁ := 1 + u ^ 2 - u * v * t) (s₂ := u * v - (1 + v ^ 2) * t) b.gt ?_ ?_ ?_ (by linarith [b.c1]) b.c2 (by linarith [b.c3]) b.c4 <;> (change ⟪x (q 2), _⟫_ℝ = _; rw [h2, ip3]; ring)
    · refine bd (g := v + u * s) (s₁ := 1 + u ^ 2 - u * v * s) (s₂ := u * v - (1 + v ^ 2) * s) b.gs ?_ ?_ ?_ (by linarith [b.d1]) b.d2 (by linarith [b.d3]) b.d4 <;> (change ⟪x (q 3), _⟫_ℝ = _; rw [h3, ip3]; ring)
    · refine bd (g := v + u * y - z) (s₁ := 1 + u ^ 2 - v * (u * y - z)) (s₂ := u * (v - z) - (1 + v ^ 2) * y) b.ge ?_ ?_ ?_ (by linarith [b.e1]) b.e2 (by linarith [b.e3]) b.e4 <;> (change ⟪x (q 4), _⟫_ℝ = _; rw [h4, ip3]; ring)
  · obtain ⟨κ, κ0, hf⟩ := ha j
    have l1 := b.l1; have l2 := b.l2
    fin_cases j
    · obtain ⟨a1, a2, a3, a4⟩ := g0 hj
      have := mul_nonneg a1 v0.le; have := mul_nonneg a2 v0.le; have := mul_le_mul_of_nonneg_right a4 v0.le
      refine bdm (κ := κ) (g := v) (s₁ := 1 + u ^ 2) (s₂ := u * v) κ0 v0 ?_ ?_ ?_ (by linarith [sq_nonneg u]) a3 (by linarith) this <;> (change ⟪x (ax 0), _⟫_ℝ = _; rw [show x (ax 0) = _ from hf]; change ⟪κ • (!₂[1, 0, 0] : E), _⟫_ℝ = _; rw [real_inner_smul_left, ip3]; ring)
    · obtain ⟨a1, a2⟩ := g1 hj
      have := mul_nonneg l1 u0.le; have := mul_nonneg l2 u0.le; have := mul_le_mul_of_nonneg_right a1 u0.le
      refine bdm (κ := κ) (g := u) (s₁ := -(u * v)) (s₂ := -(1 + v ^ 2)) κ0 u0 ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith [sq_nonneg v]) <;> (change ⟪x (ax 1), _⟫_ℝ = _; rw [show x (ax 1) = _ from hf]; change ⟪κ • (!₂[0, 1, 0] : E), _⟫_ℝ = _; rw [real_inner_smul_left, ip3]; ring)
    · exact (G2 hj).elim

/-- The bounds for the retained rays when `A` and `B` change, the blocker `D = (1,-d,0)` with `u d > v`, so of negative height. -/
structure ABn (u v y z t d l₁ n₁ l₂ n₂ : ℝ) : Prop where
  l1 : 0 ≤ l₁
  l2 : 0 ≤ l₂
  gt : 0 < v + u * t
  gs : 0 < u * d - v
  ge : 0 < v + u * y - z
  c1 : u * v * t - (1 + u ^ 2) ≤ n₁ * (v + u * t)
  c2 : 1 + u ^ 2 - u * v * t ≤ l₁ * (v + u * t)
  c3 : (1 + v ^ 2) * t - u * v ≤ n₂ * (v + u * t)
  c4 : u * v - (1 + v ^ 2) * t ≤ l₂ * (v + u * t)
  d1 : 1 + u ^ 2 + u * v * d ≤ n₁ * (u * d - v)
  d2 : -(1 + u ^ 2 + u * v * d) ≤ l₁ * (u * d - v)
  d3 : u * v + (1 + v ^ 2) * d ≤ n₂ * (u * d - v)
  d4 : -(u * v + (1 + v ^ 2) * d) ≤ l₂ * (u * d - v)
  e1 : v * (u * y - z) - (1 + u ^ 2) ≤ n₁ * (v + u * y - z)
  e2 : 1 + u ^ 2 - v * (u * y - z) ≤ l₁ * (v + u * y - z)
  e3 : (1 + v ^ 2) * y - u * (v - z) ≤ n₂ * (v + u * y - z)
  e4 : u * (v - z) - (1 + v ^ 2) * y ≤ l₂ * (v + u * y - z)
  m1 : n₁ * l₁ < 1 + u ^ 2
  m2 : n₂ * l₂ < 1 + v ^ 2
  m3 : n₁ * l₂ * (u * v) < (1 + u ^ 2) * (1 + v ^ 2)
  m4 : n₂ * l₁ * (u * v) < (1 + u ^ 2) * (1 + v ^ 2)

/-- **`A` and `B` change**: without an axis, or with `e₁`, or with `e₂`. -/
theorem Conf.abn {d : ℝ} (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) {l₁ n₁ l₂ n₂ : ℝ} (b : ABn u v y z t d l₁ n₁ l₂ n₂) (G : Set (Fin 3)) (G1 : G.Subsingleton) (G2 : (2 : Fin 3) ∉ G)
    (g0 : (0 : Fin 3) ∈ G → 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 1 + u ^ 2 ≤ l₁ * v ∧ u ≤ l₂) (g1 : (1 : Fin 3) ∈ G → v ≤ n₁ ∧ 1 + v ^ 2 ≤ n₂ * u) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  have S0 : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
  have uv := mul_pos u0 v0
  refine drop_bounds k (m := 0) (n := 1) (by decide) (G := G) G1 (fun j hj p => by fin_cases j <;> first | exact (G2 hj).elim | (revert p; decide)) (Or.inr ⟨by decide, by decide⟩) (N := !₂[v, u, -1]) (w₁ := !₂[1 + u ^ 2, -(u * v), v]) (w₂ := !₂[u * v, -(1 + v ^ 2), -u])
    (nz (Or.inr (Or.inr (by norm_num)))) (nz (Or.inl (by positivity))) (nz (Or.inl uv.ne'))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [h0, ip3]; ring) (by rw [h1, ip3]; ring) (by rw [h0, ip3]; ring) (by rw [h1, ip3]; ring) (by rw [ip3, show (1 + u ^ 2) * (u * v) + -(u * v) * -(1 + v ^ 2) + v * -u = (u * v) * (1 + u ^ 2 + v ^ 2) by ring]; positivity) l₁ n₁ l₂ n₂ b.l1 b.l2 ?_
    (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_right b.m1 S0; linarith) (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_right b.m2 S0; linarith)
    (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right b.m3 (mul_pos S0 S0); linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right b.m4 (mul_pos S0 S0); linarith)
  rintro a (⟨p, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · exact (p0' rfl).elim
    · exact (p1 rfl).elim
    · refine bd (g := v + u * t) (s₁ := 1 + u ^ 2 - u * v * t) (s₂ := u * v - (1 + v ^ 2) * t) b.gt ?_ ?_ ?_ (by linarith [b.c1]) b.c2 (by linarith [b.c3]) b.c4 <;> (change ⟪x (q 2), _⟫_ℝ = _; rw [h2, ip3]; ring)
    · refine bdm (κ := -1) (g := u * d - v) (s₁ := -(1 + u ^ 2 + u * v * d)) (s₂ := -(u * v + (1 + v ^ 2) * d)) (by norm_num) b.gs ?_ ?_ ?_ (by linarith [b.d1]) b.d2 (by linarith [b.d3]) b.d4 <;> (change ⟪x (q 3), _⟫_ℝ = _; rw [h3, ip3]; ring)
    · refine bd (g := v + u * y - z) (s₁ := 1 + u ^ 2 - v * (u * y - z)) (s₂ := u * (v - z) - (1 + v ^ 2) * y) b.ge ?_ ?_ ?_ (by linarith [b.e1]) b.e2 (by linarith [b.e3]) b.e4 <;> (change ⟪x (q 4), _⟫_ℝ = _; rw [h4, ip3]; ring)
  · obtain ⟨κ, κ0, hf⟩ := ha j
    have l1 := b.l1; have l2 := b.l2
    fin_cases j
    · obtain ⟨a1, a2, a3, a4⟩ := g0 hj
      have := mul_nonneg a1 v0.le; have := mul_nonneg a2 v0.le; have := mul_le_mul_of_nonneg_right a4 v0.le
      refine bdm (κ := κ) (g := v) (s₁ := 1 + u ^ 2) (s₂ := u * v) κ0 v0 ?_ ?_ ?_ (by linarith [sq_nonneg u]) a3 (by linarith) this <;> (change ⟪x (ax 0), _⟫_ℝ = _; rw [show x (ax 0) = _ from hf]; change ⟪κ • (!₂[1, 0, 0] : E), _⟫_ℝ = _; rw [real_inner_smul_left, ip3]; ring)
    · obtain ⟨a1, a2⟩ := g1 hj
      have := mul_nonneg l1 u0.le; have := mul_nonneg l2 u0.le; have := mul_le_mul_of_nonneg_right a1 u0.le
      refine bdm (κ := κ) (g := u) (s₁ := -(u * v)) (s₂ := -(1 + v ^ 2)) κ0 u0 ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith [sq_nonneg v]) <;> (change ⟪x (ax 1), _⟫_ℝ = _; rw [show x (ax 1) = _ from hf]; change ⟪κ • (!₂[0, 1, 0] : E), _⟫_ℝ = _; rw [real_inner_smul_left, ip3]; ring)
    · exact (G2 hj).elim

end AB

/-- **`B` and `E` change**, `e₂` is added (064v section 8); here the projections of `A` and `E` at `B` are perpendicular: `J y = u (v - z)`. -/
theorem Conf.be {u v y z t d : ℝ} (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (d0 : 0 < d) (dv : v < u * d) (t1 : u * v < (1 + v ^ 2) * t) (e : (1 + v ^ 2) * y = u * (v - z))
    (zz : z < v + u * y) (c : v * y * ((1 + v * z) * (v + u * t)) < (1 + y ^ 2 + z ^ 2) * ((1 + v ^ 2) * t - u * v)) : False := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨κ, κ0, hf⟩ := ha 1
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have S0 : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
  have uv := mul_pos u0 v0
  have g0 := sub_pos.2 t1
  have t0 : 0 < t := pos_of_mul_pos_right (by linarith : 0 < (1 + v ^ 2) * t) J0.le
  have w0 : 0 < 1 + v * z := by positivity
  obtain ⟨l, hl⟩ : ∃ l, l = (v + u * t) / ((1 + v ^ 2) * t - u * v) := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; exact div_pos (by positivity) g0
  have hl : l * ((1 + v ^ 2) * t - u * v) = v + u * t := by rw [hl]; exact div_mul_cancel₀ _ g0.ne'
  have lu : u ≤ l * (1 + v ^ 2) := by
    refine le_of_mul_le_mul_right (?_ : _ * ((1 + v ^ 2) * t - u * v) ≤ _ * ((1 + v ^ 2) * t - u * v)) g0
    rw [show l * (1 + v ^ 2) * ((1 + v ^ 2) * t - u * v) = (l * ((1 + v ^ 2) * t - u * v)) * (1 + v ^ 2) by ring, hl]
    have := mul_pos v0 S0; linarith
  have key : v * y * (l * (1 + v * z)) < 1 + y ^ 2 + z ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * ((1 + v ^ 2) * t - u * v) < _ * ((1 + v ^ 2) * t - u * v)) g0.le
    rw [show v * y * (l * (1 + v * z)) * ((1 + v ^ 2) * t - u * v) = (l * ((1 + v ^ 2) * t - u * v)) * (v * y * (1 + v * z)) by ring, hl]; linarith
  have vy := mul_pos v0 y0
  have N2 : ⟪(!₂[-(u * v), 1 + v ^ 2, u] : E), !₂[-(u * v), 1 + v ^ 2, u]⟫_ℝ = (1 + v ^ 2) * (1 + u ^ 2 + v ^ 2) := by rw [ip3]; ring
  have W2 : ⟪(!₂[z * (1 + v ^ 2) - u * y, u * (1 + v * z), -(1 + v ^ 2 + u * v * y)] : E), !₂[z * (1 + v ^ 2) - u * y, u * (1 + v * z), -(1 + v ^ 2 + u * v * y)]⟫_ℝ = (1 + y ^ 2 + z ^ 2) * ((1 + v ^ 2) * (1 + u ^ 2 + v ^ 2)) := by
    rw [ip3]; linear_combination (-((1 + v ^ 2) * y + u * z - u * v)) * e
  have W12 : ⟪(!₂[v, u, -1] : E), !₂[z * (1 + v ^ 2) - u * y, u * (1 + v * z), -(1 + v ^ 2 + u * v * y)]⟫_ℝ = (1 + u ^ 2 + v ^ 2) * (1 + v * z) := by rw [ip3]; ring
  have W1 : ⟪(!₂[v, u, -1] : E), !₂[v, u, -1]⟫_ℝ = 1 + u ^ 2 + v ^ 2 := by rw [ip3]; ring
  have JS := mul_pos J0 S0
  have lz := mul_pos l0 w0
  refine drop_bounds k (m := 1) (n := 4) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[-(u * v), 1 + v ^ 2, u]) (w₁ := !₂[v, u, -1]) (w₂ := !₂[z * (1 + v ^ 2) - u * y, u * (1 + v * z), -(1 + v ^ 2 + u * v * y)])
    (nz (Or.inr (Or.inr u0.ne'))) (nz (Or.inl v0.ne')) (nz (Or.inr (Or.inl (mul_pos u0 w0).ne')))
    (by rw [ip3]; ring) (by rw [ip3]; linear_combination (-(u * v)) * 0) (by rw [h1, ip3]; ring) (by rw [h4, ip3]; linarith) (by rw [h1, ip3]; ring) (by rw [h4, ip3]; ring) (by rw [W12]; positivity) l 0 (l * (1 + v * z)) (v * y) l0.le lz.le ?_
    (by rw [W1]; linarith) (by rw [N2, W2]; have := mul_lt_mul_of_pos_right key JS; linarith) (by rw [N2, W1, W2, W12, zero_mul, zero_mul, zero_mul]; positivity)
    (by rw [N2, W1, W2, W12]; have := mul_lt_mul_of_pos_right key (mul_pos JS S0); linarith)
  have u2v : 0 < u ^ 2 * v := by positivity
  have lw := mul_le_mul_of_nonneg_right lu w0.le
  have ld := mul_le_mul_of_nonneg_right lu d0.le
  have ldw := mul_le_mul_of_nonneg_right ld w0.le
  have luv := mul_pos l0 uv
  have luvw := mul_pos luv w0
  rintro a (⟨p, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · refine bd (g := 1 + u ^ 2 + v ^ 2) (s₁ := 0) (s₂ := -(v * y * (1 + u ^ 2 + v ^ 2))) S0 ?_ ?_ ?_ (by linarith) (by have := mul_pos l0 S0; linarith) (by linarith) (by have := mul_pos lz S0; have := mul_pos vy S0; linarith)
      · change ⟪x (q 0), _⟫_ℝ = _; rw [h0, ip3]; ring
      · change ⟪x (q 0), _⟫_ℝ = _; rw [h0, ip3]; ring
      · change ⟪x (q 0), _⟫_ℝ = _; rw [h0, ip3]; linear_combination v * e
    · exact (p0' rfl).elim
    · have a1 : 0 < u * t * (1 + v * z) := by positivity
      have a2 := mul_pos vy g0
      refine bd (g := (1 + v ^ 2) * t - u * v) (s₁ := v + u * t) (s₂ := z * (1 + v ^ 2) - u * y + t * (u * (1 + v * z))) g0 ?_ ?_ ?_ (by have := mul_pos u0 t0; linarith) hl.ge ?_ ?_
      iterate 3 (change ⟪x (q 2), _⟫_ℝ = _; rw [h2, ip3]; ring)
      · have i1 : u * y * (1 + v ^ 2) = u ^ 2 * (v - z) := by linear_combination u * e
        have i2 := mul_lt_mul_of_pos_left t1 u0
        have i3 : v * t * ((1 + v ^ 2) * y + u * z) = v * t * (u * v) := by rw [e]; ring
        have i4 := mul_pos (pow_pos u0 2) z0
        have i5 := mul_pos z0 J0
        linarith
      · rw [show l * (1 + v * z) * ((1 + v ^ 2) * t - u * v) = (l * ((1 + v ^ 2) * t - u * v)) * (1 + v * z) by ring, hl]; linarith
    · have a1 := mul_pos J0 d0
      have a2 := mul_pos vy (by positivity : 0 < u * v + (1 + v ^ 2) * d)
      refine bdm (κ := -1) (g := u * v + (1 + v ^ 2) * d) (s₁ := u * d - v) (s₂ := u * y - z * (1 + v ^ 2) + d * (u * (1 + v * z))) (by norm_num) (by positivity) ?_ ?_ ?_ (by linarith) (by linarith) ?_ ?_
      iterate 3 (change ⟪x (q 3), _⟫_ℝ = _; rw [h3, ip3]; ring)
      · have := mul_lt_mul_of_pos_right dv w0; linarith
      · refine le_trans (?_ : _ ≤ u * d * (1 + v * z) + l * (u * v) * (1 + v * z)) (by linarith)
        have i1 : u * y ≤ l * (u * v) * (1 + v * z) := by
          refine le_of_mul_le_mul_right (?_ : _ * (1 + v ^ 2) ≤ _ * (1 + v ^ 2)) J0
          have b1 := mul_le_mul_of_nonneg_left lw uv.le
          have b2 := mul_pos (pow_pos u0 2) z0
          have b3 := mul_pos u2v (mul_pos v0 z0)
          have b4 : u * y * (1 + v ^ 2) = u ^ 2 * (v - z) := by linear_combination u * e
          rw [b4]; linarith
        have := mul_pos z0 J0; linarith
    · exact (p1 rfl).elim
  · obtain rfl : j = 1 := hj
    have a1 := mul_pos vy J0
    have a2 := mul_pos u0 w0
    refine bdm (κ := κ) (g := 1 + v ^ 2) (s₁ := u) (s₂ := u * (1 + v * z)) κ0 J0 ?_ ?_ ?_ (by linarith) lu (by linarith) (by linarith) <;> (rw [hf]; change ⟪κ • (!₂[0, 1, 0] : E), _⟫_ℝ = _; rw [real_inner_smul_left, ip3]; ring)

end DoubleGroup
