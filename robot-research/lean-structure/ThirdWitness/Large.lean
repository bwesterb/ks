import ThirdWitness.NegativeEnd

/-! # Type 4 with `V > 1` (064zk, section 9): the tests C, D and A, C, D, and the cases `x < 0` and `y ≤ 0 < Z` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior

namespace ThirdWitness

/-- **Test C, D**, for `V > 0`; `L = 1-V`, `s = 1 + b² n`. -/
theorem Fou.cd {b c V l n : ℝ} (h : Fou b c V l n) (V0 : 0 < V) (n0 : n ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₁ ≤ 1 - V) (b2 : (1 + c ^ 2) * l + (1 - V) ≤ l₁ * V) (A1 : -n₂ ≤ (1 - V) * V - l) (B2 : b ^ 2 + (1 - V) ≤ l₂)
    (D1 : -n₂ * n ^ 2 ≤ (1 + b ^ 2 * n) * n) (D2 : (1 + b ^ 2 * n) * n ≤ l₂ * n ^ 2) (F1 : -n₂ * (1 + c ^ 2) ≤ (1 + c ^ 2 * V) * (1 - V)) (F2 : (1 + c ^ 2 * V) * ((1 + c ^ 2) * l + (1 - V)) ≤ l₂ * ((1 + c ^ 2) * V))
    (c11 : n₁ * l₁ < (1 + c ^ 2) * l) (c22 : n₂ * l₂ < l * (1 + b ^ 2 + c ^ 2 * V ^ 2))
    (c12 : n₁ * l₂ * (1 + c ^ 2 * V) < (1 + c ^ 2) * l * (1 + b ^ 2 + c ^ 2 * V ^ 2)) (c21 : n₂ * l₁ * (1 + c ^ 2 * V) < (1 + c ^ 2) * l * (1 + b ^ 2 + c ^ 2 * V ^ 2)) : False := by
  obtain ⟨hB, hb, hc, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, -, κ, κ0, hf⟩ := axes k hb hc y0 y1 y2
  have b2' := pow_pos hb 2; have c2 := pow_pos hc 2
  have l0 : 0 < l := pos_of_mul_pos_right (by rw [← hB]; exact b2') c2.le
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have hbc := mul_pos hb hc
  have h0 : 0 < 1 + c ^ 2 * V := by positivity
  have D1' : -n₂ ≤ b ^ 2 + (1 - V) := by have := sq_nonneg (1 - V); linarith
  obtain ⟨L, hL⟩ : ∃ L, L = 1 - V := ⟨_, rfl⟩
  have hV : V = 1 - L := by linarith
  subst hV
  rw [sub_sub_cancel] at *
  clear hL
  obtain ⟨G, hG⟩ : ∃ G, G = (1 + c ^ 2) * l + L ^ 2 := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  have KG := mul_pos c2 G0
  have N2 : b * c * (b * c) + -(c * L) * -(c * L) + -b * -b = c ^ 2 * G := by rw [hG]; linear_combination (1 + c ^ 2) * hB
  have w11 : b * c * L * (b * c * L) + c * ((1 + c ^ 2) * l) * (c * ((1 + c ^ 2) * l)) + -(b * L) * -(b * L) = c ^ 2 * ((1 + c ^ 2) * l) * G := by rw [hG]; linear_combination (L ^ 2 * (1 + c ^ 2)) * hB
  have w12 : b * c * L * (b * c * (L * (1 - L) - l)) + c * ((1 + c ^ 2) * l) * (c * ((1 - L) * b ^ 2 + l)) + -(b * L) * -(b * (b ^ 2 + L)) = c ^ 2 * G * (l * (1 + c ^ 2 * (1 - L))) := by
    have e : b * c * L * (b * c * (L * (1 - L) - l)) + c * ((1 + c ^ 2) * l) * (c * ((1 - L) * b ^ 2 + l)) + -(b * L) * -(b * (b ^ 2 + L)) = b ^ 2 * c ^ 2 * L * (L * (1 - L) - l) + c ^ 2 * ((1 + c ^ 2) * l) * ((1 - L) * b ^ 2 + l) + b ^ 2 * L * (b ^ 2 + L) := by ring
    rw [e, hG, hB]; ring
  have w22 : b * c * (L * (1 - L) - l) * (b * c * (L * (1 - L) - l)) + c * ((1 - L) * b ^ 2 + l) * (c * ((1 - L) * b ^ 2 + l)) + -(b * (b ^ 2 + L)) * -(b * (b ^ 2 + L)) = c ^ 2 * G * (l * (1 + b ^ 2 + c ^ 2 * (1 - L) ^ 2)) := by
    have e : b * c * (L * (1 - L) - l) * (b * c * (L * (1 - L) - l)) + c * ((1 - L) * b ^ 2 + l) * (c * ((1 - L) * b ^ 2 + l)) + -(b * (b ^ 2 + L)) * -(b * (b ^ 2 + L)) = b ^ 2 * c ^ 2 * (L * (1 - L) - l) ^ 2 + c ^ 2 * ((1 - L) * b ^ 2 + l) ^ 2 + b ^ 2 * (b ^ 2 + L) ^ 2 := by ring
    rw [e, hG, hB]; ring
  have Nw : ⟪(!₂[b * c, -(c * L), -b] : E), !₂[b * c * (L * (1 - L) - l), c * ((1 - L) * b ^ 2 + l), -(b * (b ^ 2 + L))]⟫_ℝ = 0 := by
    have e : b * c * (b * c * (L * (1 - L) - l)) + -(c * L) * (c * ((1 - L) * b ^ 2 + l)) + -b * -(b * (b ^ 2 + L)) = b ^ 2 * c ^ 2 * (L * (1 - L) - l) - c ^ 2 * L * ((1 - L) * b ^ 2 + l) + b ^ 2 * (b ^ 2 + L) := by ring
    rw [ip3, e, hB]; ring
  have w20 : 0 < b * (b ^ 2 + L) ∨ b ^ 2 + L ≤ 0 := by
    rcases lt_or_ge 0 (b ^ 2 + L) with h | h
    · exact Or.inl (mul_pos hb h)
    · exact Or.inr h
  have vB : 0 < (1 - L) * b ^ 2 + l := by positivity
  refine drop_bounds k (m := 2) (n := 3) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[b * c, -(c * L), -b]) (w₁ := !₂[b * c * L, c * ((1 + c ^ 2) * l), -(b * L)]) (w₂ := !₂[b * c * (L * (1 - L) - l), c * ((1 - L) * b ^ 2 + l), -(b * (b ^ 2 + L))])
    (nz (Or.inl hbc.ne')) (nz (Or.inr (Or.inl (by positivity)))) (nz (Or.inr (Or.inl (mul_pos hc vB).ne')))
    (by rw [ip3]; linear_combination (L * (1 + c ^ 2)) * hB) Nw (by rw [y2, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y2, ip3]; ring) (by rw [y3, ip3]; ring)
    (by rw [ip3, w12]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_ ?_ ?_ ?_ ?_
  rotate_left
  · rw [ip3, ip3, N2, w11]; have := mul_lt_mul_of_pos_right c11 KG; linarith
  · rw [ip3, ip3, N2, w22]; have := mul_lt_mul_of_pos_right c22 KG; linarith
  · rw [ip3, ip3, ip3, ip3, N2, w11, w12, w22]; have := mul_lt_mul_of_pos_right c12 (mul_pos l0 (mul_pos KG KG)); linarith
  · rw [ip3, ip3, ip3, ip3, N2, w11, w12, w22]; have := mul_lt_mul_of_pos_right c21 (mul_pos l0 (mul_pos KG KG)); linarith
  have V2 := mul_pos V0 V0
  have Jl : 0 < (1 + c ^ 2) * l := by positivity
  have lB : -n₁ * (1 - L) ≤ (1 + c ^ 2) * l + L := by
    have := mul_le_mul_of_nonneg_right a1 V0.le; have := sq_nonneg L; linarith
  have uA : L ≤ l₁ := by
    refine le_of_mul_le_mul_right ?_ V0; have := sq_nonneg L; linarith
  have uA' : L * (1 - L) - l ≤ l₂ := by have := sq_nonneg L; linarith
  rintro a (⟨p, p0', p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · refine mkBd (m := b * c) (s := 1) (s₁ := L) (s₂ := L * (1 - L) - l) hbc.ne' one_ne_zero ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪u (z 0), _⟫_ℝ = _; rw [y0, ip3]; ring)
    · have g1 := mul_le_mul_of_nonneg_right lB V0.le; have g2 := mul_le_mul_of_nonneg_right b2 V0.le; have g3 := mul_le_mul_of_nonneg_right D1' V2.le; have g4 := mul_le_mul_of_nonneg_right B2 V2.le
      refine mkBd (m := b * c) (s := 1 - L) (s₁ := (1 + c ^ 2) * l + L) (s₂ := (b ^ 2 + L) * (1 - L)) hbc.ne' V0.ne' ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (change ⟪u (z 1), _⟫_ℝ = _; rw [y1, ip3]; ring)
    · exact (p0' rfl).elim
    · exact (p1 rfl).elim
    · have e2 : 1 * (b * c * (L * (1 - L) - l)) + b * (L * n) * (c * ((1 - L) * b ^ 2 + l)) + c * (1 + (1 + c ^ 2) * l * n) * -(b * (b ^ 2 + L)) = -(b * c * G) * (1 + b ^ 2 * n) := by rw [hG]; linear_combination (-(b * c) + b * c * n * L) * hB
      refine mkBd (m := -(b * c * G)) (s := n) (s₁ := 0) (s₂ := 1 + b ^ 2 * n) (neg_ne_zero.2 (mul_pos hbc G0).ne') n0 ?_ ?_ ?_ (by have := mul_nonneg hn₁ (sq_nonneg n); linarith) (by have := mul_nonneg hl₁ (sq_nonneg n); linarith) D1 D2
      · change ⟪u (z 4), _⟫_ℝ = _; rw [y4, ip3, hG]; ring
      · change ⟪u (z 4), _⟫_ℝ = _; rw [y4, ip3]; ring
      · change ⟪u (z 4), _⟫_ℝ = _; rw [y4, ip3]; exact e2
  · rw [Set.mem_singleton_iff.1 hj, hf]
    obtain ⟨P, hP⟩ : ∃ P, P = 1 + t ^ 2 := ⟨_, rfl⟩
    have P1 : 1 ≤ P := by rw [hP]; have := sq_nonneg t; linarith
    have bt : b * c * t = P := by rw [hP]; linarith
    obtain ⟨g, hg⟩ : ∃ g, g = (1 + c ^ 2) * (L * P + b ^ 2) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (1 + c ^ 2) * P - c ^ 2 * L := ⟨_, rfl⟩
    have r0 : 0 < r := by rw [hr]; have := mul_le_mul_of_nonneg_left P1 J0.le; have := mul_pos c2 V0; linarith
    have up : L * r ≤ g := by have : 0 ≤ (1 + c ^ 2) * b ^ 2 + c ^ 2 * L ^ 2 := by positivity
                              rw [hr, hg]; linarith
    have lo : g * (1 - L) ≤ r * ((1 + c ^ 2) * l + L) := by
      have e : r * ((1 + c ^ 2) * l + L) - g * (1 - L) = G * ((1 + c ^ 2) * P - c ^ 2) := by rw [hr, hg, hG, hB]; ring
      have : 0 ≤ G * ((1 + c ^ 2) * P - c ^ 2) := mul_nonneg G0.le (by have := mul_le_mul_of_nonneg_left P1 J0.le; linarith)
      linarith
    have i1 : -n₁ * r ≤ g := by have := mul_le_mul_of_nonneg_right a1 r0.le; linarith
    have i2 : g ≤ l₁ * r := by refine le_of_mul_le_mul_right ?_ V0; have := mul_le_mul_of_nonneg_left b2 r0.le; linarith
    obtain ⟨H, hH⟩ : ∃ H, H * (1 + c ^ 2) = 1 + c ^ 2 * (1 - L) := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
    have H0 : 0 < H := pos_of_mul_pos_left (by rw [hH]; exact h0) J0.le
    have F1' : -n₂ ≤ H * L := by refine le_of_mul_le_mul_right ?_ J0; have : H * L * (1 + c ^ 2) = (1 + c ^ 2 * (1 - L)) * L := by rw [← hH]; ring
                                 linarith
    have F2' : H * ((1 + c ^ 2) * l + L) ≤ l₂ * (1 - L) := by
      refine le_of_mul_le_mul_right ?_ J0; have : H * ((1 + c ^ 2) * l + L) * (1 + c ^ 2) = (1 + c ^ 2 * (1 - L)) * ((1 + c ^ 2) * l + L) := by rw [← hH]; ring
      linarith
    have i3 : -n₂ * r ≤ H * g := by have := mul_le_mul_of_nonneg_right F1' r0.le; have := mul_le_mul_of_nonneg_left up H0.le; linarith
    have i4 : H * g ≤ l₂ * r := by
      refine le_of_mul_le_mul_right ?_ V0; have := mul_le_mul_of_nonneg_left lo H0.le; have := mul_le_mul_of_nonneg_left F2' r0.le; linarith
    have j1 := mul_le_mul_of_nonneg_right i1 r0.le; have j2 := mul_le_mul_of_nonneg_right i2 r0.le; have j3 := mul_le_mul_of_nonneg_right i3 r0.le; have j4 := mul_le_mul_of_nonneg_right i4 r0.le
    refine mkBd (m := κ / c) (s := r) (s₁ := g) (s₂ := H * g) (div_ne_zero κ0 hc.ne') r0.ne' ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> (rw [real_inner_smul_left, ip3, div_mul_eq_mul_div, eq_div_iff hc.ne'])
    · rw [hr]; linear_combination (κ * (1 + c ^ 2)) * bt
    · rw [hg]; linear_combination (κ * L * (1 + c ^ 2)) * bt - (κ * (1 + c ^ 2)) * hB
    · have : H * g = (1 + c ^ 2 * (1 - L)) * (L * P + b ^ 2) := by rw [hg, ← hH]; ring
      rw [this]; linear_combination (κ * (c ^ 2 * (L * (1 - L) - l) + b ^ 2 + L)) * bt + (κ * (P - 1)) * hB

set_option maxHeartbeats 1000000 in
/-- **Drop `A, C, D`, prescribe the axis of `C`** (064zk, section 9): all slopes are at most zero. -/
theorem Sf.acd {B K V l n x y Z P : ℝ} (h : Sf B K V l n) (V1 : 1 < V) (hx : x = (1 - V) * n) (hy : y = 1 + (1 + K) * l * n) (hZ : Z = (1 + B + K * V ^ 2) * x - (1 + B * x + K * V * y)) (hP : P = (1 + B) * y - V * (1 + B * x))
    (x0 : x ≠ 0) (xy : x * y ≤ 0) (xy' : x * (y - 1) ≤ 0) (ZP : Z * P < 0) (i : Z * (P - (1 + B + K * V ^ 2) + (1 + B * x + K * V * y)) ≤ 0) : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have V0 : 0 < V := by linarith
  obtain ⟨b, c, hb, hc, hBl, hb0, hc0, Y, v, F, t₀, z, ax, k, v0, v1, v2, v3, v4⟩ := h
  rw [← hx, ← hc, ← hy] at v4
  obtain ⟨t, t0, tt, -, -, fC⟩ := axes k hb0 hc0 v0 v1 v2
  have cV : 0 < c * V := mul_pos hc0 V0
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + b ^ 2 + (c * V) ^ 2 := ⟨_, rfl⟩
  have hN' : 1 + B + K * V ^ 2 = N := by rw [hN, hb, hc]; ring
  rw [hN'] at hZ i
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 + B * x + K * V * y := ⟨_, rfl⟩
  rw [← hε] at hZ i
  have qB : 1 + B = 1 + b * b + c * V * 0 := by rw [hb]; ring
  have qE : ε = 1 + b * (b * x) + c * V * (c * y) := by rw [hε, hb, hc]; ring
  have eP : N * y - ε * V = P := by rw [← hN', hε, hP]; ring
  have bc : 0 < b * c := mul_pos hb0 hc0
  obtain ⟨r, hr'⟩ : ∃ r, r = 1 / (c * V) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr']; positivity
  have rc : r * (c * V) = 1 := by rw [hr']; field_simp
  obtain ⟨g, hg⟩ : ∃ g : E, g = r • !₂[1, b, c * V] := ⟨_, rfl⟩
  have B' : pj g (v (z 1)) = (r ^ 2) • !₂[N * 1 - (1 + B), N * b - (1 + B) * b, N * 0 - (1 + B) * (c * V)] := by rw [hg, UnequalIntervals.pjs, v1, pjE hN qB]
  have E' : pj g (v (z 4)) = (r ^ 2) • !₂[N * 1 - ε, N * (b * x) - ε * b, N * (c * y) - ε * (c * V)] := by rw [hg, UnequalIntervals.pjs, v4, pjE hN qE]
  have rr : 0 < r ^ 2 := by positivity
  have rrr : 0 < r ^ 2 * r ^ 2 := by positivity
  have hH : 0 < 1 + B := by rw [hb]; positivity
  have NH : N - (1 + B) = (c * V) ^ 2 := by rw [hN, hb]; ring
  have NH0 : 0 < N - (1 + B) := by rw [NH]; positivity
  have Z0 : Z ≠ 0 := by rintro rfl; rw [zero_mul] at ZP; exact lt_irrefl _ ZP
  refine PathTwoInteriors.triNeg k (m := 0) (n := 2) (o := 3) (p₁ := 1) (p₂ := 4) (by decide) (by decide) (by decide) (j := 2) (by decide) (by decide) (e₁ := !₂[1, 0, 0]) (e₂ := !₂[0, 1, 0]) (e₃ := !₂[0, 0, 1]) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1) (γ₃ := c * V) (s := c) (t := r) (h := r * b) (σ := c) (g := g) one_ne_zero one_ne_zero cV.ne' (by rw [v0, one_smul]) ?_ ?_ ?_ (by rw [ip3, ip3]; ring) hc0.le r0.le (by positivity) ?_ !₂[c * t, 1, -t] fC ?_ (Or.inr (by rw [ip3, ip3]; ring)) ?_ ?_ ?_ ?_ ?_
  · rw [v2]; ext i; fin_cases i <;> simp
  · rw [hg]; ext i; fin_cases i <;> simp; exact rc
  · rw [hg, smul_smul, mul_comm, rc, one_smul, v3]
  · refine lt_of_mul_lt_mul_right (?_ : _ * (c * V) < _ * (c * V)) cV.le
    have : c * r * (c * V) = c * (r * (c * V)) := by ring
    rw [this, rc]; have := mul_lt_mul_of_pos_left V1 hc0; linarith
  · refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply one_ne_zero (α := ℝ); linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; have : 0 < (1 + c * c) * t := by positivity
      linarith
  · rw [v1]; refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply hb0.ne'; linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; linarith
  · rw [v4]; refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply mul_ne_zero hb0.ne' x0; linarith
    · rw [ip3]; have := mul_le_mul_of_nonneg_left xy bc.le; linarith
    · rw [ip3, ip3]; have := mul_le_mul_of_nonneg_left xy' bc.le; linarith
  · have q1 : 0 < b * (N - (1 + B)) := mul_pos hb0 NH0
    have q2 : 0 < (1 + B) * (c * V) := mul_pos hH cV
    have q3 : 0 < c * (N - (1 + B)) := mul_pos hc0 NH0
    rw [B']; refine ⟨?_, ?_, ?_⟩ <;> rw [real_inner_smul_left, ip3]
    · intro h; rcases mul_eq_zero.1 h with h | h
      · exact rr.ne' h
      · apply q1.ne'; linarith
    · rw [real_inner_smul_left, ip3]; have := mul_pos rrr (mul_pos q1 q2); linarith
    · rw [real_inner_smul_left, real_inner_smul_left, ip3, ip3]; have := mul_pos rrr (mul_pos q1 q2); have := mul_pos rrr (mul_pos q1 q3); linarith
  · have e1 : N * (b * x) - ε * b = b * Z := by rw [hZ]; ring
    have e2 : N * (c * y) - ε * (c * V) = c * P := by rw [← eP]; ring
    rw [E', e1, e2]; refine ⟨?_, ?_, ?_⟩ <;> rw [real_inner_smul_left, ip3]
    · intro h; rcases mul_eq_zero.1 h with h | h
      · exact rr.ne' h
      · apply mul_ne_zero hb0.ne' Z0; linarith
    · rw [real_inner_smul_left, ip3]; have := mul_pos rrr (mul_pos bc (neg_pos.2 ZP)); linarith
    · rw [real_inner_smul_left, real_inner_smul_left, ip3, ip3]; have := mul_nonneg rrr.le (mul_nonneg bc.le (neg_nonneg.2 i)); linarith
  · have e1 : N * (b * x) - ε * b = b * Z := by rw [hZ]; ring
    rw [B', E', e1, v4, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ip3, ip3, ip3]
    have e : (N * 1 - (1 + B)) * 1 + (N * b - (1 + B) * b) * (b * x) + (N * 0 - (1 + B) * (c * V)) * (c * y) = -(K * V * P) := by
      have a : N * (1 + B * x) - (1 + B) * ε = -(K * V * P) := by rw [← hN', hε, hP]; ring
      rw [← a]; linear_combination (-(N * x)) * hb + (1 + B) * qE
    rw [e]
    have := mul_pos (mul_pos rrr rr) (mul_pos (mul_pos (mul_pos hb0 NH0) hb0) (mul_pos (mul_pos K0 V0) (neg_pos.2 ZP))); linarith

/-- **Section 9, `x < 0`.** -/
theorem Sf.large_one {B K V l n : ℝ} (h : Sf B K V l n) (V1 : 1 < V) (n0 : 0 < n) : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have V0 : 0 < V := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = (V - 1) * n := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 + (1 + K) * l * n := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact mul_pos (by linarith) n0
  have ln := mul_pos l0 n0
  have y1 : 1 < y := by rw [hy]; have := mul_pos K0 ln; linarith
  have y0 : 0 < y := by linarith
  have hx' : -X = (1 - V) * n := by rw [hX]; ring
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + B + K * V ^ 2 := ⟨_, rfl⟩
  have KV2 := mul_pos K0 (pow_pos V0 2)
  rcases lt_or_ge l (V * (1 + B)) with c | c
  · -- A, B
    obtain ⟨q, hq⟩ : ∃ q, q * V = 1 := ⟨_, div_mul_cancel₀ _ V0.ne'⟩
    obtain ⟨p, hp⟩ : ∃ p, p * y = X := ⟨_, div_mul_cancel₀ _ y0.ne'⟩
    obtain ⟨p', hp'⟩ : ∃ p', p' * y = 1 + X := ⟨_, div_mul_cancel₀ _ y0.ne'⟩
    have q0 : 0 < q := pos_of_mul_pos_left (by rw [hq]; exact one_pos) V0.le
    have p0 : 0 < p := pos_of_mul_pos_left (by rw [hp]; exact X0) y0.le
    have lX : l * X ≤ V * (y - 1) := by
      have : V * (y - 1) - l * X = l * n * (1 + K * V) := by rw [hy, hX]; ring
      have := mul_pos ln (by positivity : 0 < 1 + K * V); linarith
    have c11 : p * q * l < 1 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (V * y) < _ * (V * y)) (mul_pos V0 y0).le
      have : p * q * l * (V * y) = (q * V) * (l * (p * y)) := by ring
      rw [this, hq, hp]; linarith
    have c21 : max 1 p' * q * l < 1 + B := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (V * y) < _ * (V * y)) (mul_pos V0 y0).le
      have : max 1 p' * q * l * (V * y) = (q * V) * (l * (max 1 p' * y)) := by ring
      rw [this, hq]
      rcases max_choice 1 p' with e | e <;> rw [e]
      · have := mul_lt_mul_of_pos_right c y0; linarith
      · rw [hp']; have := mul_pos (mul_pos V0 B0) (by linarith : 0 < y - 1); linarith
    have m1 : 1 ≤ max 1 p' := le_max_left _ _
    have m2 : p' ≤ max 1 p' := le_max_right _ _
    generalize max 1 p' = n₂ at c21 m1 m2
    have r1 := mul_lt_mul_of_pos_left c11 K0; have r2 := mul_lt_mul_of_pos_left c21 K0
    have y2 := pow_pos y0 2
    have s1 := mul_le_mul_of_nonneg_right m2 y2.le
    have s2 : p' * y ^ 2 = (1 + X) * y := by rw [← hp']; ring
    have s3 : p * y ^ 2 = X * y := by rw [← hp]; ring
    have s4 : q * V ^ 2 = V := by linear_combination V * hq
    have s5 := mul_pos X0 y0; have s6 := mul_pos q0 y2; have s7 := mul_pos p0 (pow_pos V0 2)
    obtain ⟨b, c, hb, hc, h⟩ := h
    have h' := h.2
    subst hb hc
    rw [← hx', ← hy] at h'
    exact h'.ab V0.ne' y0.ne' q p 0 n₂ q0.le le_rfl p0.le m1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [hB]; linarith) (by rw [mul_zero, zero_mul]; positivity) (by rw [mul_zero, zero_mul]; positivity) (by rw [hB] at r2 ⊢; linarith)
  · have KV : K * V < 1 := by
      by_contra d; push Not at d
      have := mul_le_mul_of_nonneg_right d l0.le
      have e : V * (1 + B) = V + K * V * l := by rw [hB]; ring
      linarith
    have B4 : 4 * V < B := by have := mul_lt_mul_of_pos_left KV B0; have := mul_le_mul_of_nonneg_right BK V0.le; linarith
    have NV : V < N := by rw [hN]; linarith
    have N1 : 1 < N := by linarith
    rcases lt_or_ge y N with yN | yN
    · -- B, D
      have Y0 : 0 < 1 + X := by linarith
      obtain ⟨p, hp⟩ : ∃ p, p * (1 + X) = y := ⟨_, div_mul_cancel₀ _ Y0.ne'⟩
      obtain ⟨m, hm⟩ : ∃ m, m * (1 + X) = (1 + B) * y - V * (1 - B * X) := ⟨_, div_mul_cancel₀ _ Y0.ne'⟩
      have pN : max 1 p < N := by
        refine max_lt N1 ?_
        refine lt_of_mul_lt_mul_right (?_ : _ * (1 + X) < _ * (1 + X)) Y0.le; rw [hp]; have := mul_pos (by linarith : 0 < N) X0; linarith
      have mN : max (1 + B) m < (1 + B) * N := by
        refine max_lt ?_ ?_
        · have := mul_lt_mul_of_pos_left N1 (by linarith : 0 < 1 + B); linarith
        · refine lt_of_mul_lt_mul_right (?_ : _ * (1 + X) < _ * (1 + X)) Y0.le; rw [hm]
          have := mul_lt_mul_of_pos_left yN (by linarith : 0 < 1 + B)
          have := mul_lt_mul_of_pos_right NV (mul_pos B0 X0); have := mul_pos (by linarith : 0 < N) X0; linarith
      have a1 : 1 ≤ max 1 p := le_max_left _ _
      have a2 : p ≤ max 1 p := le_max_right _ _
      have a3 : 1 + B ≤ max (1 + B) m := le_max_left _ _
      have a4 : m ≤ max (1 + B) m := le_max_right _ _
      generalize max 1 p = n₁ at *
      generalize max (1 + B) m = n₂ at *
      have c12 : n₁ * V * (1 + B) < l * N := by
        have := mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ n₁); have := mul_lt_mul_of_pos_left pN l0; linarith
      have c22 : n₂ * V < l * N := by
        have := mul_lt_mul_of_pos_right mN V0; have := mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ N); linarith
      have r1 := mul_lt_mul_of_pos_left c12 K0; have r2 := mul_lt_mul_of_pos_left c22 K0
      have YY := mul_pos Y0 Y0
      have bN : B * N = K * (l * N) := by rw [hB]; ring
      have BN : 0 < B * N := mul_pos B0 (by linarith)
      have s1 := mul_le_mul_of_nonneg_right a2 YY.le; have s2 := mul_le_mul_of_nonneg_right a4 YY.le
      have s3 : p * ((1 + X) * (1 + X)) = y * (1 + X) := by rw [← hp]; ring
      have s4 : m * ((1 + X) * (1 + X)) = ((1 + B) * y - V * (1 - B * X)) * (1 + X) := by rw [← hm]; ring
      have s5 := mul_pos y0 Y0; have s6 := mul_pos (mul_pos (mul_pos V0 B0) X0) Y0; have s7 := mul_pos (mul_pos V0 X0) Y0; have s8 := mul_pos B0 s5
      obtain ⟨b, c, hb, hc, h⟩ := h
      have h' := h.2
      subst hb hc
      rw [← hx', ← hy] at h'
      exact h'.bd (by linarith) 0 n₁ V n₂ le_rfl V0.le a1 le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [mul_zero, zero_mul]; positivity) (by rw [← hN, bN]; linarith) (by rw [← hN, bN]; linarith) (by rw [mul_zero, zero_mul, ← hN]; exact BN)
    · -- A, C, D
      have KVy : 0 < K * V * y := by positivity
      have Z0 : (1 + B + K * V ^ 2) * -X - (1 + B * -X + K * V * y) < 0 := by have := mul_pos KV2 X0; linarith
      have P0 : 0 < (1 + B) * y - V * (1 + B * -X) := by have := mul_pos (mul_pos V0 B0) X0; have := mul_pos B0 y0; linarith
      refine h.acd V1 hx' hy rfl rfl (by linarith) (by have := mul_pos X0 y0; linarith) (by have := mul_pos X0 (by linarith : 0 < y - 1); linarith) (mul_neg_of_neg_of_pos Z0 P0) (mul_nonpos_of_nonpos_of_nonneg Z0.le ?_)
      have a1 := mul_pos (mul_pos B0 X0) (by linarith : 0 < V - 1)
      have a2 : V * (K * V) < V * 1 := mul_lt_mul_of_pos_left KV V0
      have a3 : B * B ≤ B * (y - 1) := mul_le_mul_of_nonneg_left (by linarith) B0.le
      have a4 := mul_pos B0 V0
      have a5 := mul_pos B0 B0
      have a6 : V * (K * V) = K * V ^ 2 := by ring
      linarith

/-- **Section 9, `y ≤ 0 < x`, `Z > 0`.** -/
theorem Sf.large_two {B K V l m : ℝ} (h : Sf B K V l (-m)) (V1 : 1 < V) (m0 : 0 < m) (y0 : 1 - (1 + K) * l * m ≤ 0)
    (Z0 : 0 < (1 + B + K * V ^ 2) * ((V - 1) * m) - (1 + B * ((V - 1) * m) + K * V * (1 - (1 + K) * l * m))) : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have V0 : 0 < V := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (V - 1) * m := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = -(1 - (1 + K) * l * m) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact mul_pos (by linarith) m0
  have hx' : x = (1 - V) * -m := by rw [hx]; ring
  have hy' : -w = 1 + (1 + K) * l * -m := by rw [hw]; ring
  have w0 : 0 ≤ w := by linarith
  have e : 1 - (1 + K) * l * m = -w := by linarith
  rw [← hx, e] at Z0
  have Bx := mul_pos B0 x0
  have P0 : (1 + B) * -w - V * (1 + B * x) < 0 := by have := mul_nonneg (by linarith : 0 ≤ 1 + B) w0; have := mul_pos V0 Bx; linarith
  refine h.acd V1 hx' hy' rfl rfl x0.ne' (by have := mul_nonneg x0.le w0; linarith) (by have := mul_nonneg x0.le w0; linarith) (mul_neg_of_pos_of_neg Z0 P0) (mul_nonpos_of_nonneg_of_nonpos Z0.le ?_)
  have a1 := mul_nonneg B0.le w0
  have a2 := mul_pos Bx (by linarith : 0 < V - 1)
  have a3 := mul_nonneg (mul_pos K0 V0).le w0
  have a4 := mul_pos K0 (pow_pos V0 2)
  linarith

end ThirdWitness
