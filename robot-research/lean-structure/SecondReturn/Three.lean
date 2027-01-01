import SecondReturn.Tests

/-! # Type 9 (064zn): tests on three stars with unequal intervals (064zu) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SecondReturn

variable {b u a t m z M : ℝ}

/-- A vector with products `k P`, `k Q`, `k S` with the frame. -/
theorem inF' {e₁ e₂ e₃ x : E} {σ A B C D : ℝ} (k P Q S r r' : ℝ) (k0 : k ≠ 0) (P0 : P ≠ 0) (h2 : ⟪x, e₂⟫_ℝ = k * P) (h3 : ⟪x, e₃⟫_ℝ = k * Q) (h1 : ⟪x, e₁⟫_ℝ = k * S) (g1 : Q = r * P) (g2 : Q - σ * S = r' * P) (i1 : -A ≤ r) (i2 : r ≤ C) (i3 : -B ≤ r') (i4 : r' ≤ D) :
    UnequalIntervals.InF e₁ e₂ e₃ σ A B C D x := by
  refine inF r r' (by rw [h2]; exact mul_ne_zero k0 P0) (by rw [h3, h2, g1]; ring) ?_ i1 i2 i3 i4
  rw [h3, h2, h1]; linear_combination k * g2

/-- **Drop B, E, D**; the axis of `B` is prescribed.  `H = 1+b²`, `J = b²t+u`, `g = b²M-u`. -/
theorem Nin.bed (h : Nin b u a t m z M) (H J g P : ℝ) (hH : H = 1 + b ^ 2) (hJ : J = b ^ 2 * t + u) (hg : g = b ^ 2 * M - u) (hP : P = b ^ 2 * m * (1 - m * J) - u) (z0 : 0 < z) (m0 : 0 < m) (J0 : J ≠ 0) (zm : z < H * m) (PQ : 0 < P * (1 - b ^ 2 * m * t))
    (A B C D : ℝ) (A0 : 0 ≤ A) (C0 : 0 ≤ C) (D0 : 0 ≤ D)
    (a1 : z / H ≤ B) (c1 : -A ≤ 1 / J) (c2 : 1 / J ≤ C) (c3 : -B ≤ g / H) (c4 : g / H ≤ D) (f1 : -A ≤ -a / H) (f2 : -a / H ≤ C)
    (a3 : 1 / (b ^ 2 * m) ≤ A) (a4 : (H + b ^ 2 * m * z) / (H * (b ^ 2 * m)) ≤ B) (d1 : -A ≤ (b ^ 2 * m * t - 1) / P) (d2 : (b ^ 2 * m * t - 1) / P ≤ C)
    (d3 : -B ≤ ((b ^ 2 * m * t - 1) * (H + b ^ 2 * m * z) - b ^ 2 * z * u * (1 + b ^ 2 * m ^ 2)) / (H * P)) (d4 : ((b ^ 2 * m * t - 1) * (H + b ^ 2 * m * z) - b ^ 2 * z * u * (1 + b ^ 2 * m ^ 2)) / (H * P) ≤ D)
    (hb' : (H + b ^ 2 * z ^ 2) ≤ B * (H * (H * m - z)))
    (ac : A * C * H < 1) (ad : A * D * H ^ 2 < H + b ^ 2 * z ^ 2) (bc : B * C * H ^ 2 < H + b ^ 2 * z ^ 2) (bd : B * D * H ^ 2 < H + b ^ 2 * z ^ 2) : False := by
  obtain ⟨hb, a0, -, ht, hm, hz, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, fB, -⟩ := h
  have H0 : 0 < H := by rw [hH]; positivity
  have b2 : 0 < b ^ 2 := by positivity
  have P0 : P ≠ 0 := fun e => by rw [e, zero_mul] at PQ; exact lt_irrefl _ PQ
  have Hm : 0 < H * m := by positivity
  have U0 : 0 < H + b ^ 2 * z ^ 2 := by positivity
  have two : ∀ p : Fin 5, p ≠ 1 → p ≠ 4 → p ≠ 3 → p = 0 ∨ p = 2 := by decide
  have gJ : J * g = H + b ^ 2 * z * (u - t) := by rw [hJ, hg, hH, hz]; linear_combination (b ^ 2 + 1) * hm
  obtain ⟨κ₀, hκ⟩ : ∃ κ₀, κ₀ = 1 / (b * m) := ⟨_, rfl⟩
  have κ00 : 0 < κ₀ := by rw [hκ]; positivity
  have gE : (!₂[κ₀, 0, -1] : E) = κ₀ • !₂[1, 0, -(b * m)] := by rw [smv, hκ]; exact v3 (by ring) (by ring) (by field_simp)
  have pA : pj (!₂[κ₀, 0, -1] : E) (y (q 0)) = (κ₀ ^ 2 * (b * m)) • !₂[b * m, 0, 1] := by
    rw [gE, UnequalIntervals.pjs, y0, pj3, smv, smv]; exact v3 (by ring) (by ring) (by ring)
  have pC : pj (!₂[κ₀, 0, -1] : E) (y (q 2)) = (κ₀ ^ 2) • !₂[b * m * (1 - b ^ 2 * m * t), u * (1 + b ^ 2 * m ^ 2), 1 - b ^ 2 * m * t] := by
    rw [gE, UnequalIntervals.pjs, y2, pj3, smv, smv]; exact v3 (by ring) (by ring) (by ring)
  have iU : 1 + b * z * (b * z / H) = (H + b ^ 2 * z ^ 2) / H := by field_simp
  have i1 : 1 - b * z * (1 / (H * (b * m))) = (H * m - z) / (H * m) := by field_simp
  refine UnequalIntervals.unequal k (m := 1) (n := 4) (o := 3) (by decide) (by decide) (by decide) (j := 1) (by decide) (e₁ := !₂[1, b, 0]) (e₂ := !₂[b, -1, 0]) (e₃ := !₂[0, 0, -1])
    (nz (Or.inl one_ne_zero)) (nz (Or.inl hb.ne')) (nz (Or.inr (Or.inr (by norm_num)))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1) (γ₃ := b * m) (s := b * z) (t := 1 / (H * (b * m))) (h := 1 / (H * m)) (σ := b * z / H) (a := A) (b := B) (c := C) (d := D) one_ne_zero one_ne_zero (by positivity)
    (by rw [y1, one_smul]) (by rw [y4, one_smul, smv, ad3]; exact v3 (by ring) (by ring) (by ring)) (g := !₂[κ₀, 0, -1]) ?_ (by rw [y3, smv, hκ]; exact v3 (by field_simp) (by ring) (by ring))
    (by rw [ip3, ip3, hH]; field_simp; ring) (by positivity) (by positivity) (by positivity) ?_ A0 C0 D0 ?_ ?_ ?_ ?_ ?_ !₂[b, -1, a] fB (by rw [ip3]; intro e; apply H0.ne'; rw [hH]; linarith)
    (Or.inl ⟨by rw [ip3]; ring, ?_, ?_⟩) (fun p h1' h0' h4' => ?_) fun p s h1' h0' h4' r1 r0' r4 pr => ?_
  · rw [smv, smv, ad3, ad3, hκ, hH]; exact v3 (by field_simp; ring) (by field_simp; ring) (by ring)
  · have : 0 < (H * m - z) / (H * m) := div_pos (by linarith) Hm
    linarith
  · rw [iU, i1]
    have e1 : 1 / (H * m) * ((H + b ^ 2 * z ^ 2) / H) = (H + b ^ 2 * z ^ 2) * (1 / (H * (H * m))) := by field_simp
    have e2 : B * ((H * m - z) / (H * m)) = B * (H * (H * m - z)) * (1 / (H * (H * m))) := by field_simp
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right hb' (by positivity)
  · rw [ip3, ip3]; rw [hH] at ac; linarith
  · rw [ip3, ip3, iU, show b * b + -1 * -1 + 0 * 0 = H by rw [hH]; ring, show (0 : ℝ) * 0 + 0 * 0 + -1 * -1 = 1 by ring, mul_one, lt_div_iff₀ H0]; linarith
  · rw [ip3, ip3, iU, show b * b + -1 * -1 + 0 * 0 = H by rw [hH]; ring, show (0 : ℝ) * 0 + 0 * 0 + -1 * -1 = 1 by ring, mul_one, lt_div_iff₀ H0]; linarith
  · rw [ip3, ip3, iU, show b * b + -1 * -1 + 0 * 0 = H by rw [hH]; ring, show (0 : ℝ) * 0 + 0 * 0 + -1 * -1 = 1 by ring, mul_one, lt_div_iff₀ H0]; linarith
  · rw [ip3, ip3, show b * b + -1 * -1 + a * 0 = H by rw [hH]; ring]
    have := mul_le_mul_of_nonneg_right f1 (sq_nonneg H); have e : -a / H * H ^ 2 = -a * H := by field_simp
    rw [e] at this; linarith
  · rw [ip3, ip3, show b * b + -1 * -1 + a * 0 = H by rw [hH]; ring]
    have := mul_le_mul_of_nonneg_right f2 (sq_nonneg H); have e : -a / H * H ^ 2 = -a * H := by field_simp
    rw [e] at this; linarith
  · rcases two p h1' h0' h4' with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y0]
        have : 0 < z / H := by positivity
        exact inF' 1 b 0 1 0 (-(z / H)) one_ne_zero hb.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by ring) (by ring) (by linarith) C0 (by linarith) (by linarith)
      · rw [pA]
        have n1 : 0 < 1 / (b ^ 2 * m) := by positivity
        have n2 : 0 < (H + b ^ 2 * m * z) / (H * (b ^ 2 * m)) := by positivity
        exact inF' (κ₀ ^ 2 * (b * m)) (b ^ 2 * m) (-1) (b * m) (-(1 / (b ^ 2 * m))) (-((H + b ^ 2 * m * z) / (H * (b ^ 2 * m)))) (by positivity) (by positivity) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by field_simp; ring)
          (by linarith) (by linarith) (by linarith) (by linarith)
    · refine ⟨?_, ?_⟩
      · rw [y2]
        exact inF' 1 (-J) (-1) (b * (u - t)) (1 / J) (g / H) one_ne_zero (neg_ne_zero.2 J0) (by rw [ip3, hJ]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by field_simp) (by field_simp; linear_combination gJ)
          c1 c2 c3 c4
      · rw [pC]
        exact inF' (κ₀ ^ 2) P (b ^ 2 * m * t - 1) (b * m * (1 - b ^ 2 * m * t) + b * (u * (1 + b ^ 2 * m ^ 2))) _ _ (by positivity) P0 (by rw [smv, ip3, hP, hJ]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by field_simp; ring)
          d1 d2 d3 d4
  · rcases two p h1' h0' h4' with rfl | rfl <;> rcases two s r1 r0' r4 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pA, pC, y2]; simp only [smv, ip3]
      have i3 : 0 < (κ₀ ^ 2 * (b * m)) ^ 2 * κ₀ ^ 2 * (b ^ 2 * m * (P * (1 - b ^ 2 * m * t))) := by positivity
      refine lt_of_lt_of_eq i3 (by rw [hP, hJ]; ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim

/-- **Drop B, E, C** with unequal intervals (064zzj). -/
theorem Nin.bec (h : Nin b u a t m z M) (H J g U : ℝ) (hH : H = 1 + b ^ 2) (hJ : J = b ^ 2 * t + u) (hg : g = b ^ 2 * M - u) (hU : U = H + b ^ 2 * z ^ 2) (u0 : u < 0) (t0 : 0 < t) (z0 : 0 < z) (m0 : 0 < m) (J0 : 0 < J) (tz : t ≤ z) (mz : m * z * H ≤ 1) (UJ : U * J ≤ z * H) (a0 : a < 0) (ag : -a < g) : False := by
  obtain ⟨hb, -, -, ht, hm, hz, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, fB, -⟩ := h
  have H1 : 1 < H := by rw [hH]; have := pow_pos hb 2; linarith
  have H0 : 0 < H := by linarith
  have b2 : 0 < b ^ 2 := by positivity
  have U0 : 0 < U := by rw [hU]; positivity
  have U1 : 1 < U := by rw [hU]; have := mul_pos b2 (pow_pos z0 2); linarith
  have L0 : 0 < 1 + u ^ 2 := by positivity
  have tv : 0 ≤ t * -u := mul_nonneg t0.le (by linarith)
  have two : ∀ p : Fin 5, p ≠ 1 → p ≠ 4 → p ≠ 2 → p = 0 ∨ p = 3 := by decide
  have gJ : J * g = H - b ^ 2 * z * (t - u) := by rw [hJ, hg, hH, hz]; linear_combination (b ^ 2 + 1) * hm
  have gt : t * g = 1 + u ^ 2 - u * t := by rw [hg]; linear_combination hm
  have g0 : 0 < g := by linarith
  have gt1 : 1 ≤ t * g := by rw [gt]; have := sq_nonneg u; linarith
  have mJU : m * J * U ≤ 1 := by have := mul_le_mul_of_nonneg_left UJ m0.le; linarith
  have mJ0 := mul_pos m0 J0
  have mJ : m * J * H ≤ 1 := by
    have : 0 ≤ m * J * (b ^ 2 * z ^ 2) := by positivity
    rw [hU] at mJU; linarith
  have mJ1 : m * J < 1 := by have := mul_lt_mul_of_pos_left H1 mJ0; linarith
  have mg : H * m < g := by
    refine lt_of_mul_lt_mul_right (?_ : _ * z < _ * z) z0.le
    have i1 := mul_le_mul_of_nonneg_right tz g0.le
    have i2 : 1 < t * g := by rw [gt]; have := mul_pos t0 (neg_pos.2 u0); have := sq_nonneg u; linarith
    linarith
  have Ktm : b ^ 2 * t * m < 1 := by
    have i1 := mul_le_mul_of_nonneg_left tz (mul_pos b2 m0).le
    have i2 : b ^ 2 * (m * z) < 1 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * H < _ * H) H0.le
      have := mul_le_mul_of_nonneg_left mz b2.le; rw [hH] at this ⊢; linarith
    linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = b ^ 2 * t ^ 2 + (1 + u ^ 2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = t * g - m * J := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; linarith
  have gE : (!₂[b * t, -u, -1] : E) = (-1 : ℝ) • !₂[-(b * t), u, 1] := by rw [smv]; exact v3 (by ring) (by ring) (by ring)
  have pA : pj (!₂[b * t, -u, -1] : E) (y (q 0)) = (1 : ℝ) • !₂[1 + u ^ 2, b * t * u, b * t] := by
    rw [gE, UnequalIntervals.pjs, y0, pj3, smv, smv]; exact v3 (by ring) (by ring) (by ring)
  have pD : pj (!₂[b * t, -u, -1] : E) (y (q 3)) = (1 : ℝ) • !₂[1 + u ^ 2 - b ^ 2 * t * m, b * (t + m) * u, b * (t + m - m * Z)] := by
    rw [gE, UnequalIntervals.pjs, y3, pj3, smv, smv, hZ]; exact v3 (by ring) (by ring) (by ring)
  obtain ⟨c, hc⟩ : ∃ c, c = max (H * m) (-a) := ⟨_, rfl⟩
  have cm : H * m ≤ c := by rw [hc]; exact le_max_left _ _
  have ca : -a ≤ c := by rw [hc]; exact le_max_right _ _
  have cg : c < g := by rw [hc]; exact max_lt mg ag
  have c0 : 0 < c := by linarith
  have cm' : m ≤ c / H := by rw [le_div_iff₀ H0]; linarith
  have iU : 1 + b * z * (b * z / H) = U / H := by rw [hU]; field_simp
  have i1 : 1 - b * z * (b * (t - u) / H) = J * g / H := by rw [gJ]; field_simp
  have zU : z / H ≤ U / (H * g) := by
    rw [div_le_div_iff₀ H0 (by positivity)]
    have : z * g ≤ U := by
      have e : U - z * g = (1 + u * z) * H := by rw [hU, hg, hH, hz]; linear_combination (-(b ^ 2)) * 0
      have : 0 < J * M * H := by
        have : 0 < M := by linarith
        positivity
      have e2 : J * M = 1 + u * z := by rw [hJ, hz]; linear_combination hm
      rw [e2] at this; linarith
    have := mul_le_mul_of_nonneg_right this H0.le; linarith
  have gp : 0 < 1 / g := by positivity
  have gp' : 0 < U / (H * g) := by positivity
  have cp : 0 < c / H := by positivity
  have n1 : 1 + b ^ 2 = H := hH.symm
  refine UnequalIntervals.unequal k (m := 1) (n := 4) (o := 2) (by decide) (by decide) (by decide) (j := 1) (by decide) (e₁ := !₂[1, b, 0]) (e₂ := !₂[b, -1, 0]) (e₃ := !₂[0, 0, -1])
    (nz (Or.inl one_ne_zero)) (nz (Or.inl hb.ne')) (nz (Or.inr (Or.inr (by norm_num)))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1) (γ₃ := -1) (s := b * z) (t := b * (t - u) / H) (h := J / H) (σ := b * z / H) (a := 1 / g) (b := U / (H * g)) (c := c / H) (d := c / H) one_ne_zero one_ne_zero (by norm_num)
    (by rw [y1, one_smul]) (by rw [y4, one_smul, smv, ad3]; exact v3 (by ring) (by ring) (by ring)) (g := !₂[b * t, -u, -1]) ?_ (by rw [y2, smv]; exact v3 (by ring) (by ring) (by ring))
    (by rw [ip3, ip3, hH]; field_simp; ring) (by positivity) (div_nonneg (mul_nonneg hb.le (by linarith)) H0.le) (by positivity) ?_ gp.le cp.le cp.le ?_ ?_ ?_ ?_ ?_ !₂[b, -1, a] fB (by rw [ip3]; intro e; apply H0.ne'; rw [hH]; linarith)
    (Or.inl ⟨by rw [ip3]; ring, ?_, ?_⟩) (fun p h1' h0' h4' => ?_) fun p s h1' h0' h4' r1 r0' r4 pr => ?_
  · rw [smv, smv, ad3, ad3, hJ, hH]; exact v3 (by field_simp; ring) (by field_simp; ring) (by ring)
  · have : 0 < J * g / H := by positivity
    linarith
  · rw [iU, i1]; refine le_of_eq ?_; field_simp
  · rw [ip3, ip3, show b * b + -1 * -1 + 0 * 0 = H by rw [hH]; ring]
    have e : 1 / g * (c / H) * H = c / g := by field_simp
    rw [e]; have : c / g < 1 := by rw [div_lt_one g0]; exact cg
    linarith
  · rw [ip3, ip3, iU, show b * b + -1 * -1 + 0 * 0 = H by rw [hH]; ring]
    have e : 1 / g * (c / H) * H = c / g := by field_simp
    have e' : 1 ≤ U / H := by rw [one_le_div H0, hU]; have := mul_pos b2 (pow_pos z0 2); linarith
    rw [e]; have : c / g < 1 := by rw [div_lt_one g0]; exact cg
    linarith
  · rw [ip3, ip3, iU, show b * b + -1 * -1 + 0 * 0 = H by rw [hH]; ring]
    have e : U / (H * g) * (c / H) * H = U / H * (c / g) := by field_simp
    have : c / g < 1 := by rw [div_lt_one g0]; exact cg
    have := mul_lt_mul_of_pos_left this (by positivity : 0 < U / H); rw [e]; linarith
  · rw [ip3, ip3, iU, show b * b + -1 * -1 + 0 * 0 = H by rw [hH]; ring]
    have e : U / (H * g) * (c / H) * H = U / H * (c / g) := by field_simp
    have : c / g < 1 := by rw [div_lt_one g0]; exact cg
    have := mul_lt_mul_of_pos_left this (by positivity : 0 < U / H); rw [e]; linarith
  · rw [ip3, ip3, show b * b + -1 * -1 + a * 0 = H by rw [hH]; ring]
    have := mul_pos gp (pow_pos H0 2); have := mul_pos (neg_pos.2 a0) H0; linarith
  · rw [ip3, ip3, show b * b + -1 * -1 + a * 0 = H by rw [hH]; ring]
    have e : c / H * H ^ 2 = c * H := by field_simp
    have := mul_le_mul_of_nonneg_right ca H0.le; rw [e]; linarith
  · rcases two p h1' h0' h4' with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y0]
        have : 0 < z / H := by positivity
        exact inF' 1 b 0 1 0 (-(z / H)) one_ne_zero hb.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by ring) (by ring) (by linarith) cp.le (by linarith) (by linarith)
      · rw [pA]
        refine inF' 1 (b * (t * g)) (-(b * t)) (1 + u ^ 2 + b ^ 2 * t * u) (-(1 / g)) (-(U / (H * g))) one_ne_zero (by positivity) (by rw [smv, ip3, gt]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) ?_
          le_rfl (by linarith) le_rfl (by linarith)
        rw [hU, ← hm, hz, ← n1]; field_simp; ring_nf
    · refine ⟨?_, ?_⟩
      · rw [y3]
        have : 0 < z / H := by positivity
        exact inF' 1 b (b * m) 1 m (m - z / H) one_ne_zero hb.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by ring) (by field_simp) (by linarith) cm' (by linarith) (by linarith)
      · rw [pD]
        obtain ⟨S, hS⟩ : ∃ S, S = 1 + u ^ 2 - b ^ 2 * t * m + b ^ 2 * (t + m) * u := ⟨_, rfl⟩
        have key : m * (Z - 1) - t - m * T = -((m + t) * (1 - m * J)) := by rw [hT, gt, hZ, hJ]; ring
        have up : m * (Z - 1) - t ≤ m * T := by have := mul_pos (by linarith : 0 < m + t) (by linarith : 0 < 1 - m * J); linarith
        have e : S = b ^ 2 * t * z - b ^ 2 * m * (t - u) := by rw [hS, hz]; linear_combination -hm
        have zS : -(b ^ 2 * t) ≤ z * S := by
          have tu : t - u ≤ H * t := by rw [hH]; linarith
          have j1 : 0 ≤ z * (b ^ 2 * t * z) := by positivity
          have j2 := mul_le_mul_of_nonneg_left tu (by positivity : 0 ≤ b ^ 2 * (m * z))
          have j3 := mul_le_mul_of_nonneg_left mz (by positivity : 0 ≤ b ^ 2 * t)
          rw [e]; linarith
        refine inF' 1 (b * T) (b * (m * (Z - 1) - t)) S ((m * (Z - 1) - t) / T) ((m * (Z - 1) - t - z / H * S) / T) one_ne_zero (by positivity) (by rw [smv, ip3, hT, gt, hJ]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3, hS]; ring) (by field_simp) (by field_simp)
          ?_ ?_ ?_ ?_
        · rw [← neg_div, div_le_div_iff₀ g0 T0]
          have j1 : J ≤ g * (Z - 1) := by
            have : t * J ≤ Z - 1 := by rw [hZ, hJ]; have := sq_nonneg u; linarith
            have := mul_le_mul_of_nonneg_left this g0.le; have := mul_le_mul_of_nonneg_right gt1 J0.le; linarith
          have := mul_le_mul_of_nonneg_left j1 m0.le; rw [hT]; linarith
        · refine le_trans ?_ cm'; rw [div_le_iff₀ T0]; exact up
        · rw [← neg_div, div_le_div_iff₀ (by positivity) T0]
          have j1 : J ≤ g * (Z - 1) := by
            have : t * J ≤ Z - 1 := by rw [hZ, hJ]; have := sq_nonneg u; linarith
            have := mul_le_mul_of_nonneg_left this g0.le; have := mul_le_mul_of_nonneg_right gt1 J0.le; linarith
          have JM : J * M = 1 + u * z := by rw [hJ, hz]; linear_combination hm
          have j2 : z * J ≤ g * (t - u) := by
            have i1 := mul_le_mul_of_nonneg_left (by linarith : z ≤ M) J0.le
            have i2 := mul_nonneg (neg_nonneg.2 u0.le) z0.le
            have i3 := mul_nonneg (neg_nonneg.2 u0.le) g0.le
            linarith
          have Ut : U * t = H * t + z * (1 + u ^ 2 + b ^ 2 * t * u) := by rw [hU, hz]; linear_combination (u + M) * hm
          have j3 := mul_le_mul_of_nonneg_left j1 (by positivity : 0 ≤ m * H)
          have j4 := mul_le_mul_of_nonneg_left j2 (by positivity : 0 ≤ m * (b ^ 2 * z))
          have fin : (m * (Z - 1) - t - z / H * S) * (H * g) = H * g * (m * (Z - 1) - t) - g * (z * S) := by field_simp
          have fin2 : U * T + (H * g * (m * (Z - 1) - t) - g * (z * S)) = m * H * (g * (Z - 1)) - m * H * J + (m * (b ^ 2 * z) * (g * (t - u)) - m * (b ^ 2 * z) * (z * J)) := by
            rw [hT, hS, hU] at *; linear_combination g * Ut
          rw [fin]; linarith
        · refine le_trans ?_ cm'; rw [div_le_iff₀ T0]
          have j5 : -(b ^ 2 * t / H) ≤ z / H * S := by
            have := div_le_div_of_nonneg_right zS H0.le; rw [neg_div] at this; rw [div_mul_eq_mul_div]; exact this
          have j6 : b ^ 2 * t / H = t - t / H := by rw [hH]; field_simp; ring
          have j7 : t * (m * J) ≤ t / H := by rw [le_div_iff₀ H0]; have := mul_le_mul_of_nonneg_left mJ t0.le; linarith
          have := mul_pos m0 (by linarith : 0 < 1 - m * J)
          linarith
  · rcases two p h1' h0' h4' with rfl | rfl <;> rcases two s r1 r0' r4 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pA, pD, y3]; simp only [smv, ip3]
      have i3 : 0 < (b * (t * g)) * (b * T) * (1 + u ^ 2 - b ^ 2 * t * m) := mul_pos (by positivity) (by have := sq_nonneg u; linarith)
      refine lt_of_lt_of_eq i3 (by rw [hT, gt, hJ]; ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim

end SecondReturn
