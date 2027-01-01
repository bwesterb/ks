import BothInteriors.Side

/-! # Type 10: all signs positive (064zt), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace BothInteriors

variable {b u a t m z : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Drop A, D, C** (064zt1, 064zt section 4). -/
theorem Ten.adc {n T d : ℝ} (h : Ten b u a (-T) (-n) (-d)) (u0 : 0 < u) (T0 : 0 < T) (v0 : 0 < b ^ 2 * T - u) (n0 : 0 < n) (d0 : 0 < d) (a0 : 0 < a) (dY : d * (u ^ 2 + b ^ 2 * T ^ 2) < u + T)
    (gΔ : b ^ 2 * (n * (u + T)) < 1 - u * (b ^ 2 * T - u)) (nv : n * (b ^ 2 * T - u) ≤ 1) (c1 : d * (u + T + n * (1 - u * (b ^ 2 * T - u))) < (1 + b ^ 2 * n ^ 2) * (1 + T * (b ^ 2 * T - u)))
    (c2 : u + T + n * (1 - u * (b ^ 2 * T - u)) < a * ((1 + b ^ 2 * n ^ 2) * (1 + T * (b ^ 2 * T - u)))) : False := by
  obtain ⟨hb, -, -, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, fA, -, -⟩ := h
  have b2 : 0 < b ^ 2 := by positivity
  have g0 : 0 < u + T := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 1 - u * (b ^ 2 * T - u) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + T * (b ^ 2 * T - u) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = u + T + n * Δ := ⟨_, rfl⟩
  rw [← hΔ] at gΔ c1 c2; rw [← hN, ← hV, ← hW] at c1 c2
  have V1 : 1 < V := by rw [hV]; have : 0 < b ^ 2 * n ^ 2 := by positivity
                        linarith
  have V0 : 0 < V := by linarith
  have W0 : 0 < W := by rw [hW]; positivity
  have W1 : 1 < W := by rw [hW]; have := mul_pos T0 v0; linarith
  have Δ0 : 0 < Δ := (by positivity : 0 < b ^ 2 * (n * (u + T))).trans gΔ
  have N0 : 0 < N := by rw [hN]; positivity
  have nT : b ^ 2 * (n * T) < 1 := by have := mul_pos b2 (mul_pos n0 u0); have := mul_pos u0 v0; linarith
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = (1 - b ^ 2 * (n * T)) / u := ⟨_, rfl⟩
  have hQ : u * Q = 1 - b ^ 2 * (n * T) := by rw [hQ']; field_simp
  have Q0 : 0 < Q := by rw [hQ']; exact div_pos (by linarith) u0
  obtain ⟨w, hw⟩ : ∃ w, w = u + T - d * (u ^ 2 + b ^ 2 * T ^ 2) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; linarith
  have gQ : W < (u + T) * Q := by
    refine lt_of_mul_lt_mul_left (?_ : u * _ < u * _) u0.le
    have e : u * ((u + T) * Q) - u * W = T * (Δ - b ^ 2 * (n * (u + T))) := by rw [hW, hΔ]; linear_combination (u + T) * hQ
    have := mul_pos T0 (sub_pos.2 gΔ); linarith
  have gN : (u + T) * V ≤ N := by rw [hN, hV]; have := mul_lt_mul_of_pos_left gΔ n0; linarith
  have NQ : V * W ≤ N * Q := by
    have i1 := mul_le_mul_of_nonneg_right gN Q0.le; have i2 := mul_lt_mul_of_pos_left gQ V0; linarith
  have VW : 0 < V * W := mul_pos V0 W0
  have pB : pj (!₂[b * T, u, 1] : E) (y (q 1)) = b • !₂[Δ / b, W, -(u + T)] := by
    rw [y1, pj3, smv, hΔ, hW]; exact v3 (by field_simp; ring) (by ring) (by ring)
  have pE : pj (!₂[b * T, u, 1] : E) (y (q 4)) = (b * w) • !₂[b * n, Q, -1] := by
    rw [y4, pj3, smv, hw]; refine v3 ?_ ?_ ?_
    · linear_combination hm
    · refine mul_left_cancel₀ u0.ne' ?_; linear_combination (-(b * (u + T - d * (u ^ 2 + b ^ 2 * T ^ 2)))) * hQ - b * T * hm
    · ring
  have two : ∀ p : Fin 5, p ≠ 0 → p ≠ 3 → p ≠ 2 → p = 1 ∨ p = 4 := by decide
  obtain ⟨c, hc⟩ : ∃ c, c = max d (1 / a) := ⟨_, rfl⟩
  have cd : d ≤ c := by rw [hc]; exact le_max_left _ _
  have ca : 1 / a ≤ c := by rw [hc]; exact le_max_right _ _
  have c0 : 0 < c := d0.trans_le cd
  have key : N / (V * W) * c < 1 := by
    rw [hc]; refine lt_max' ?_ ?_
    · rw [div_mul_eq_mul_div, div_lt_one VW]; linarith
    · rw [mul_one_div, div_div, div_lt_one (by positivity)]; linarith
  have Lp : 0 < N / (V * W) := div_pos N0 VW
  have Lq : 1 / Q ≤ N / (V * W) := by rw [div_le_div_iff₀ Q0 VW]; linarith
  have Lg : (u + T) / W ≤ N / (V * W) := by rw [div_le_div_iff₀ W0 VW]; have := mul_le_mul_of_nonneg_right gN W0.le; linarith
  have Ln : n ≤ N / W := by
    rw [le_div_iff₀ W0, hN, hW, hΔ]; have := mul_le_mul_of_nonneg_right nv g0.le; linarith
  have LV : N / W = V * (N / (V * W)) := by field_simp
  have inn : ∀ p', p' ≠ 0 → p' ≠ 3 → p' ≠ 2 → UnequalIntervals.InF !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] (b * n) (N / (V * W)) (N / W) c c (y (q p')) ∧ UnequalIntervals.InF !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] (b * n) (N / (V * W)) (N / W) c c (pj !₂[b * T, u, 1] (y (q p'))) := fun p' h1 h2 h3 => by
    rcases two p' h1 h2 h3 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y1]
        exact inF' 1 b 0 1 0 (-n) one_ne_zero hb.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by ring) (by ring) (by linarith) c0.le (by linarith) (by linarith)
      · rw [pB]
        have i1 : 0 < (u + T) / W := div_pos g0 W0
        have i2 : 0 < N / W := div_pos N0 W0
        exact inF' b W (-(u + T)) (Δ / b) (-((u + T) / W)) (-(N / W)) hb.ne' W0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by rw [hN]; field_simp; ring) (by linarith) (by linarith) (by linarith) (by linarith)
    · refine ⟨?_, ?_⟩
      · rw [y4]
        exact inF' 1 b (b * d) 1 d (d - n) one_ne_zero hb.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by ring) (by ring) (by linarith) cd (by linarith) (by linarith)
      · rw [pE]
        have i1 : 0 < 1 / Q := by positivity
        have i2 := mul_le_mul_of_nonneg_left Lq V0.le
        have i3 := mul_pos V0 i1
        exact inF' (b * w) Q (-1) (b * n) (-(1 / Q)) (-(V * (1 / Q))) (mul_pos hb w0).ne' Q0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by rw [hV]; field_simp; ring) (by linarith) (by linarith) (by rw [LV]; linarith) (by linarith)
  have sgn : ∀ p' s, p' ≠ 0 → p' ≠ 3 → p' ≠ 2 → s ≠ 0 → s ≠ 3 → s ≠ 2 → p' < s → 0 < ⟪pj !₂[b * T, u, 1] (y (q p')), !₂[0, 1, 0]⟫_ℝ * ⟪pj !₂[b * T, u, 1] (y (q s)), !₂[0, 1, 0]⟫_ℝ * ⟪pj !₂[b * T, u, 1] (y (q p')), y (q s)⟫_ℝ := fun p' s h1 h2 h3 r1 r2 r3 pr => by
    rcases two p' h1 h2 h3 with rfl | rfl <;> rcases two s r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · have e : ⟪pj (!₂[b * T, u, 1] : E) (y (q 1)), y (q 4)⟫_ℝ = ⟪y (q 1), pj (!₂[b * T, u, 1] : E) (y (q 4))⟫_ℝ := by rw [y1, y4, pj3, pj3, ip3, ip3]; ring
      rw [e, pB, pE, y1]; simp only [smv, ip3]
      have i3 : 0 < b * W * (b * w * Q) * (b * w * (b * (n + Q))) := by positivity
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim
  have one1 : ∀ x y z : ℝ, x * y < V → x * y * ⟪(!₂[0, 1, 0] : E), !₂[0, 1, 0]⟫_ℝ < (1 + b * n * (b * n)) * ⟪(!₂[0, 0, 1] : E), !₂[0, 0, 1]⟫_ℝ := fun x y z i => by rw [ip3, ip3]; rw [hV] at i; linarith
  have k2 : N / W * c < V := by rw [LV, mul_assoc]; have := mul_lt_mul_of_pos_left key V0; linarith
  refine UnequalIntervals.unequal k (m := 0) (n := 3) (o := 2) (by decide) (by decide) (by decide) (j := 0) (by decide) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    one_ne_zero one_ne_zero one_ne_zero (s := b * n) (t := b * T) (h := u) (by rw [y0, one_smul]) (by rw [y3, one_smul, smv, ad3]; exact v3 (by ring) (by ring) (by ring)) (by rw [smv, smv, ad3, ad3]; exact v3 (by ring) (by ring) (by ring)) (by rw [y2, one_smul]; exact v3 (by ring) rfl rfl) (by rw [ip3, ip3]; ring) (by positivity) (by positivity) u0.le (by linarith) Lp.le c0.le c0.le ?_ ?_ (one1 _ _ 0 (by linarith)) (one1 _ _ 0 k2) (one1 _ _ 0 k2)
    !₂[0, a, 1] fA ?_ (Or.inl ⟨by rw [ip3]; ring, ?_, ?_⟩) inn sgn
  · have e : 1 - b * n * (b * T) = u * Q := by rw [hQ]; ring
    have e2 : 1 + b * n * (b * n) = V := by rw [hV]; ring
    rw [e, e2, div_mul_eq_mul_div, le_div_iff₀ W0]; have := mul_le_mul_of_nonneg_left NQ u0.le; linarith
  · rw [ip3, ip3]; linarith
  · rw [ip3]; intro e; apply a0.ne'; linarith
  · rw [ip3, ip3]; have : 0 < N / (V * W) * a ^ 2 := by positivity
    linarith
  · rw [ip3, ip3]; have i1 := mul_le_mul_of_nonneg_right ca (sq_nonneg a)
    have e : 1 / a * a ^ 2 = a := by field_simp
    rw [e] at i1; linarith

set_option maxHeartbeats 1000000 in
/-- **Drop A, D, E** (064zt, section 3). -/
theorem Ten.ade {n T d : ℝ} (h : Ten b u a (-T) (-n) (-d)) (u0 : 0 < u) (T0 : 0 < T) (v0 : 0 < b ^ 2 * T - u) (n0 : 0 < n) (d0 : 0 < d) (nu : n * (1 + b ^ 2) ≤ u) (nd : 1 + b ^ 2 * n ^ 2 ≤ n * d) : False := by
  obtain ⟨hb, -, -, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, fA, -, -⟩ := h
  have b2 : 0 < b ^ 2 := by positivity
  have g0 : 0 < u + T := by linarith
  have ht' : T * (1 + a ^ 2) = a - u := by linear_combination (-1 : ℝ) * ht
  have Tg := four ht'
  have au : u < a := by have := mul_pos T0 (by positivity : 0 < 1 + a ^ 2); linarith
  have a0 := u0.trans au
  have uT : 4 * (T * u) < 1 := by have := mul_pos T0 T0; linarith
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + b ^ 2 := ⟨_, rfl⟩
  have H1 : 1 < H := by rw [hH]; linarith
  have H0 : 0 < H := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  have V1 : 1 < V := by rw [hV]; have : 0 < b ^ 2 * n ^ 2 := by positivity
                        linarith
  have V0 : 0 < V := by linarith
  rw [← hH] at nu; rw [← hV] at nd
  have nT : b ^ 2 * (n * T) < 1 := by
    have i1 := mul_le_mul_of_nonneg_right nu T0.le; have := mul_pos n0 T0; rw [hH] at i1; linarith
  have udH : H * V ≤ u * d := by
    refine le_of_mul_le_mul_left (?_ : n * _ ≤ n * _) n0
    have i1 := mul_le_mul_of_nonneg_left nd u0.le; have i2 := mul_le_mul_of_nonneg_right nu V0.le; linarith
  have ud1 : 1 < u * d := by have := mul_lt_mul_of_pos_left V1 H0; linarith
  have Y0 : 0 < u ^ 2 + b ^ 2 * T ^ 2 := by positivity
  have P0 : 0 < n * (u ^ 2 + b ^ 2 * T ^ 2) - T := by
    have e : b ^ 2 * ((n * (u ^ 2 + b ^ 2 * T ^ 2) - T) * (u * d - 1)) = (b ^ 2 * T - u) * (1 + u ^ 2 - b ^ 2 * (n * T)) := by linear_combination u * hm
    have i1 := mul_pos v0 (by have := pow_pos u0 2; linarith : 0 < 1 + u ^ 2 - b ^ 2 * (n * T))
    rw [← e] at i1; exact pos_of_mul_pos_left (pos_of_mul_pos_right i1 b2.le) (by linarith)
  have u1 : 1 < u := by
    have i1 := mul_le_mul_of_nonneg_right nu Y0.le
    have i2 : 0 < (b ^ 2 * T - u) * (1 - u * T) := mul_pos v0 (by linarith)
    have i3 : 0 < (u ^ 2 - 1) * (u + T) := by
      have := mul_pos P0 H0; rw [hH] at this i1; linarith
    have i4 := pos_of_mul_pos_left i3 g0.le
    by_contra c; have := mul_le_mul_of_nonneg_left (not_lt.1 c) u0.le; linarith
  have b4 : 4 < b ^ 2 := by
    have i1 := mul_lt_mul_of_pos_left uT b2
    have i2 := mul_lt_mul_of_pos_right (by linarith : u < b ^ 2 * T) u0
    have i3 := mul_lt_mul_of_pos_left u1 u0
    linarith
  have ud5 : 5 < u * d := by have := mul_lt_mul_of_pos_left V1 H0; rw [hH] at this udH; linarith
  have dT : 20 * T < d := by
    refine lt_of_mul_lt_mul_left (?_ : u * _ < u * _) u0.le; linarith
  have un : 4 * (u * n) < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * H < _ * H) H0.le
    have i1 := mul_le_mul_of_nonneg_left nu u0.le
    have i2 := mul_lt_mul_of_pos_left (by rw [hH]; linarith : u < T * H) u0
    have i3 := mul_lt_mul_of_pos_right uT H0
    linarith
  have n1 : 1 < n * d := by linarith
  have n5 : 5 * n < u := by have := mul_lt_mul_of_pos_left b4 n0; rw [hH] at nu; linarith
  obtain ⟨p, hp⟩ : ∃ p, p = b ^ 2 * (u * d ^ 2 - d) - (b ^ 2 * T - u) := ⟨_, rfl⟩
  have bd0 := mul_pos b2 d0
  have bT := mul_lt_mul_of_pos_left dT b2
  have bud := mul_lt_mul_of_pos_left ud5 bd0
  have p0 : 0 < p := by rw [hp]; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = b ^ 2 * d * (u + T) - H := ⟨_, rfl⟩
  have rp : p ≤ r * d := by
    have i1 := mul_lt_mul_of_pos_right (by linarith : u < b ^ 2 * T) (pow_pos d0 2)
    have i2 := mul_lt_mul_of_pos_right ud1 d0
    rw [hp, hr, hH]; linarith
  have r0 : 0 < r := pos_of_mul_pos_left (p0.trans_le rp) d0.le
  have r5 : r * (3 * d) ≤ 5 * p := by
    have i1 : T ≤ u / 4 := by
      have := mul_lt_mul_of_pos_left u1 T0; linarith
    have i2 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ b ^ 2 * d ^ 2)
    rw [hp, hr, hH]; linarith
  obtain ⟨l, hl⟩ : ∃ l, l = r / p := ⟨_, rfl⟩
  have l1 : 1 / d ≤ l := by rw [hl, div_le_div_iff₀ d0 p0]; linarith
  have l5 : l ≤ 5 / (3 * d) := by rw [hl, div_le_div_iff₀ p0 (by positivity)]; exact r5
  have id0 : 0 < 1 / d := by positivity
  have l0 : 0 < l := id0.trans_le l1
  have dn : 0 < d - n := by
    refine pos_of_mul_pos_right (?_ : 0 < u * _) u0.le; linarith
  have iu : 0 < 1 / u := by positivity
  have gE : (!₂[1 / d, b / d, b] : E) = (1 / d) • !₂[1, b, -(b * -d)] := by rw [smv]; exact v3 (by ring) (by ring) (by field_simp)
  have pB : pj (!₂[1 / d, b / d, b] : E) (y (q 1)) = ((1 / d) ^ 2 * (b * d)) • !₂[b * d, b ^ 2 * d, -H] := by
    rw [gE, UnequalIntervals.pjs, y1, pj3, smv, smv, hH]; exact v3 (by ring) (by ring) (by ring)
  have pC : pj (!₂[1 / d, b / d, b] : E) (y (q 2)) = ((1 / d) ^ 2) • !₂[b * (d * r - p), p, -r] := by
    rw [gE, UnequalIntervals.pjs, y2, pj3, smv, smv, hp, hr, hH]; exact v3 (by ring) (by ring) (by ring)
  have two : ∀ p : Fin 5, p ≠ 0 → p ≠ 3 → p ≠ 4 → p = 1 ∨ p = 2 := by decide
  -- bounds
  have Hd : H / (b ^ 2 * d) < u / 4 := by
    rw [div_lt_div_iff₀ bd0 (by norm_num)]
    have i1 := mul_le_mul_of_nonneg_right nu d0.le
    have i2 := mul_lt_mul_of_pos_right n1 H0
    have i3 := mul_lt_mul_of_pos_left b4 (mul_pos u0 d0)
    linarith
  have Hd0 : 0 < H / (b ^ 2 * d) := by positivity
  have ld : 5 / (3 * d) < u / 3 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨α, hα⟩ : ∃ α, α = max (H / (b ^ 2 * d)) l := ⟨_, rfl⟩
  have α1 : H / (b ^ 2 * d) ≤ α := by rw [hα]; exact le_max_left _ _
  have α2 : l ≤ α := by rw [hα]; exact le_max_right _ _
  have α0 : 0 < α := l0.trans_le α2
  have αu : α < u := by rw [hα]; exact max_lt (by linarith) (by linarith)
  obtain ⟨β, hβ⟩ : ∃ β, β = max (V / (d - n)) (max (H / (b ^ 2 * d) + n) ((1 + b ^ 2 * (n * d)) * l - b ^ 2 * n)) := ⟨_, rfl⟩
  have β1 : V / (d - n) ≤ β := by rw [hβ]; exact le_max_left _ _
  have β2 : H / (b ^ 2 * d) + n ≤ β := by rw [hβ]; exact (le_max_left _ _).trans (le_max_right _ _)
  have β3 : (1 + b ^ 2 * (n * d)) * l - b ^ 2 * n ≤ β := by rw [hβ]; exact (le_max_right _ _).trans (le_max_right _ _)
  have uV : u < u * V := by have := mul_lt_mul_of_pos_left V1 u0; linarith
  have βu : β < u * V := by
    rw [hβ]; refine max_lt ?_ (max_lt (by linarith) ?_)
    · rw [div_lt_iff₀ dn]; have := mul_lt_mul_of_pos_left (by linarith : 1 < u * (d - n)) V0; linarith
    · have i1 := mul_le_mul_of_nonneg_left l5 (by positivity : 0 ≤ 1 + b ^ 2 * (n * d))
      have e : (1 + b ^ 2 * (n * d)) * (5 / (3 * d)) = 5 / (3 * d) + 5 / 3 * (b ^ 2 * n) := by field_simp
      have i2 : 5 / (3 * d) < 5 / 3 * n := by rw [div_lt_iff₀ (by positivity)]; linarith
      have i3 := mul_lt_mul_of_pos_left b4 n0
      rw [hH] at nu; linarith
  have Q0 : 0 < (1 - b ^ 2 * (n * T)) / u := div_pos (by linarith) u0
  have Q1 : (1 - b ^ 2 * (n * T)) / u ≤ 1 / u := div_le_div_of_nonneg_right (by have : 0 < b ^ 2 * (n * T) := by positivity
                                                                                linarith) u0.le
  have l3 : 0 ≤ (1 + b ^ 2 * (n * d)) * l - b ^ 2 * n := by
    have i1 := mul_le_mul_of_nonneg_left l1 (by positivity : 0 ≤ 1 + b ^ 2 * (n * d))
    have e : (1 + b ^ 2 * (n * d)) * (1 / d) = 1 / d + b ^ 2 * n := by field_simp
    linarith
  have inn : ∀ p', p' ≠ 0 → p' ≠ 3 → p' ≠ 4 → UnequalIntervals.InF !₂[1, 0, 0] !₂[0, b, 0] !₂[0, 0, b] (n * b ^ 2) α β (1 / u) (1 / u) (y (q p')) ∧ UnequalIntervals.InF !₂[1, 0, 0] !₂[0, b, 0] !₂[0, 0, b] (n * b ^ 2) α β (1 / u) (1 / u) (pj !₂[1 / d, b / d, b] (y (q p'))) := fun p' h1 h2 h3 => by
    rcases two p' h1 h2 h3 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y1]
        exact inF' (b ^ 2) 1 0 (1 / b ^ 2) 0 (-n) b2.ne' one_ne_zero (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; field_simp; ring) (by ring) (by field_simp; ring) (by linarith) iu.le (by linarith) (by linarith)
      · rw [pB]
        exact inF' ((1 / d) ^ 2 * (b * d) * b) (b ^ 2 * d) (-H) d (-(H / (b ^ 2 * d))) (-(H / (b ^ 2 * d) + n)) (by positivity) bd0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by field_simp; ring) (by linarith) (by linarith) (by linarith) (by linarith)
    · refine ⟨?_, ?_⟩
      · rw [y2]
        exact inF' b u 1 T (1 / u) ((1 - b ^ 2 * (n * T)) / u) hb.ne' u0.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by field_simp) (by field_simp) (by linarith) le_rfl (by linarith) Q1
      · rw [pC]
        have lp : l * p = r := by rw [hl]; field_simp
        exact inF' ((1 / d) ^ 2 * b) p (-r) (d * r - p) (-l) (-((1 + b ^ 2 * (n * d)) * l - b ^ 2 * n)) (by positivity) p0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [← lp]; ring) (by rw [← lp]; ring) (by linarith) (by linarith) (by linarith) (by linarith)
  have sgn : ∀ p' s, p' ≠ 0 → p' ≠ 3 → p' ≠ 4 → s ≠ 0 → s ≠ 3 → s ≠ 4 → p' < s → 0 < ⟪pj !₂[1 / d, b / d, b] (y (q p')), !₂[0, b, 0]⟫_ℝ * ⟪pj !₂[1 / d, b / d, b] (y (q s)), !₂[0, b, 0]⟫_ℝ * ⟪pj !₂[1 / d, b / d, b] (y (q p')), y (q s)⟫_ℝ := fun p' s h1 h2 h3 r1 r2 r3 pr => by
    rcases two p' h1 h2 h3 with rfl | rfl <;> rcases two s r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pB, pC, y2]; simp only [smv, ip3]
      have i3 : 0 < ((1 / d) ^ 2 * (b * d)) ^ 2 * (1 / d) ^ 2 * b ^ 2 * (b ^ 2 * d) * p * r := by positivity
      refine lt_of_lt_of_eq i3 (by rw [hr]; ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim
  have E2 : ⟪(!₂[0, b, 0] : E), !₂[0, b, 0]⟫_ℝ = b ^ 2 := by rw [ip3]; ring
  have E3 : ⟪(!₂[0, 0, b] : E), !₂[0, 0, b]⟫_ℝ = b ^ 2 := by rw [ip3]; ring
  have s1 : 1 + n * (n * b ^ 2) = V := by rw [hV]; ring
  have α3 : α * (1 / u) < 1 := by rw [mul_one_div, div_lt_one u0]; exact αu
  have β3 : β * (1 / u) < V := by rw [mul_one_div, div_lt_iff₀ u0]; linarith
  refine UnequalIntervals.unequal k (m := 0) (n := 3) (o := 4) (by decide) (by decide) (by decide) (j := 0) (by decide) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl hb.ne'))) (nz (Or.inr (Or.inr hb.ne'))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    one_ne_zero one_ne_zero d0.ne' (s := n) (t := 1 / d) (h := 1 / d) (by rw [y0, one_smul]) (by rw [y3, one_smul, smv, ad3]; exact v3 (by ring) (by ring) (by ring)) (by rw [smv, smv, ad3, ad3]; exact v3 (by ring) (by ring) (by ring)) (by rw [y4, smv]; exact v3 (by field_simp) (by field_simp) (by ring)) (by rw [E3, ip3]; ring) n0.le id0.le id0.le (by rw [mul_one_div, div_lt_one d0]; linarith) α0.le iu.le iu.le ?_ ?_ ?_ ?_ ?_
    !₂[0, a, 1] fA ?_ (Or.inl ⟨by rw [ip3]; ring, ?_, ?_⟩) inn sgn
  · have e : V / (d - n) * (1 - n * (1 / d)) = 1 / d * V := by field_simp
    have i0 : 0 ≤ 1 - n * (1 / d) := by rw [mul_one_div, sub_nonneg, div_le_one d0]; linarith
    rw [s1, ← e]; exact mul_le_mul_of_nonneg_right β1 i0
  · rw [E2, E3]; have := mul_lt_mul_of_pos_right α3 b2; linarith
  · rw [E2, E3, s1]; exact mul_lt_mul_of_pos_right (by linarith) b2
  · rw [E2, E3, s1]; exact mul_lt_mul_of_pos_right β3 b2
  · rw [E2, E3, s1]; exact mul_lt_mul_of_pos_right β3 b2
  · rw [ip3]; have := mul_ne_zero a0.ne' hb.ne'; intro e; apply this; linarith
  · rw [ip3, ip3]; have : 0 < α * (a * b) ^ 2 + b * (a * b) := by positivity
    linarith
  · rw [ip3, ip3]
    have i1 : a ≤ 1 / u * a ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ u0]; have := mul_le_mul_of_nonneg_left au.le a0.le; linarith
    have := mul_le_mul_of_nonneg_left i1 b2.le; linarith

end BothInteriors
