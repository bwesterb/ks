import ThirdWitness.LargeEnd
import PathTwoInteriors.PosThree

/-! # Type 4 with `V > 1`: the last range `l ≥ V (1+c²V)` (064zk, section 10)

The text drops `A, C, E` with three right-angle sectors.  Here the same three stars are filled by 064zu, in the order `C, A, E`, with the axis of `A`. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior

namespace ThirdWitness

set_option maxHeartbeats 1600000 in
/-- **Drop `C, A, E`, prescribe the axis of `A`**, for `y = -z < 0 < x < 1`, `V > 1`. -/
theorem Sf.cae {B K V l m x z T δ ε a₀ : ℝ} (h : Sf B K V l (-m)) (V1 : 1 < V) (hx : x = (V - 1) * m) (hz : -z = 1 - (1 + K) * l * m) (hT : T = 1 + B * x ^ 2 + K * z ^ 2) (hδ : δ = 1 + B * x) (hε : ε = δ - K * V * z)
    (x0 : 0 < x) (x1 : x < 1) (z0 : 0 < z) (Kz : K * z ≤ 1) (ε0 : 0 < ε) (F1 : 0 < T - δ * x) (F2 : 0 < T - ε * x)
    (r1 : V ≤ a₀) (r2 : B ≤ a₀) (r3 : l * x ≤ a₀ * z) (r4 : δ * (1 + z) ≤ a₀ * (T - δ * x)) (r5 : V * T + ε * (1 + z) ≤ a₀ * (T - ε * x)) (r6 : a₀ < (1 + K) * l) : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have V0 : 0 < V := by linarith
  have J0 : 0 < 1 + K := by linarith
  have a0 : 0 < a₀ := by linarith
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have w0 : 0 < 1 + z := by linarith
  have KVz : 0 < K * V * z := by positivity
  have pos3 : 0 < T * (1 + B) - δ * ε := by
    have a : T * (1 + B) - δ * ε = K * z ^ 2 * (1 + B) + B * (1 - x) ^ 2 + δ * (K * V * z) := by rw [hε, hT, hδ]; ring
    rw [a]; positivity
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨b, c, hb, hc, hBl, hb0, hc0, Y, v, F, t₀, q, ax, k, v0, v1, v2, v3, v4⟩ := h
  rw [show (1 - V) * -m = x by rw [hx]; ring, ← hc, show 1 + (1 + K) * l * -m = -z by rw [hz]; ring] at v4
  obtain ⟨t, t0, tt, fA, -, -⟩ := axes k hb0 hc0 v0 v1 v2
  have hT' : T = 1 + (b * x) ^ 2 + (c * -z) ^ 2 := by rw [hT, hb, hc]; ring
  have qB : δ = 1 + b * x * b + c * -z * 0 := by rw [hδ, hb]; ring
  have qD : ε = 1 + b * x * b + c * -z * (c * V) := by rw [hε, hδ, hb, hc]; ring
  obtain ⟨ω, hω⟩ : ∃ ω, ω * b = c := ⟨_, div_mul_cancel₀ _ hb0.ne'⟩
  have ω0 : 0 < ω := pos_of_mul_pos_left (by rw [hω]; exact hc0) hb0.le
  have ωl : ω * ω * l = 1 := by
    refine mul_right_cancel₀ (pow_pos hb0 2).ne' ?_
    have : ω * ω * l * b ^ 2 = (ω * b) ^ 2 * l := by ring
    rw [this, hω, one_mul]; exact hBl.symm
  have cw : 0 < c * (1 + z) := mul_pos hc0 w0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ * (c * (1 + z)) = 1 + K := ⟨_, div_mul_cancel₀ _ cw.ne'⟩
  have ρ0 : 0 < ρ := pos_of_mul_pos_left (by rw [hρ]; exact J0) cw.le
  obtain ⟨τ, hτ⟩ : ∃ τ, τ * (c * (1 + z)) = 1 - K * z := ⟨_, div_mul_cancel₀ _ cw.ne'⟩
  have τ0 : 0 ≤ τ := nonneg_of_mul_nonneg_left (by rw [hτ]; linarith) cw
  have e1 : ρ = τ + c := by refine mul_right_cancel₀ cw.ne' ?_; rw [hρ, add_mul, hτ, hc]; ring
  have e2 : ρ * (c * -z) = τ * c - 1 := by
    refine mul_right_cancel₀ cw.ne' ?_
    have a : ρ * (c * -z) * (c * (1 + z)) = (1 + K) * (c * -z) := by rw [← hρ]; ring
    have b' : (τ * c - 1) * (c * (1 + z)) = (1 - K * z) * c - c * (1 + z) := by rw [← hτ]; ring
    rw [a, b']; ring
  obtain ⟨g, hg⟩ : ∃ g : E, g = ρ • !₂[1, b * x, c * -z] := ⟨_, rfl⟩
  have B' : pj g (v (q 1)) = (ρ ^ 2) • !₂[T * 1 - δ, T * b - δ * (b * x), T * 0 - δ * (c * -z)] := by rw [hg, UnequalIntervals.pjs, v1, pjE hT' qB]
  have D' : pj g (v (q 3)) = (ρ ^ 2) • !₂[T * 1 - ε, T * b - ε * (b * x), T * (c * V) - ε * (c * -z)] := by rw [hg, UnequalIntervals.pjs, v3, pjE hT' qD]
  have rr : 0 < ρ ^ 2 := by positivity
  have hJ : 1 + c * c = 1 + K := by rw [hc]; ring
  have n3 : ⟪(!₂[c, 0, -1] : E), !₂[c, 0, -1]⟫_ℝ = 1 + K := by rw [ip3, ← hJ]; ring
  have n2 : ⟪(!₂[0, 1, 0] : E), !₂[0, 1, 0]⟫_ℝ = 1 := by rw [ip3]; ring
  have ωa : ω * a₀ * b = c * a₀ := by rw [← hω]; ring
  have key : ω * a₀ * ω < 1 + K := by
    have a := mul_lt_mul_of_pos_left r6 (mul_pos ω0 ω0)
    have : ω * ω * ((1 + K) * l) = 1 + K := by linear_combination (1 + K) * ωl
    linarith
  have cJ := mul_pos hc0 J0
  have hKK : c * c = K := by rw [hc]; ring
  have hc3 : c * (c * c) = c * K := by rw [hKK]
  have lo : -(ω * a₀) * b = -(c * a₀) := by linarith
  have lo2 : -((1 + K) * (ω * a₀)) * b = -(c * (1 + K) * a₀) := by linear_combination (-(1 + K)) * ωa
  refine PathTwoInteriors.tri k (m := 2) (n := 0) (o := 4) (p₁ := 1) (p₂ := 3) (by decide) (by decide) (by decide) (j := 0) (by decide) (by decide) (e₁ := !₂[1, 0, c]) (e₂ := !₂[0, 1, 0]) (e₃ := !₂[c, 0, -1]) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inl hc0.ne')) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1 / (1 + K)) (γ₃ := 1 / ρ) (s := c) (t := τ) (h := ρ * (b * x)) (σ := c) (a := ω * a₀) (b := (1 + K) * (ω * a₀)) (c := ω) (d := 0) (g := g) one_ne_zero (one_div_ne_zero J0.ne') (one_div_ne_zero ρ0.ne') (by rw [v2, one_smul]) ?_ ?_ ?_ (by rw [n3, ip3, ← hJ]; ring) hc0.le τ0 (by positivity) ?_ (by positivity) ω0.le le_rfl ?_ ?_ ?_ ?_ ?_ !₂[0, t, 1] fA ?_ (Or.inr ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · rw [v0, smv, PairTypes.add3, smv]; refine PairTypes.v3 ?_ (by ring) (by ring)
    rw [hJ]; field_simp
  · rw [hg, smv, smv, smv, PairTypes.add3, PairTypes.add3]; exact PairTypes.v3 (by linarith) (by ring) (by linarith)
  · rw [hg, smul_smul, one_div_mul_cancel ρ0.ne', one_smul, v4]
  · refine lt_of_mul_lt_mul_right (?_ : _ * (c * (1 + z)) < _ * (c * (1 + z))) cw.le
    have : c * τ * (c * (1 + z)) = c * (τ * (c * (1 + z))) := by ring
    rw [this, hτ]; have := mul_pos hc0 z0; have := mul_pos hc0 (mul_pos K0 z0); linarith
  · rw [hJ]
    refine le_of_mul_le_mul_right (?_ : _ * (c * (1 + z)) ≤ _ * (c * (1 + z))) cw
    have a : ρ * (b * x) * (1 + K) * (c * (1 + z)) = (1 + K) ^ 2 * (b * x) := by rw [← hρ]; ring
    have b' : (1 + K) * (ω * a₀) * (1 - c * τ) * (c * (1 + z)) = (1 + K) ^ 2 * (c * (ω * (a₀ * z))) := by
      have : (1 - c * τ) * (c * (1 + z)) = c * (z * (1 + K)) := by linear_combination (-c) * hτ
      linear_combination ((1 + K) * (ω * a₀)) * this
    have d : b * x = c * (ω * (l * x)) := by
      have : c * ω * l = b := by rw [← hω]; linear_combination b * ωl
      rw [← this]; ring
    rw [a, b', d]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r3 ω0.le) hc0.le) (by positivity)
  · rw [n2, n3, mul_one]; exact key
  · rw [n3, mul_zero, zero_mul, hJ]; positivity
  · rw [n2, n3, mul_one, hJ]; have := mul_lt_mul_of_pos_left key J0; linarith
  · rw [n3, mul_zero, zero_mul, hJ]; positivity
  · rw [ip3]; intro h; apply t0.ne'; linarith
  · rw [ip3, ip3]; ring
  · rw [ip3, ip3, ip3]
    have bct : 1 ≤ b * c * t := by rw [tt]; have := sq_nonneg t; linarith
    have a : 1 ≤ ω * a₀ * t := by
      have a1 : ω * B * t = b * c * t := by rw [hb, ← hω]; ring
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r2 ω0.le) t0.le; linarith
    have b' := mul_le_mul_of_nonneg_left a (mul_pos J0 t0).le
    have e : (0 * c + t * 0 + 1 * -1 - c * (0 * 1 + t * 0 + 1 * c)) * (0 * 0 + t * 1 + 1 * 0) = -((1 + K) * t) := by rw [← hJ]; ring
    rw [e]; linarith
  · rw [ip3, ip3, ip3]
    have e : (0 * c + t * 0 + 1 * -1 - c * (0 * 1 + t * 0 + 1 * c)) * (0 * 0 + t * 1 + 1 * 0) = -((1 + K) * t) := by rw [← hJ]; ring
    rw [e, zero_mul]; have := mul_pos J0 t0; linarith
  · rw [v1]
    refine PathTwoInteriors.mkIn (κ := 1) (α := 1) (β := b) (γ := c) one_ne_zero hb0 (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) ?_ hω.ge ?_ (by linarith)
    · rw [lo]; have := mul_pos hc0 a0; linarith
    · rw [lo2]; have := mul_pos cJ a0; linarith
  · rw [v3]
    refine PathTwoInteriors.mkIn (κ := 1) (α := 1 + K * V) (β := b) (γ := -(c * (V - 1))) one_ne_zero hb0 (by rw [ip3, hc]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) ?_ ?_ ?_ ?_
    · rw [lo]; have := mul_le_mul_of_nonneg_left r1 hc0.le; linarith
    · rw [hω]; have := mul_pos hc0 V0; linarith
    · rw [lo2]; have := mul_le_mul_of_nonneg_left r1 cJ.le; linarith
    · rw [zero_mul]; have := mul_pos cJ V0; linarith
  · rw [B']
    have β0 : 0 < b * (T - δ * x) := mul_pos hb0 F1
    have δz := mul_pos δ0 z0
    refine PathTwoInteriors.mkIn (κ := ρ ^ 2) (α := T - δ + K * (δ * z)) (β := b * (T - δ * x)) (γ := c * (T - δ * (1 + z))) rr.ne' β0 (by rw [real_inner_smul_left, ip3, hc]; ring) (by rw [real_inner_smul_left, ip3]; ring) (by rw [real_inner_smul_left, ip3]; ring) ?_ ?_ ?_ ?_
    · rw [← mul_assoc, lo]; have := mul_le_mul_of_nonneg_left (by linarith : -(a₀ * (T - δ * x)) ≤ T - δ * (1 + z)) hc0.le; linarith
    · rw [← mul_assoc, hω]; refine mul_le_mul_of_nonneg_left ?_ hc0.le; have := mul_pos δ0 (by linarith : 0 < 1 - x); linarith
    · rw [← mul_assoc, lo2]; have := mul_le_mul_of_nonneg_left (by linarith : δ * z ≤ a₀ * (T - δ * x)) cJ.le; linarith
    · rw [zero_mul]; have := mul_pos cJ δz; linarith
  · rw [D']
    have β0 : 0 < b * (T - ε * x) := mul_pos hb0 F2
    have εz := mul_pos ε0 z0
    have VT : 0 < V * T := mul_pos V0 (by linarith)
    have UT : 0 < (V - 1) * T := mul_pos (by linarith) (by linarith)
    refine PathTwoInteriors.mkIn (κ := ρ ^ 2) (α := T - ε + K * (V * T + ε * z)) (β := b * (T - ε * x)) (γ := -(c * ((V - 1) * T + ε * (1 + z)))) rr.ne' β0 (by rw [real_inner_smul_left, ip3, hc]; ring) (by rw [real_inner_smul_left, ip3]; ring) (by rw [real_inner_smul_left, ip3]; ring) ?_ ?_ ?_ ?_
    · rw [← mul_assoc, lo]; have := mul_le_mul_of_nonneg_left (by linarith : (V - 1) * T + ε * (1 + z) ≤ a₀ * (T - ε * x)) hc0.le; linarith
    · rw [← mul_assoc, hω]; have := mul_pos hc0 F2; have := mul_pos hc0 (by linarith : 0 < (V - 1) * T + ε * (1 + z)); linarith
    · rw [← mul_assoc, lo2]; have := mul_le_mul_of_nonneg_left (by linarith : V * T + ε * z ≤ a₀ * (T - ε * x)) cJ.le; linarith
    · rw [zero_mul]; have := mul_pos cJ (by linarith : 0 < V * T + ε * z); linarith
  · rw [B', D', v3, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ip3, ip3, ip3]
    have e : (T * 1 - δ) * 1 + (T * b - δ * (b * x)) * b + (T * 0 - δ * (c * -z)) * (c * V) = T * (1 + B) - δ * ε := by
      linear_combination (-T) * hb + δ * qD
    rw [e]
    have := mul_pos (mul_pos (mul_pos rr rr) rr) (mul_pos (mul_pos (mul_pos hb0 F1) (mul_pos hb0 F2)) pos3); linarith

set_option maxHeartbeats 1000000 in
/-- **Section 10: `V (1+c²V) ≤ l`.** -/
theorem Sf.large_four {B K V l m s W N h' y : ℝ} (h : Sf B K V l (-m)) (V1 : 1 < V) (m0 : 0 < m) (hy : y = 1 - (1 + K) * l * m) (hs : s = 1 - B * m) (hW : W = (1 + K) * l - (V - 1)) (hN : N = 1 + B + K * V ^ 2) (hh : h' = 1 + K * V) (s0 : 0 < s) (W0 : 0 < W) (x1 : (V - 1) * m < 1)
    (c1 : V * h' ≤ l) (hZ : y < 0 → (1 + K * V ^ 2) * ((V - 1) * m) - K * V * y ≤ 1) : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have V0 : 0 < V := by linarith
  have KV := mul_pos K0 V0
  have h1 : 1 < h' := by rw [hh]; linarith
  have J0 : 0 < 1 + K := by linarith
  have H0 : 0 < 1 + B := by linarith
  have KV2 := mul_pos K0 (pow_pos V0 2)
  have N1 : 1 + B < N := by rw [hN]; linarith
  have N0 : 0 < N := by linarith
  have bd : (1 + B) * V < l * N := by
    have a := mul_le_mul_of_nonneg_right c1 N0.le
    have b := mul_lt_mul_of_pos_left N1 (mul_pos V0 (by linarith : 0 < h'))
    have d := mul_lt_mul_of_pos_left h1 (mul_pos V0 H0)
    linarith
  rcases lt_or_ge 0 ((N * W - (1 + B) * V * h') * s + N * V * y) with E | E
  · exact h.large_bd V1 m0 hy hs hW hN hh s0 W0 x1 bd E
  have BV : K * V * h' ≤ B := by rw [hB]; have := mul_le_mul_of_nonneg_left c1 K0.le; linarith
  have B4 : 4 ≤ K * B := by linarith
  have l4 : 4 ≤ K * K * l := by rw [hB] at B4; linarith
  -- `G ≥ l/2`
  have l2 : 2 * V ≤ l := by
    rcases le_or_gt 1 (K * V) with c | c
    · have := mul_le_mul_of_nonneg_left c V0.le; rw [hh] at c1; linarith
    · have a1 : K * V * (K * V) ≤ 1 * 1 := mul_le_mul c.le c.le KV.le zero_le_one
      have a2 : K * K * (4 * V) ≤ K * K * l := by
        have b1 : K * K * (4 * V) ≤ 4 * (K * V * (K * V)) := by have := mul_pos (mul_pos K0 K0) V0; have := mul_pos this (by linarith : 0 < V - 1); linarith
        linarith
      have := le_of_mul_le_mul_left a2 (mul_pos K0 K0); linarith
  have G2 : 0 ≤ N * (l - 2 * V) + 2 * (1 + B) * (1 + B - V) := by
    rcases le_or_gt V (1 + B) with c | c
    · have := mul_nonneg N0.le (by linarith : 0 ≤ l - 2 * V); have := mul_nonneg H0.le (by linarith : 0 ≤ 1 + B - V); linarith
    · have KV4 : 4 < K * V := by have := mul_lt_mul_of_pos_left c K0; linarith
      have l5 : 5 * V ≤ l := by rw [hh] at c1; have := mul_lt_mul_of_pos_left KV4 V0; linarith
      have a1 := mul_le_mul_of_nonneg_left l5 N0.le
      have a2 := mul_lt_mul_of_pos_right N1 V0
      have a3 := mul_pos H0 H0
      have a4 := mul_pos N0 V0
      linarith
  have sl : s * l ≤ 2 * V * -y := by
    have e : 2 * ((N * W - (1 + B) * V * h') * s + N * V * y) = N * (s * l + 2 * V * y) + s * (N * (l - 2 * V) + 2 * (1 + B) * (1 + B - V)) := by rw [hW, hN, hh, hB]; ring
    have a := mul_nonneg s0.le G2
    have : N * (s * l + 2 * V * y) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right this N0; linarith
  have y0 : y < 0 := by
    by_contra c; push Not at c; have := mul_nonneg V0.le c; have := mul_pos s0 l0; linarith
  have Z := hZ y0
  obtain ⟨z, hz⟩ : ∃ z, z = -y := ⟨_, rfl⟩
  have yz : y = -z := by linarith
  have z0 : 0 < z := by linarith
  rw [yz] at Z sl
  obtain ⟨x, hx⟩ : ∃ x, x = (V - 1) * m := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact mul_pos (by linarith) m0
  rw [← hx] at Z x1
  have KVz : K * V * z < 1 := by have := mul_pos (by positivity : 0 < 1 + K * V ^ 2) x0; linarith
  have Kz0 := mul_pos K0 z0
  have Kz : K * z < 1 := by have := mul_lt_mul_of_pos_right V1 Kz0; linarith
  have Js : (1 + K) * s = 1 - K * z := by rw [hz, hy, hs, hB]; ring
  have zs : z + s = l * m := by rw [hz, hy, hs, hB]; ring
  have lx : l * x = (V - 1) * (z + s) := by rw [zs, hx]; ring
  have Ks : K * (z + s) = 1 - s := by linarith
  have Jlx : (1 + K) * (l * x) = (V - 1) * (1 + z) := by rw [lx]; have : (1 + K) * (z + s) = 1 + z := by linarith
                                                         linear_combination (V - 1) * this
  have sB : s * B ≤ 2 := by
    have a := mul_le_mul_of_nonneg_left sl K0.le
    have e : s * B = K * (s * l) := by rw [hB]; ring
    rw [e]; linarith
  have Vz : V * z ≤ B / 4 := by
    have a : 4 * (V * z) * K ≤ B * K := by linarith
    have := le_of_mul_le_mul_right a K0; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 + B * x := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ - K * V * z := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + B * x ^ 2 + K * z ^ 2 := ⟨_, rfl⟩
  have Bx : B * x = (V - 1) * (1 - s) := by rw [← Ks, hB]; linear_combination K * lx
  have εs : ε = h' * s := by rw [hε, hδ, Bx, hh]; linear_combination (-V) * Js
  have h0 : 0 < h' := by linarith
  have ε0 : 0 < ε := by rw [εs]; exact mul_pos h0 s0
  have T1 : 1 < T := by rw [hT]; have : 0 < B * x ^ 2 := by positivity
                        have : 0 < K * z ^ 2 := by positivity
                        linarith
  have U0 : 0 < V - 1 := by linarith
  have Jl : (1 + K) * l = l + B := by rw [hB]; ring
  have lV : V + K * V ^ 2 ≤ l := by rw [hh] at c1; linarith
  -- the bound for `D`
  have i5 : ε * (V * z + V) < (l - V + B) * T := by
    have a1 : ε * (V * z + V) ≤ ε * (B / 4 + V) := mul_le_mul_of_nonneg_left (by linarith) ε0.le
    have a2 : ε * B ≤ h' * 2 := by rw [εs]; have := mul_le_mul_of_nonneg_left sB h0.le; linarith
    have a3 : ε * V ≤ B / 2 := by
      refine le_of_mul_le_mul_left (?_ : K * h' * _ ≤ K * h' * _) (mul_pos K0 h0)
      have b1 : K * h' * (ε * V) = ε * (K * V * h') := by ring
      have b2 := mul_le_mul_of_nonneg_left BV ε0.le
      have b3 := mul_le_mul_of_nonneg_left B4 h0.le
      rw [b1]; linarith
    have a4 : 1 < B := by
      by_contra c; push Not at c
      have K4 : 4 ≤ K := by have := mul_le_mul_of_nonneg_left c K0.le; linarith
      have := mul_lt_mul_of_pos_left V1 K0
      have : K * V * 1 < K * V * h' := mul_lt_mul_of_pos_left h1 KV
      linarith
    have a5 : 0 < l - V + B := by linarith
    have a6 := mul_lt_mul_of_pos_left T1 a5
    have a7 : K * V * 1 < K * V * V := mul_lt_mul_of_pos_left V1 KV
    have a8 : h' / 2 ≤ 1 / 2 + K * V / 2 := by rw [hh]; linarith
    linarith
  have r5 : V * T + ε * (1 + z) < (1 + K) * l * (T - ε * x) := by
    have e : (1 + K) * l * (T - ε * x) - (V * T + ε * (1 + z)) = (l - V + B) * T - ε * (V * z + V) := by linear_combination (-ε) * Jlx + T * Jl
    linarith
  -- the bound for `B`
  have sh : K * (V - 1) * s * h' < 2 := by
    have a1 := mul_le_mul_of_nonneg_left BV s0.le
    have a2 := mul_pos (mul_pos K0 s0) h0
    linarith
  have i4 : δ * (V * z + V) < (1 + K) * l * T := by
    have d1 : δ * h' < 2 * h' + 2 := by
      have e : δ = 1 + (V - 1) * (K * (z + s)) := by rw [hδ, Bx, Ks]
      have a1 : (V - 1) * K * z < 1 := by linarith
      have a2 := mul_lt_mul_of_pos_right a1 h0
      rw [e]; linarith
    have δ0 : 0 < δ := by rw [hδ]; positivity
    have a3 : K * (V * z + V) ≤ h' := by rw [hh]; linarith
    have a4 := mul_le_mul_of_nonneg_left a3 δ0.le
    have a5 : 2 * h' + 2 ≤ K * (l + B) := by
      have : 2 * (K * V) ≤ K * l := by
        have := mul_le_mul_of_nonneg_left l2 K0.le; linarith
      rw [hh]; linarith
    have a6 : δ * (V * z + V) < l + B := by
      refine lt_of_mul_lt_mul_left (?_ : K * _ < K * _) K0.le; linarith
    rw [Jl]; have := mul_lt_mul_of_pos_left T1 (by linarith : 0 < l + B); linarith
  have r4 : δ * (1 + z) < (1 + K) * l * (T - δ * x) := by
    have e : (1 + K) * l * (T - δ * x) - δ * (1 + z) = (1 + K) * l * T - δ * (V * z + V) := by linear_combination (-δ) * Jlx
    linarith
  have Jl0 : 0 < (1 + K) * l := mul_pos J0 l0
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have F1 : 0 < T - δ * x := pos_of_mul_pos_right (lt_trans (mul_pos δ0 (by linarith : 0 < 1 + z)) r4) Jl0.le
  have F2 : 0 < T - ε * x := by refine pos_of_mul_pos_right (lt_trans ?_ r5) Jl0.le; have := mul_pos V0 (by linarith : 0 < T); have := mul_pos ε0 z0; linarith
  have xz : x < (1 + K) * z := by
    have a1 : l * x < l * z := by
      refine lt_of_mul_lt_mul_left (?_ : l * _ < l * _) l0.le
      have b1 := mul_le_mul_of_nonneg_left sl U0.le
      have b2 := mul_le_mul_of_nonneg_right l2 (mul_pos l0 z0).le
      have b3 := mul_le_mul_of_nonneg_right l2 (mul_pos V0 z0).le
      have b4 := mul_pos l0 z0
      have b5 := mul_pos V0 z0
      rw [lx]; linarith
    have := lt_of_mul_lt_mul_left a1 l0.le; linarith
  -- the largest of the five numbers
  have ex : ∃ a₀, V ≤ a₀ ∧ B ≤ a₀ ∧ l * x ≤ a₀ * z ∧ δ * (1 + z) ≤ a₀ * (T - δ * x) ∧ V * T + ε * (1 + z) ≤ a₀ * (T - ε * x) ∧ a₀ < (1 + K) * l := by
    refine ⟨max (max V B) (max (l * x / z) (max (δ * (1 + z) / (T - δ * x)) ((V * T + ε * (1 + z)) / (T - ε * x)))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · rw [← div_le_iff₀ z0]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [← div_le_iff₀ F1]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    · rw [← div_le_iff₀ F2]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    · refine max_lt (max_lt (by rw [Jl]; linarith) (by rw [Jl]; linarith)) (max_lt ?_ (max_lt ?_ ?_))
      · rw [div_lt_iff₀ z0]; have := mul_lt_mul_of_pos_left xz l0; linarith
      · rw [div_lt_iff₀ F1]; exact r4
      · rw [div_lt_iff₀ F2]; exact r5
  obtain ⟨a₀, g1, g2, g3, g4, g5, g6⟩ := ex
  exact h.cae V1 hx (by rw [← hy, yz]) hT hδ hε x0 x1 z0 Kz.le ε0 F1 F2 g1 g2 g3 g4 g5 g6

/-- **`V > 1` is impossible.** -/
theorem Sf.large {B K V l n : ℝ} (h : Sf B K V l n) (V1 : 1 < V) (n0 : n ≠ 0) : False := by
  rcases lt_or_gt_of_ne n0 with n1 | n1
  swap
  · exact h.large_one V1 n1
  obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, by ring⟩
  have m0 : 0 < m := by linarith
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have V0 : 0 < V := by linarith
  have J0 : 0 < 1 + K := by linarith
  have Js : (1 + K) * (1 - B * m) = 1 + K * (1 - (1 + K) * l * m) := by rw [hB]; ring
  have x0 : 0 < (V - 1) * m := mul_pos (by linarith) m0
  have KV2 := mul_pos K0 (pow_pos V0 2)
  rcases lt_or_ge 0 (1 - (1 + K) * l * m) with y | y
  · have s0 : 0 < 1 - B * m := pos_of_mul_pos_right (by rw [Js]; positivity) J0.le
    rcases le_or_gt ((1 + K) * l) (V - 1) with w | w
    · exact h.large_cd0 V1 m0 s0 w
    have x1 : (V - 1) * m < 1 := by have := mul_pos (by linarith : 0 < (1 + K) * l - (V - 1)) m0; linarith
    rcases lt_or_ge l (V * (1 + K * V)) with c | c
    · exact h.large_three V1 m0 rfl rfl rfl rfl rfl s0 (by linarith) x1 c
    · exact h.large_four V1 m0 rfl rfl rfl rfl rfl s0 (by linarith) x1 c (fun y' => absurd y (not_lt.2 y'.le))
  · rcases lt_or_ge 0 ((1 + B + K * V ^ 2) * ((V - 1) * m) - (1 + B * ((V - 1) * m) + K * V * (1 - (1 + K) * l * m))) with Z | Z
    · exact h.large_two V1 m0 y Z
    have Z' : (1 + K * V ^ 2) * ((V - 1) * m) - K * V * (1 - (1 + K) * l * m) ≤ 1 := by linarith
    have KVy := mul_nonneg (mul_pos K0 V0).le (neg_nonneg.2 y)
    have q := mul_pos KV2 x0
    have x1 : (V - 1) * m < 1 := by linarith
    have Ky : K * -(1 - (1 + K) * l * m) < 1 := by
      have := mul_nonneg (mul_nonneg K0.le (neg_nonneg.2 y)) (by linarith : 0 ≤ V - 1); linarith
    have s0 : 0 < 1 - B * m := pos_of_mul_pos_right (by rw [Js]; linarith) J0.le
    have w : 0 < (1 + K) * l - (V - 1) := by
      refine pos_of_mul_pos_left (?_ : 0 < _ * m) m0.le; linarith
    rcases lt_or_ge l (V * (1 + K * V)) with c | c
    · exact h.large_three V1 m0 rfl rfl rfl rfl rfl s0 w x1 c
    · exact h.large_four V1 m0 rfl rfl rfl rfl rfl s0 w x1 c (fun _ => Z')

end ThirdWitness
