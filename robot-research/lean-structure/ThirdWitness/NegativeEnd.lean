import ThirdWitness.Negative
import PathTwoInteriors.PosTwo

/-! # Type 4 with negative `V`: three stars for large `u`

064zk, section 4, drops `A, C, D` with three right-angle sectors in both cases.  Here the interval theorem 064zu does it,
for all `x ≥ 1`: `A, C, E` with the axis of `C` if `x < 1 + c² y²`, otherwise `A, B, E` with the axis of `B`.  All slopes are at most zero in both tests. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior

namespace ThirdWitness

/-- The projection to the plane of `E`. -/
theorem pjE {e f v0 v1 v2 T q : ℝ} (hT : T = 1 + e ^ 2 + f ^ 2) (hq : q = v0 + e * v1 + f * v2) : pj (!₂[1, e, f] : E) !₂[v0, v1, v2] = !₂[T * v0 - q, T * v1 - q * e, T * v2 - q * f] := by
  rw [UnequalIntervals.pj3, hT, hq]; exact PairTypes.v3 (by ring) (by ring) (by ring)

set_option maxHeartbeats 1000000 in
/-- **`1 ≤ x`, `C·D < 0`, `(1+b²) y ≤ l x`**: drop `A, B, E`, prescribe the axis of `B`. -/
theorem Sf.neg_seven {B K u l n : ℝ} (h : Sf B K (-u) l n) (u0 : 0 < u) (x1' : 1 < (1 + u) * n) (h0 : 1 - K * u < 0) (hr : (1 + B) * (1 + (1 + K) * l * n) ≤ l * ((1 + u) * n)) : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have x1 := x1'.le
  have B0 : 0 < B := by rw [hB]; positivity
  have L0 : 0 < 1 + u := by linarith
  have n0 : 0 < n := pos_of_mul_pos_right (by linarith) L0.le
  obtain ⟨x, hx⟩ : ∃ x, x = (1 + u) * n := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 + (1 + K) * l * n := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + B * n := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have y1 : 1 < y := by rw [hy]; have : 0 < (1 + K) * l * n := by positivity
                        linarith
  have y0 : 0 < y := by linarith
  have ys : y - s = l * n := by rw [hy, hs, hB]; ring
  have ln := mul_pos l0 n0
  have Js : 1 + K * y = (1 + K) * s := by rw [hy, hs, hB]; ring
  rw [← hx] at x1 x1' hr; rw [← hy] at hr
  have x0 : 0 < x := by linarith
  have Bx : 4 < B * x := by
    have a := mul_le_mul_of_nonneg_left hr K0.le
    have b : K * (l * x) = B * x := by rw [hB]; ring
    have c : K * ((1 + B) * 1) < K * ((1 + B) * y) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left y1 (by linarith)) K0
    linarith
  have Bxx : y < 1 + B * x ^ 2 := by
    have a := mul_le_mul_of_nonneg_left hr K0.le
    have b : K * (l * x) = B * x := by rw [hB]; ring
    have c := mul_le_mul_of_nonneg_right BK y0.le
    have d := mul_le_mul_of_nonneg_left x1 (mul_pos B0 x0).le
    have e := mul_pos K0 y0
    linarith
  obtain ⟨b, c, hb, hc, hBl, hb0, hc0, Y, v, F, t₀, z, ax, k, v0, v1, v2, v3, v4⟩ := h
  rw [show (1 - -u) * n = x by rw [hx]; ring] at v4
  rw [← hc, ← hy] at v4
  obtain ⟨t, t0, tt, -, fB, -⟩ := axes k hb0 hc0 v0 v1 v2
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + (b * x) ^ 2 + (c * y) ^ 2 := ⟨_, rfl⟩
  have hT' : T = 1 + B * x ^ 2 + K * y ^ 2 := by rw [hT, hb, hc]; ring
  have hTs : (1 + K) * s ^ 2 < T := by
    have e : (1 + K) * T - ((1 + K) * s) ^ 2 = (1 + K) * (B * x ^ 2) + (K * y ^ 2 - 2 * (K * y) + K) := by rw [← Js, hT']; ring
    have f : K * y ^ 2 - 2 * (K * y) + K = K * (y - 1) ^ 2 := by ring
    have g : 0 < (1 + K) * (B * x ^ 2) := by positivity
    have i : 0 ≤ K * (y - 1) ^ 2 := by positivity
    refine lt_of_mul_lt_mul_left (?_ : (1 + K) * _ < (1 + K) * _) (by linarith : 0 ≤ 1 + K); linarith
  obtain ⟨η, hη⟩ : ∃ η, η = (K * u - 1) * s := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; exact mul_pos (by linarith) s0
  have qC : (1 + K) * s = 1 + b * x * 0 + c * y * c := by rw [← Js, hc]; ring
  have qD : -η = 1 + b * x * b + c * y * (c * -u) := by
    have a : 1 + b * x * b + c * y * (c * -u) = 1 + B * x - K * u * y := by rw [hb, hc]; ring
    rw [a, hη, hs, hx, hy, hB]; ring
  have p1 : 0 < T - (1 + K) * s * y := by
    have a : T - (1 + K) * s * y = 1 + B * x ^ 2 - y := by rw [← Js, hT']; ring
    rw [a]; linarith
  have p2 : 0 < u * T - η * y := by
    have a : u * T - η * y = u * (1 + B * x ^ 2) + u * (K * y * (y - s)) + s * y := by rw [hη, hT']; ring
    rw [a, ys]; positivity
  have T0 : 0 < T := by rw [hT]; positivity
  have bx : 0 < b * x := mul_pos hb0 x0
  have cy : 0 < c * y := mul_pos hc0 y0
  obtain ⟨r, hr'⟩ : ∃ r, r = 1 / (b * x) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr']; positivity
  have rb : r * (b * x) = 1 := by rw [hr']; field_simp
  obtain ⟨g, hg⟩ : ∃ g : E, g = r • !₂[1, b * x, c * y] := ⟨_, rfl⟩
  have C' : pj g (v (z 2)) = (r ^ 2) • !₂[T * 1 - (1 + K) * s, T * 0 - (1 + K) * s * (b * x), T * c - (1 + K) * s * (c * y)] := by rw [hg, UnequalIntervals.pjs, v2, pjE hT qC]
  have D' : pj g (v (z 3)) = (r ^ 2) • !₂[T * 1 - -η, T * b - -η * (b * x), T * (c * -u) - -η * (c * y)] := by rw [hg, UnequalIntervals.pjs, v3, pjE hT qD]
  have rr : 0 < r ^ 2 := by positivity
  have rrr : 0 < r ^ 2 * r ^ 2 := by positivity
  have J0 : 0 < 1 + K := by linarith
  refine PathTwoInteriors.triNeg k (m := 0) (n := 1) (o := 4) (p₁ := 2) (p₂ := 3) (by decide) (by decide) (by decide) (j := 1) (by decide) (by decide) (e₁ := !₂[1, 0, 0]) (e₂ := !₂[0, 0, 1]) (e₃ := !₂[0, 1, 0]) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inl one_ne_zero))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1) (γ₃ := b * x) (s := b) (t := r) (h := r * (c * y)) (σ := b) (g := g) one_ne_zero one_ne_zero bx.ne' (by rw [v0, one_smul]) ?_ ?_ ?_ (by rw [ip3, ip3]; ring) hb0.le r0.le (by positivity) ?_ !₂[b, -1, t] fB ?_ (Or.inr (by rw [ip3, ip3]; ring)) ?_ ?_ ?_ ?_ ?_
  · rw [v1]; ext i; fin_cases i <;> simp
  · rw [hg]; ext i; fin_cases i <;> simp; exact rb
  · rw [hg, smul_smul, mul_comm, rb, one_smul, v4]
  · refine lt_of_mul_lt_mul_right (?_ : _ * (b * x) < _ * (b * x)) bx.le
    have : b * r * (b * x) = b * (r * (b * x)) := by ring
    rw [this, rb]
    have := mul_lt_mul_of_pos_left x1' hb0; linarith
  · refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply t0.ne'; linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; have : 0 < (1 + b * b) * t := by positivity
      linarith
  · rw [v2]; refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply hc0.ne'; linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; have : 0 < b * c := by positivity
      linarith
  · have cu : 0 < c * u := mul_pos hc0 u0
    rw [v3]; refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply cu.ne'; linarith
    · rw [ip3]; have : 0 < b * (c * u) := by positivity
      linarith
    · rw [ip3, ip3]; apply le_of_eq; ring
  · have q1 : 0 < c * (T - (1 + K) * s * y) := mul_pos hc0 p1
    have q2 : 0 < (1 + K) * s * (b * x) := by positivity
    have q3 : 0 < b * (T - (1 + K) * s) := mul_pos hb0 (by have := mul_pos (mul_pos J0 s0) (by linarith : 0 < y - 1); linarith)
    rw [C']; refine ⟨?_, ?_, ?_⟩ <;> rw [real_inner_smul_left, ip3]
    · intro h; rcases mul_eq_zero.1 h with h | h
      · exact rr.ne' h
      · apply q1.ne'; linarith
    · rw [real_inner_smul_left, ip3]; have := mul_pos rrr (mul_pos q1 q2); linarith
    · rw [real_inner_smul_left, real_inner_smul_left, ip3, ip3]; have := mul_pos rrr (mul_pos q1 q2); have := mul_pos rrr (mul_pos q1 q3); linarith
  · have q1 : 0 < c * (u * T - η * y) := mul_pos hc0 p2
    have q2 : 0 < b * (T + η * x) := by positivity
    have q3 : 0 ≤ b * (η * (x - 1)) := mul_nonneg hb0.le (mul_nonneg η0.le (by linarith))
    rw [D']; refine ⟨?_, ?_, ?_⟩ <;> rw [real_inner_smul_left, ip3]
    · intro h; rcases mul_eq_zero.1 h with h | h
      · exact rr.ne' h
      · apply q1.ne'; linarith
    · rw [real_inner_smul_left, ip3]; have := mul_pos rrr (mul_pos q1 q2); linarith
    · rw [real_inner_smul_left, real_inner_smul_left, ip3, ip3]; have := mul_nonneg rrr.le (mul_nonneg q1.le q3); linarith
  · rw [C', D', v3, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ip3, ip3, ip3]
    have q1 : 0 < c * (T - (1 + K) * s * y) := mul_pos hc0 p1
    have q2 : 0 < c * (u * T - η * y) := mul_pos hc0 p2
    have q3 : 0 < (K * u - 1) * (T - (1 + K) * s ^ 2) := mul_pos (by linarith) (by linarith)
    have e : (T * 1 - (1 + K) * s) * 1 + (T * 0 - (1 + K) * s * (b * x)) * b + (T * c - (1 + K) * s * (c * y)) * (c * -u) = -((K * u - 1) * (T - (1 + K) * s ^ 2)) := by
      rw [hη] at qD
      have q := hc
      linear_combination (T * u) * hc + ((1 + K) * s) * qD
    rw [e]
    have := mul_pos (mul_pos rrr rr) (mul_pos (mul_pos q1 q2) q3); linarith

set_option maxHeartbeats 1000000 in
/-- **`1 ≤ x < 1 + c² y²`**: drop `A, C, E`, prescribe the axis of `C`. -/
theorem Sf.neg_eight {B K u l n : ℝ} (h : Sf B K (-u) l n) (u0 : 0 < u) (x1 : 1 ≤ (1 + u) * n) (hF : (1 + u) * n < 1 + K * (1 + (1 + K) * l * n) ^ 2) : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have L0 : 0 < 1 + u := by linarith
  have n0 : 0 < n := pos_of_mul_pos_right (by linarith) L0.le
  obtain ⟨x, hx⟩ : ∃ x, x = (1 + u) * n := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 + (1 + K) * l * n := ⟨_, rfl⟩
  have y1 : 1 < y := by rw [hy]; have : 0 < (1 + K) * l * n := by positivity
                        linarith
  have y0 : 0 < y := by linarith
  have key : 0 < u * (1 + B * x ^ 2 + K * y ^ 2) + (1 + B * x - K * u * y) * y := by
    have : u * (1 + B * x ^ 2 + K * y ^ 2) + (1 + B * x - K * u * y) * y = u * (1 + B * x ^ 2) + (1 + B * x) * y := by ring
    have x0 : 0 < x := by rw [hx]; linarith
    rw [this]; positivity
  rw [← hx] at x1 hF; rw [← hy] at hF
  have x0 : 0 < x := by linarith
  have xx := mul_nonneg (mul_pos B0 x0).le (by linarith : 0 ≤ x - 1)
  have Ky : 0 < K * y ^ 2 := by positivity
  have Kuy : 0 < K * u * y := by positivity
  have Kuxy : 0 < K * u * y * x := by positivity
  have BK1 : 0 < (1 + B) * (K * y ^ 2) := by positivity
  have BK2 : 0 ≤ B * (x - 1) ^ 2 := by positivity
  have BK3 : 0 < (1 + B * x) * (K * u * y) := by positivity
  have δ0 : 0 < 1 + B * x := by positivity
  obtain ⟨b, c, hb, hc, hBl, hb0, hc0, Y, v, F, t₀, z, ax, k, v0, v1, v2, v3, v4⟩ := h
  rw [show (1 - -u) * n = x by rw [hx]; ring] at v4
  rw [← hc, ← hy] at v4
  obtain ⟨t, t0, tt, -, -, fC⟩ := axes k hb0 hc0 v0 v1 v2
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + (b * x) ^ 2 + (c * y) ^ 2 := ⟨_, rfl⟩
  have hT' : T = 1 + B * x ^ 2 + K * y ^ 2 := by rw [hT, hb, hc]; ring
  rw [← hT'] at key
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 + B * x := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 + B * x - K * u * y := ⟨_, rfl⟩
  rw [← hε] at key; rw [← hδ] at δ0
  have qB : δ = 1 + b * x * b + c * y * 0 := by rw [hδ, hb]; ring
  have qD : ε = 1 + b * x * b + c * y * (c * -u) := by rw [hε, hb, hc]; ring
  have p1 : 0 < T - δ * x := by rw [hT', hδ]; linarith
  have p2 : 0 < T - ε * x := by rw [hT', hε]; linarith
  have p3 : 0 < T - δ := by rw [hT', hδ]; linarith
  have p4 : 0 < T - ε := by rw [hT', hε]; linarith
  have bx : 0 < b * x := mul_pos hb0 x0
  have cy : 0 < c * y := mul_pos hc0 y0
  obtain ⟨r, hr'⟩ : ∃ r, r = 1 / (c * y) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr']; positivity
  have rc : r * (c * y) = 1 := by rw [hr']; field_simp
  obtain ⟨g, hg⟩ : ∃ g : E, g = r • !₂[1, b * x, c * y] := ⟨_, rfl⟩
  have B' : pj g (v (z 1)) = (r ^ 2) • !₂[T * 1 - δ, T * b - δ * (b * x), T * 0 - δ * (c * y)] := by rw [hg, UnequalIntervals.pjs, v1, pjE hT qB]
  have D' : pj g (v (z 3)) = (r ^ 2) • !₂[T * 1 - ε, T * b - ε * (b * x), T * (c * -u) - ε * (c * y)] := by rw [hg, UnequalIntervals.pjs, v3, pjE hT qD]
  have rr : 0 < r ^ 2 := by positivity
  have rrr : 0 < r ^ 2 * r ^ 2 := by positivity
  have bc : 0 < b * c := mul_pos hb0 hc0
  have bcu : 0 < b * (c * u) := by positivity
  refine PathTwoInteriors.triNeg k (m := 0) (n := 2) (o := 4) (p₁ := 1) (p₂ := 3) (by decide) (by decide) (by decide) (j := 2) (by decide) (by decide) (e₁ := !₂[1, 0, 0]) (e₂ := !₂[0, 1, 0]) (e₃ := !₂[0, 0, 1]) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1) (γ₃ := c * y) (s := c) (t := r) (h := r * (b * x)) (σ := c) (g := g) one_ne_zero one_ne_zero cy.ne' (by rw [v0, one_smul]) ?_ ?_ ?_ (by rw [ip3, ip3]; ring) hc0.le r0.le (by positivity) ?_ !₂[c * t, 1, -t] fC ?_ (Or.inr (by rw [ip3, ip3]; ring)) ?_ ?_ ?_ ?_ ?_
  · rw [v2]; ext i; fin_cases i <;> simp
  · rw [hg]; ext i; fin_cases i <;> simp; exact rc
  · rw [hg, smul_smul, mul_comm, rc, one_smul, v4]
  · refine lt_of_mul_lt_mul_right (?_ : _ * (c * y) < _ * (c * y)) cy.le
    have : c * r * (c * y) = c * (r * (c * y)) := by ring
    rw [this, rc]; have := mul_lt_mul_of_pos_left y1 hc0; linarith
  · refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply one_ne_zero (α := ℝ); linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; have : 0 < (1 + c * c) * t := by positivity
      linarith
  · rw [v1]; refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply hb0.ne'; linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; linarith
  · rw [v3]; refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply hb0.ne'; linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; linarith
  · have q1 : 0 < b * (T - δ * x) := mul_pos hb0 p1
    have q2 : 0 < δ * (c * y) := by positivity
    have q3 : 0 < c * (T - δ) := mul_pos hc0 p3
    rw [B']; refine ⟨?_, ?_, ?_⟩ <;> rw [real_inner_smul_left, ip3]
    · intro h; rcases mul_eq_zero.1 h with h | h
      · exact rr.ne' h
      · apply q1.ne'; linarith
    · rw [real_inner_smul_left, ip3]; have := mul_pos rrr (mul_pos q1 q2); linarith
    · rw [real_inner_smul_left, real_inner_smul_left, ip3, ip3]; have := mul_pos rrr (mul_pos q1 q2); have := mul_pos rrr (mul_pos q1 q3); linarith
  · have q1 : 0 < b * (T - ε * x) := mul_pos hb0 p2
    have q2 : 0 < c * (u * T + ε * y) := mul_pos hc0 key
    have q3 : 0 < c * (T - ε) := mul_pos hc0 p4
    rw [D']; refine ⟨?_, ?_, ?_⟩ <;> rw [real_inner_smul_left, ip3]
    · intro h; rcases mul_eq_zero.1 h with h | h
      · exact rr.ne' h
      · apply q1.ne'; linarith
    · rw [real_inner_smul_left, ip3]; have := mul_pos rrr (mul_pos q1 q2); linarith
    · rw [real_inner_smul_left, real_inner_smul_left, ip3, ip3]; have := mul_pos rrr (mul_pos q1 q2); have := mul_pos rrr (mul_pos q1 q3); linarith
  · rw [B', D', v3, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ip3, ip3, ip3]
    have q1 : 0 < b * (T - δ * x) := mul_pos hb0 p1
    have q2 : 0 < b * (T - ε * x) := mul_pos hb0 p2
    have q3 : 0 < T * (1 + B) - δ * ε := by rw [hT', hδ, hε]; linarith
    have e : (T * 1 - δ) * 1 + (T * b - δ * (b * x)) * b + (T * 0 - δ * (c * y)) * (c * -u) = T * (1 + B) - δ * ε := by
      linear_combination (-T) * hb + δ * qD
    rw [e]
    have := mul_pos (mul_pos rrr rr) (mul_pos (mul_pos q1 q2) q3); linarith

/-- **Type 4 has `V > 0`.** -/
theorem Sf.neg {B K u l n : ℝ} (h : Sf B K (-u) l n) (u0 : 0 < u) (n0 : n ≠ 0) : False := by
  obtain ⟨K0, l0, hB, BK, -, s0, h0⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  rcases lt_or_gt_of_ne n0 with n1 | n1
  · rcases lt_or_ge 0 (1 + (1 + K) * l * n) with y | y
    · exact h.neg_one u0 n1 y
    · rcases lt_or_gt_of_ne s0 with s | s
      · exact h.neg_three u0 n1 s
      · exact h.neg_two u0 n1 y s
  · rcases lt_or_ge ((1 + u) * n) 1 with x | x
    · exact h.neg_four u0 n1 x
    · rcases lt_or_ge ((1 + u) * n) (1 + K * (1 + (1 + K) * l * n) ^ 2) with F | F
      · exact h.neg_eight u0 x F
      have ln := mul_pos l0 n1
      have y0 : 0 < (1 + K) * l * n := by positivity
      have y2 : 0 < K * (1 + (1 + K) * l * n) ^ 2 := by positivity
      rcases lt_or_gt_of_ne h0 with c | c
      · exact h.neg_seven u0 (by linarith) (by linarith) (h.neg_six u0 x (by linarith))
      · -- `y > 1 + b² x`, so `c² y² > 2 b² c² x`
        have e : 1 + (1 + K) * l * n = 1 + B * ((1 + u) * n) + l * n * (1 + K * -u) := by rw [hB]; ring
        have f := mul_pos ln c
        have x0 : 0 < (1 + u) * n := by linarith
        have g : (1 + B * ((1 + u) * n)) ^ 2 ≤ (1 + (1 + K) * l * n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        have i := mul_le_mul_of_nonneg_left g K0.le
        have j := mul_le_mul_of_nonneg_right BK x0.le
        have p : 0 < K * (1 + (B * ((1 + u) * n)) ^ 2) := by positivity
        linarith

end ThirdWitness
