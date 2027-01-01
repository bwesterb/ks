import ThirdWitness.LargeLast

/-! # Type 4 with `0 < V < 1` (064zk, section 5): `x > 0`, `σ < 0`, and `y ≤ 0`

The text treats `y ≤ 0` with the tests B, D and C, D, a bounded estimate and three sectors at `A, C, E` (section 6).
Here one interval test 064zu, dropping `C, D, B` with the axis of `C`, settles all of it. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior

namespace ThirdWitness

/-- **Test C, E with entries of one sign**: `x > 0` or `σ < 0`. -/
theorem Sf.mid_ce {B K V l n : ℝ} (h : Sf B K V l n) (V0 : 0 < V) (V1 : V < 1) (n0 : n ≠ 0) (c : 0 < n ∨ 1 + B * n < 0) : False := by
  obtain ⟨K0, l0, hB, BK, -, s1, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have L0 : 0 < 1 - V := by linarith
  have J0 : 0 < 1 + K := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + B * n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + K) * (1 + (1 + K) * l * n) + (1 - V) ^ 2 * n := ⟨_, rfl⟩
  have e1 : q - (1 - V) * ((1 + K) * s) = (1 + K) * V * (1 + B * n) + n * ((1 + K) * l + (1 - V) ^ 2) := by rw [hq, hs, hB]; ring
  have e2 : q = (1 + K) * (1 + B * n) + n * ((1 + K) * l + (1 - V) ^ 2) := by rw [hq, hB]; ring
  have G0 : 0 < (1 + K) * l + (1 - V) ^ 2 := by positivity
  have JV := mul_pos J0 V0
  have h0 : 0 < 1 + K * V := by positivity
  have sg : 0 < s * q ∧ 0 < s * (q - (1 - V) * ((1 + K) * s)) ∧ 0 < s * n := by
    rw [e1]
    rcases c with c | c
    · have s0 : 0 < s := by rw [hs]; positivity
      refine ⟨mul_pos s0 (by rw [e2]; positivity), mul_pos s0 (by positivity), mul_pos s0 c⟩
    · have n1 : n < 0 := by by_contra d; push Not at d; have := mul_nonneg B0.le d; linarith
      have s0 : s < 0 := by rw [hs]; exact c
      have a := mul_neg_of_neg_of_pos n1 G0
      refine ⟨mul_pos_of_neg_of_neg s0 ?_, mul_pos_of_neg_of_neg s0 ?_, mul_pos_of_neg_of_neg s0 n1⟩
      · rw [e2]; have := mul_neg_of_pos_of_neg J0 c; linarith
      · have := mul_neg_of_pos_of_neg JV c; linarith
  obtain ⟨g1, g2, g3⟩ := sg
  have g4 : 0 < s * (n * (1 + K * V)) := by rw [← mul_assoc]; exact mul_pos g3 h0
  have P0 : 0 < (1 + K) * l + (1 - V) := by positivity
  have s2 : 0 < s ^ 2 := by have : s ≠ 0 := by rw [hs]; exact s1
                            positivity
  have g5 : 0 < (1 + K) * s ^ 2 := by positivity
  have T0 : 0 < 1 + B * ((1 - V) * n) ^ 2 + K * (1 + (1 + K) * l * n) ^ 2 := by positivity
  obtain ⟨b, c', hb, hc, h⟩ := h
  subst hb hc
  obtain ⟨l₁, h1, h2⟩ : ∃ l₁, 1 ≤ l₁ * (1 - V) ∧ V ≤ l₁ * ((1 + c' ^ 2) * l + (1 - V)) := by
    refine ⟨1 / (1 - V) + V / ((1 + c' ^ 2) * l + (1 - V)), ?_, ?_⟩
    · rw [add_mul, one_div_mul_cancel L0.ne']; have : 0 < V / ((1 + c' ^ 2) * l + (1 - V)) * (1 - V) := by positivity
      linarith
    · rw [add_mul, div_mul_cancel₀ _ P0.ne']; have : 0 < 1 / (1 - V) * ((1 + c' ^ 2) * l + (1 - V)) := by positivity
      linarith
  have l10 : 0 < l₁ := pos_of_mul_pos_left (by linarith) L0.le
  obtain ⟨l₂, h3, h4, h5, h6⟩ : ∃ l₂, s * q ≤ l₂ * (1 - V) ∧ s * (q - (1 - V) * ((1 + c' ^ 2) * s)) ≤ l₂ * ((1 + c' ^ 2) * l + (1 - V)) ∧ s * (n * (1 + c' ^ 2 * V)) ≤ l₂ ∧ (1 + c' ^ 2) * s ^ 2 ≤ l₂ * (1 - V) := by
    have a1 : 0 < s * q / (1 - V) := by positivity
    have a2 : 0 < s * (q - (1 - V) * ((1 + c' ^ 2) * s)) / ((1 + c' ^ 2) * l + (1 - V)) := by positivity
    have a3 : 0 < (1 + c' ^ 2) * s ^ 2 / (1 - V) := by positivity
    refine ⟨s * q / (1 - V) + s * (q - (1 - V) * ((1 + c' ^ 2) * s)) / ((1 + c' ^ 2) * l + (1 - V)) + s * (n * (1 + c' ^ 2 * V)) + (1 + c' ^ 2) * s ^ 2 / (1 - V), ?_, ?_, ?_, ?_⟩
    · rw [← div_le_iff₀ L0]; linarith
    · rw [← div_le_iff₀ P0]; linarith
    · linarith
    · rw [← div_le_iff₀ L0]; linarith
  exact h.ce V1 n0 s q hs (by rintro rfl; norm_num at s2) hq l₁ 0 l₂ 0 l10.le (by linarith) h1 le_rfl (by rw [neg_zero, zero_mul]; exact V0.le) h2 (by rw [neg_zero, zero_mul]; exact g1.le) h3 (by rw [neg_zero, zero_mul]; exact g2.le) h4 (by rw [neg_zero]; exact g4.le) h5 h6
    (by rw [neg_zero, zero_mul]; positivity) le_rfl (by rw [zero_mul, zero_mul]; exact one_pos) (by rw [zero_mul, zero_mul]; exact mul_pos s2 T0) (by rw [zero_mul, zero_mul]; exact T0) (by rw [zero_mul, zero_mul]; exact T0)

set_option maxHeartbeats 1600000 in
/-- **Drop `C, D, B`, prescribe the axis of `C`**, for `0 < V < 1`, `n = -m < 0`; `S = b² + L`, `W = J l + L`, `G = J l + L²`. -/
theorem Sf.cdb {B K V l m L J H h' S W G N s δ D y δ' : ℝ} (h : Sf B K V l (-m)) (V0 : 0 < V) (V1 : V < 1) (m0 : 0 < m) (hL : L = 1 - V) (hJ : J = 1 + K) (hH : H = 1 + B) (hh : h' = 1 + K * V) (hS : S = B + L) (hW : W = J * l + L) (hG : G = J * l + L ^ 2)
    (hN : N = H + K * V ^ 2) (hs : s = 1 - B * m) (hδ : δ = 1 - B * (L * m)) (hy : y = 1 - J * l * m) (hD : D = S * (1 + L * m) - H * y) (D0 : 0 < D) (s0 : 0 ≤ s) (δ0 : 0 ≤ δ)
    (i2 : δ * W * S ≤ h' * l * D) (ii : s * S ≤ N * l * m) (iii : (δ * V * S + G * H * s) * S ≤ N * l * D) (d0 : 0 ≤ δ') (d1 : L * V - l ≤ δ') (d2 : δ' < S) (d3 : δ' * h' ^ 2 < J * N * S) : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have L0 : 0 < L := by linarith
  have J0 : 0 < J := by rw [hJ]; linarith
  have H0 : 0 < H := by rw [hH]; linarith
  have h0 : 0 < h' := by rw [hh]; positivity
  have S0 : 0 < S := by rw [hS]; positivity
  have W0 : 0 < W := by rw [hW]; positivity
  have G0 : 0 < G := by rw [hG]; positivity
  have N0 : 0 < N := by rw [hN]; positivity
  have j1 : h' ^ 2 + K * G = J * N := by rw [hh, hG, hN, hH, hJ, hL, hB]; ring
  have j2 : h' * W - G = V * J * S := by rw [hh, hW, hG, hJ, hS, hL, hB]; ring
  have j3 : L * h' - G = J * (L * V - l) := by rw [hh, hG, hJ, hL]; ring
  have j4 : J - K * L = h' := by rw [hJ, hL, hh]; ring
  have JB : J * B = K * (J * l) := by rw [hB]; ring
  obtain ⟨b, c, hb, hc, hBl, hb0, hc0, Y, v, F, t₀, q, ax, k, v0, v1, v2, v3, v4⟩ := h
  rw [← hc, show 1 + (1 + K) * l * -m = y by rw [hy, hJ]; ring, ← hL, show L * -m = -(L * m) by ring] at v4
  obtain ⟨t, t0, tt, -, -, fC⟩ := axes k hb0 hc0 v0 v1 v2
  have bc : 0 < b * c := mul_pos hb0 hc0
  -- the frame
  have n1 : ⟪(!₂[1, 0, c] : E), !₂[1, 0, c]⟫_ℝ = J := by rw [ip3, hJ, hc]; ring
  have n2 : ⟪(!₂[b * c, -(c * L), -b] : E), !₂[b * c, -(c * L), -b]⟫_ℝ = K * G := by
    rw [ip3]; have : b * c * (b * c) + -(c * L) * -(c * L) + -b * -b = b ^ 2 * c ^ 2 + c ^ 2 * L ^ 2 + b ^ 2 := by ring
    rw [this, ← hb, ← hc, hG]; rw [hJ] at JB ⊢; linear_combination JB
  have n3 : ⟪(!₂[K * L, J * b, -(c * L)] : E), !₂[K * L, J * b, -(c * L)]⟫_ℝ = J * (K * G) := by
    rw [ip3]; have : K * L * (K * L) + J * b * (J * b) + -(c * L) * -(c * L) = K ^ 2 * L ^ 2 + J ^ 2 * b ^ 2 + c ^ 2 * L ^ 2 := by ring
    rw [this, ← hb, ← hc, hG]; rw [hJ] at JB ⊢; linear_combination (1 + K) * JB
  have KG := mul_pos K0 G0
  have σe : 1 + 1 / h' * (K * G / h') = J * N / h' ^ 2 := by rw [← j1]; field_simp
  obtain ⟨g, hg⟩ : ∃ g : E, g = (J * G / W) • !₂[1, b, 0] := ⟨_, rfl⟩
  have A' : pj g (v (q 0)) = ((J * G / W) ^ 2) • !₂[H * 1 - 1, H * 0 - 1 * b, H * 0 - 1 * 0] := by
    rw [hg, UnequalIntervals.pjs, v0, pjE (T := H) (q := 1) (by rw [hH, hb]; ring) (by ring)]
  have E' : pj g (v (q 4)) = ((J * G / W) ^ 2) • !₂[H * 1 - δ, H * (b * -(L * m)) - δ * b, H * (c * y) - δ * 0] := by
    rw [hg, UnequalIntervals.pjs, v4, pjE (T := H) (q := δ) (by rw [hH, hb]; ring) (by rw [hδ, hb]; ring)]
  have rr : 0 < (J * G / W) ^ 2 := by positivity
  -- the axis of `C`
  obtain ⟨P, hP⟩ : ∃ P, P = 1 + t ^ 2 := ⟨_, rfl⟩
  have P1 : 1 < P := by rw [hP]; have := pow_pos t0 2; linarith
  have bt : b * c * t = P := by rw [hP]; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = J * P - K * L := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; have := mul_lt_mul_of_pos_left P1 J0; linarith
  obtain ⟨α, hα⟩ : ∃ α, α * r = J * (L * P + B) := ⟨_, div_mul_cancel₀ _ r0.ne'⟩
  have α0 : 0 < α := pos_of_mul_pos_left (by rw [hα]; positivity) r0.le
  have αL : L ≤ α := by
    refine le_of_mul_le_mul_right ?_ r0; rw [hα, hr]; have : 0 < J * B + K * L ^ 2 := by positivity
    linarith
  have αS : α * h' < J * S := by
    refine lt_of_mul_lt_mul_right (?_ : _ * r < _ * r) r0.le
    have e : J * S * r - α * h' * r = J * ((P - 1) * (J * B + K * L ^ 2)) := by
      have : α * h' * r = h' * (α * r) := by ring
      rw [this, hα, hr, hS, ← j4]; ring
    have : 0 < J * ((P - 1) * (J * B + K * L ^ 2)) := mul_pos J0 (mul_pos (by linarith) (by positivity))
    linarith
  obtain ⟨ω, hω⟩ : ∃ ω, ω * b = c := ⟨_, div_mul_cancel₀ _ hb0.ne'⟩
  have ω0 : 0 < ω := pos_of_mul_pos_left (by rw [hω]; exact hc0) hb0.le
  have f2 : ⟪(!₂[c * t, 1, -t] : E), !₂[b * c, -(c * L), -b]⟫_ℝ * c = r := by rw [ip3, hr, hJ, hc]; linear_combination (1 + c ^ 2) * bt
  have f3 : ⟪(!₂[c * t, 1, -t] : E), !₂[K * L, J * b, -(c * L)]⟫_ℝ = ω * α * ⟪(!₂[c * t, 1, -t] : E), !₂[b * c, -(c * L), -b]⟫_ℝ := by
    refine mul_right_cancel₀ hb0.ne' ?_
    have a : ω * α * ⟪(!₂[c * t, 1, -t] : E), !₂[b * c, -(c * L), -b]⟫_ℝ * b = α * (⟪(!₂[c * t, 1, -t] : E), !₂[b * c, -(c * L), -b]⟫_ℝ * c) := by rw [← hω]; ring
    rw [a, f2, hα, ip3, hJ, hb, hc]; linear_combination (L * (1 + c ^ 2)) * bt
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪(!₂[c * t, 1, -t] : E), !₂[b * c, -(c * L), -b]⟫_ℝ := ⟨_, rfl⟩
  rw [← hX] at f2 f3
  have X0 : 0 < X := pos_of_mul_pos_left (by rw [f2]; exact r0) hc0.le
  -- the bounds
  obtain ⟨a, ha⟩ : ∃ a, a = b * h' / (c * S) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = b * (J * N) / (h' * (c * S)) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have b0 : 0 < b' := by rw [hb']; positivity
  have ab : a * (b * c) = B * h' / S := by rw [ha, hb]; field_simp
  have bb : b' * (b * c) = B * (J * N) / (h' * S) := by rw [hb', hb]; field_simp
  have aω : a * ω = h' / S := by rw [ha, ← hω]; field_simp
  have bω : b' * ω = J * N / (h' * S) := by rw [hb', ← hω]; field_simp
  have x0 : 0 < L * m := mul_pos L0 m0
  have hKK : c ^ 2 = K := hc.symm
  have hBB : b ^ 2 = B := hb.symm
  refine PathTwoInteriors.tri k (m := 2) (n := 3) (o := 1) (p₁ := 0) (p₂ := 4) (by decide) (by decide) (by decide) (j := 2) (by decide) (by decide) (e₁ := !₂[1, 0, c]) (e₂ := !₂[b * c, -(c * L), -b]) (e₃ := !₂[K * L, J * b, -(c * L)]) (nz (Or.inl one_ne_zero)) (nz (Or.inl bc.ne')) (nz (Or.inl (by positivity)))
    (by rw [ip3]; ring) (by rw [ip3, hc]; ring) ?_
    (γ₁ := 1) (γ₂ := h' / J) (γ₃ := W / (J * G)) (s := 1 / h') (t := G / W) (h := b * V * J / (c * W)) (σ := K * G / h') (a := a) (b := b') (c := ω * α) (d := ω * (J * δ' / h')) (g := g) one_ne_zero (by positivity) (by positivity) (by rw [v2, one_smul]) ?_ ?_ ?_ (by rw [n1, n3]; field_simp) (by positivity) (by positivity) (by positivity) ?_ a0.le (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ !₂[c * t, 1, -t] fC (by rw [← hX]; exact X0.ne') (Or.inl ⟨by rw [ip3]; ring, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · rw [ip3]
    have : b * c * (K * L) + -(c * L) * (J * b) + -b * -(c * L) = b * c * L * (K - J + 1) := by ring
    rw [this, hJ]; ring
  · rw [v3, smv, PairTypes.add3, smv]; refine PairTypes.v3 ?_ ?_ ?_
    · have : 1 + 1 / h' * (K * L) = J / h' := by rw [← j4]; field_simp; rw [j4]; field_simp; linarith
      rw [this]; field_simp
    · field_simp; ring
    · have : h' = J * V + L := by rw [hh, hJ, hL]; ring
      field_simp; linarith
  · rw [hg, smv, smv, smv, PairTypes.add3, PairTypes.add3]; refine PairTypes.v3 ?_ ?_ ?_
    · have a : W * (J * G / W * 1) = W * (G / W * 1 + b * V * J / (c * W) * (b * c) + K * L) := by
        field_simp; rw [hBB, hG, hW, hJ, hL, hB]; ring
      exact mul_left_cancel₀ W0.ne' a
    · have a : W * (J * G / W * b) = W * (G / W * 0 + b * V * J / (c * W) * -(c * L) + J * b) := by
        field_simp; rw [hG, hW, hL]; ring
      exact mul_left_cancel₀ W0.ne' a
    · have a : c * W * (J * G / W * 0) = c * W * (G / W * c + b * V * J / (c * W) * -b + -(c * L)) := by
        field_simp; rw [hBB, hKK, hG, hW, hJ, hL, hB]; ring
      exact mul_left_cancel₀ (mul_pos hc0 W0).ne' a
  · rw [hg, smul_smul, v1, show W / (J * G) * (J * G / W) = 1 by field_simp, one_smul]
  · rw [div_mul_div_comm, one_mul, div_lt_one (by positivity)]; have := mul_pos (mul_pos V0 J0) S0; linarith
  · have e : 1 - 1 / h' * (G / W) = V * J * S / (h' * W) := by rw [← j2]; field_simp
    rw [σe, e, hb']; apply le_of_eq; field_simp
  · rw [n2, n3]
    have : a * (ω * α) < J := by
      have : a * (ω * α) = α * h' / S := by rw [← mul_assoc, aω]; ring
      rw [this, div_lt_iff₀ S0]; exact αS
    have := mul_lt_mul_of_pos_right this KG; linarith
  · rw [n2, n3, σe]
    have : a * (ω * (J * δ' / h')) < J * N / h' ^ 2 * J := by
      have : a * (ω * (J * δ' / h')) = J * δ' / S := by rw [← mul_assoc, aω]; field_simp
      rw [this, div_mul_eq_mul_div, div_lt_div_iff₀ S0 (by positivity)]; have := mul_lt_mul_of_pos_left d3 J0; linarith
    have := mul_lt_mul_of_pos_right this KG; linarith
  · rw [n2, n3, σe]
    have : b' * (ω * α) < J * N / h' ^ 2 * J := by
      have : b' * (ω * α) = J * N * α / (h' * S) := by rw [← mul_assoc, bω]; ring
      rw [this, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]; have := mul_lt_mul_of_pos_left αS (by positivity : 0 < J * N * h'); linarith
    have := mul_lt_mul_of_pos_right this KG; linarith
  · rw [n2, n3, σe]
    have : b' * (ω * (J * δ' / h')) < J * N / h' ^ 2 * J := by
      have : b' * (ω * (J * δ' / h')) = J * N * (J * δ') / (h' ^ 2 * S) := by rw [← mul_assoc, bω]; field_simp
      rw [this, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]; have := mul_lt_mul_of_pos_left d2 (by positivity : 0 < J * N * J * h' ^ 2); linarith
    have := mul_lt_mul_of_pos_right this KG; linarith
  · rw [← hX, f3]; have : 0 < ω * α * X * X := by positivity
    have : 0 < a * X ^ 2 := by positivity
    linarith
  · rw [← hX, f3]; apply le_of_eq; ring
  · rw [v0]
    refine PathTwoInteriors.mkIn (κ := 1) (α := 1) (β := b * c) (γ := K * L) one_ne_zero bc (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) ?_ ?_ ?_ ?_
    · have : 0 < a * (b * c) := by positivity
      have := mul_pos K0 L0; linarith
    · have : ω * α * (b * c) = K * α := by rw [hc, ← hω]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left αL K0.le
    · have e : K * L - K * G / h' * 1 = K * (J * (L * V - l)) / h' := by rw [← j3]; field_simp
      rw [e, neg_mul, bb, ← neg_div, div_le_div_iff₀ (by positivity) h0]
      have SN : S ≤ N := by rw [hS, hN, hH]; have : 0 < K * V ^ 2 := by positivity
                            linarith
      have a1 := mul_le_mul_of_nonneg_left SN (by positivity : 0 ≤ B * J * h')
      have a2 : 0 < K * J * L * V * h' * S := by positivity
      have a3 : B * J * h' * S = K * J * l * h' * S := by rw [hB]; ring
      linarith
    · have e : K * L - K * G / h' * 1 = K * (J * (L * V - l)) / h' := by rw [← j3]; field_simp
      have e2 : ω * (J * δ' / h') * (b * c) = K * (J * δ') / h' := by rw [hc, ← hω]; ring
      rw [e, e2]; gcongr
  · rw [v4]
    have β0 : 0 < b * c * (G * m) := by positivity
    have Js : 1 + K * y = J * s := by rw [hy, hs, hJ, hB]; ring
    refine PathTwoInteriors.mkIn (κ := 1) (α := J * s) (β := b * c * (G * m)) (γ := 0) one_ne_zero β0 (by rw [ip3, ← Js, hc]; ring) (by rw [ip3, hG, hy]; ring) (by rw [ip3, hy, hc, hJ, hc]; linear_combination (-(L * m * (1 + c ^ 2))) * (hBB.trans hB) + (L * m * l * (1 + c ^ 2)) * hKK) ?_ ?_ ?_ ?_
    · have := mul_pos a0 β0; linarith
    · positivity
    · have e : 0 - K * G / h' * (J * s) = -(K * G * (J * s) / h') := by ring
      have e2 : -b' * (b * c * (G * m)) = -(B * (J * N) * (G * m) / (h' * S)) := by rw [← mul_assoc, neg_mul, bb]; ring
      rw [e, e2, neg_le_neg_iff, div_le_div_iff₀ h0 (by positivity)]
      have := mul_le_mul_of_nonneg_left ii (by positivity : 0 ≤ K * G * J * h')
      have e3 : B * (J * N) * (G * m) * h' = K * G * J * h' * (N * l * m) := by rw [hB]; ring
      rw [e3]; linarith
    · have : 0 ≤ K * G / h' * (J * s) := by positivity
      have : 0 ≤ ω * (J * δ' / h') * (b * c * (G * m)) := by positivity
      linarith
  · rw [A']
    have β0 : 0 < b * c * S := by positivity
    refine PathTwoInteriors.mkIn (κ := (J * G / W) ^ 2) (α := B) (β := b * c * S) (γ := -(B * h')) rr.ne' β0 (by rw [real_inner_smul_left, ip3, hH]; ring) (by rw [real_inner_smul_left, ip3, hH, hS]; ring) (by rw [real_inner_smul_left, ip3, hH, ← j4, hb]; ring) ?_ ?_ ?_ ?_
    · rw [← mul_assoc, neg_mul, ab]; apply le_of_eq; field_simp
    · have : 0 < ω * α * (b * c * S) := by positivity
      have := mul_pos B0 h0; linarith
    · have e : -(B * h') - K * G / h' * B = -(B * (J * N) / h') := by rw [← j1]; field_simp; ring
      rw [e, ← mul_assoc, neg_mul, bb]; apply le_of_eq; field_simp
    · have : 0 < K * G / h' * B := by positivity
      have : 0 ≤ ω * (J * δ' / h') * (b * c * S) := by positivity
      have := mul_pos B0 h0; linarith
  · rw [E']
    have β0 : 0 < b * c * D := by positivity
    have Js : 1 + K * y = J * s := by rw [hy, hs, hJ, hB]; ring
    have y1 : 1 - y = J * l * m := by rw [hy]; ring
    have Q0 : 0 ≤ δ * V * S + G * H * s := by positivity
    have e : -(δ * (K * W)) - K * G / h' * (H * (J * s) - δ) = -(K * (J * (δ * V * S + G * H * s)) / h') := by
      have : K * (J * (δ * V * S + G * H * s)) = K * (δ * (h' * W - G) + J * (G * H * s)) := by rw [j2]; ring
      rw [this]; field_simp; ring
    refine PathTwoInteriors.mkIn (κ := (J * G / W) ^ 2) (α := H * (J * s) - δ) (β := b * c * D) (γ := -(δ * (K * W))) rr.ne' β0 (by rw [real_inner_smul_left, ip3, ← Js, hc]; ring) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [real_inner_smul_left, ip3, hD, hS, hδ, hH, hL]; ring
    · have : (H * 1 - δ) * (K * L) + (H * (b * -(L * m)) - δ * b) * (J * b) + (H * (c * y) - δ * 0) * -(c * L) = -(δ * (K * W)) := by
        have a1 : (H * 1 - δ) * (K * L) + (H * (b * -(L * m)) - δ * b) * (J * b) + (H * (c * y) - δ * 0) * -(c * L) = (H - δ) * (K * L) - (H * (L * m) + δ) * J * b ^ 2 - H * y * L * c ^ 2 := by ring
        rw [a1, hBB, hKK, hW]
        linear_combination (H * K * L) * y1 - (H * L * m + δ) * JB
      rw [real_inner_smul_left, ip3, this]
    · rw [← mul_assoc, neg_mul, ab, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ S0]
      have := mul_le_mul_of_nonneg_left i2 K0.le
      have e3 : B * h' * D = K * (h' * l * D) := by rw [hB]; ring
      rw [e3]; linarith
    · have : 0 < ω * α * (b * c * D) := by positivity
      have : 0 ≤ δ * (K * W) := by positivity
      linarith
    · rw [e, ← mul_assoc, neg_mul, bb, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_div_iff₀ h0 (by positivity)]
      have := mul_le_mul_of_nonneg_left iii (by positivity : 0 ≤ K * J * h')
      have e3 : B * (J * N) * D * h' = K * J * h' * (N * l * D) := by rw [hB]; ring
      rw [e3]; linarith
    · rw [e]; have : 0 ≤ K * (J * (δ * V * S + G * H * s)) / h' := by positivity
      have : 0 ≤ ω * (J * δ' / h') * (b * c * D) := by positivity
      linarith
  · rw [A', E', v4, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ip3, ip3, ip3]
    have e1 : (H * 1 - 1) * (b * c) + (H * 0 - 1 * b) * -(c * L) + (H * 0 - 1 * 0) * -b = b * c * S := by rw [hH, hS]; ring
    have e2 : (H * 1 - δ) * (b * c) + (H * (b * -(L * m)) - δ * b) * -(c * L) + (H * (c * y) - δ * 0) * -b = b * c * D := by rw [hD, hS, hδ, hH, hL]; ring
    have e3 : (H * 1 - 1) * 1 + (H * 0 - 1 * b) * (b * -(L * m)) + (H * 0 - 1 * 0) * (c * y) = B * (1 + L * m) := by rw [hH, hb]; ring
    rw [e1, e2, e3]; positivity

/-- **`0 < V < 1`, `y ≤ 0`.** -/
theorem Sf.mid_low {B K V l n : ℝ} (h : Sf B K V l n) (V0 : 0 < V) (V1 : V < 1) (n0 : n ≠ 0) (y0 : 1 + (1 + K) * l * n ≤ 0) : False := by
  obtain ⟨K0, l0, hB, BK, -, s1, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have J0 : 0 < 1 + K := by linarith
  have L0 : 0 < 1 - V := by linarith
  rcases lt_or_gt_of_ne s1 with s2 | s2
  · exact h.mid_ce V0 V1 n0 (Or.inr s2)
  rcases lt_or_gt_of_ne n0 with n1 | n1
  swap
  · exact h.mid_ce V0 V1 n0 (Or.inl n1)
  obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, by ring⟩
  have m0 : 0 < m := by linarith
  have Jm : 1 ≤ (1 + K) * l * m := by linarith
  have BJ : K ≤ (1 + K) * (B * m) := by rw [hB]; have := mul_le_mul_of_nonneg_left Jm K0.le; linarith
  have KV := mul_pos K0 V0
  have KV2 := mul_pos K0 (pow_pos V0 2)
  obtain ⟨L, hL⟩ : ∃ L, L = 1 - V := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = 1 + K := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + B := ⟨_, rfl⟩
  obtain ⟨h', hh⟩ : ∃ h', h' = 1 + K * V := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = B + L := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = J * l + L := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = J * l + L ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = H + K * V ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - B * m := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - B * (L * m) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - J * l * m := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = S * (1 + L * m) - H * y := ⟨_, rfl⟩
  rw [← hJ] at Jm BJ J0; rw [← hL] at L0
  have H0 : 0 < H := by rw [hH]; linarith
  have h0 : 0 < h' := by rw [hh]; positivity
  have S0 : 0 < S := by rw [hS]; positivity
  have W0 : 0 < W := by rw [hW]; positivity
  have G0 : 0 < G := by rw [hG]; positivity
  have N0 : 0 < N := by rw [hN]; positivity
  have s0 : 0 ≤ s := by rw [hs]; linarith
  have yn : y ≤ 0 := by linarith
  have x0 : 0 < L * m := mul_pos L0 m0
  have δs : s ≤ δ := by rw [hs, hδ, hL]; have := mul_pos (mul_pos B0 V0) m0; linarith
  have δ0 : 0 ≤ δ := by linarith
  have D1 : S * (1 + L * m) ≤ D := by rw [hD]; have := mul_nonneg H0.le (neg_nonneg.2 yn); linarith
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) D1
  have δJ : J * δ ≤ h' := by
    have := mul_le_mul_of_nonneg_left BJ L0.le
    have e : h' = J - K * L := by rw [hh, hJ, hL]; ring
    rw [e, hδ]; linarith
  have sJ : J * s ≤ 1 := by rw [hs]; linarith
  have WJ : W ≤ J * l * (1 + L * m) := by rw [hW]; have := mul_le_mul_of_nonneg_left Jm L0.le; linarith
  have SN : S ≤ N := by rw [hS, hN, hH, hL]; linarith
  have j5 : N * W = h' * V * S + G * H := by rw [hN, hW, hS, hG, hH, hh, hJ, hL, hB]; ring
  have i2 : δ * W * S ≤ h' * l * D := by
    have a1 := mul_le_mul_of_nonneg_left WJ (mul_nonneg δ0 S0.le)
    have a2 := mul_le_mul_of_nonneg_right δJ (by positivity : 0 ≤ l * (1 + L * m) * S)
    have a3 := mul_le_mul_of_nonneg_left D1 (mul_pos h0 l0).le
    linarith
  have ii : s * S ≤ N * l * m := by
    refine le_of_mul_le_mul_left (?_ : J * _ ≤ J * _) J0
    have a1 := mul_le_mul_of_nonneg_right sJ S0.le
    have a2 := mul_le_mul_of_nonneg_left Jm N0.le
    linarith
  have iii : (δ * V * S + G * H * s) * S ≤ N * l * D := by
    refine le_of_mul_le_mul_left (?_ : J * _ ≤ J * _) J0
    have a1 := mul_le_mul_of_nonneg_right δJ (by positivity : 0 ≤ V * S * S)
    have a2 := mul_le_mul_of_nonneg_right sJ (by positivity : 0 ≤ G * H * S)
    have a3 := mul_le_mul_of_nonneg_left WJ (mul_pos N0 S0).le
    have a4 := mul_le_mul_of_nonneg_left D1 (by positivity : 0 ≤ J * (N * l))
    have a5 : S * (N * W) = S * (h' * V * S + G * H) := by rw [j5]
    linarith
  have LV : 0 < L * V := mul_pos L0 V0
  have L1 : L < 1 := by rw [hL]; linarith
  have d2 : L * V < S := by rw [hS]; have := mul_lt_mul_of_pos_left V1 L0; linarith
  have d3 : L * V * h' ^ 2 < J * N * S := by
    have a1 : V * h' ≤ N := by rw [hh, hN, hH]; linarith
    have a2 : h' < J := by rw [hh, hJ]; have := mul_lt_mul_of_pos_left V1 K0; linarith
    have a3 : L < S := by rw [hS]; linarith
    have a4 := mul_le_mul_of_nonneg_left a1 (mul_pos L0 h0).le
    have a5 := mul_lt_mul_of_pos_right a2 (mul_pos L0 N0)
    have a6 := mul_lt_mul_of_pos_left a3 (mul_pos J0 N0)
    linarith
  exact h.cdb V0 V1 m0 hL hJ hH hh hS hW hG hN hs hδ hy hD D0 s0 δ0 i2 ii iii LV.le (by linarith) d2 d3

end ThirdWitness
