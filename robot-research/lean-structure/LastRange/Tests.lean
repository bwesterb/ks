import SixForOneMiss.Main

/-! # Type 4, the last range: the three interval tests of 064zzk and of 064zk section 7

`n = -m`, `X = -x = L m`, `y = 1 - J l m`.  All three are 064zu. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior ThirdWitness

namespace LastRange

/-- The coordinates with `X = -x > 0` and the first axis parameter `t`; `r1` is `J B X = K L (1 - y)`. -/
structure Pos (b c V X y t : ℝ) {V' : Type} (v : V' → E) (F : Finset (Finset V')) (t₀ : Finset V') (z : Fin 5 → V') (ax : Fin 3 → V') : Prop where
  k : Five v F t₀ single z ax
  b0 : 0 < b
  c0 : 0 < c
  t0 : 0 < t
  tt : b * c * t = 1 + t ^ 2
  v0 : v (z 0) = !₂[1, 0, 0]
  v1 : v (z 1) = !₂[1, b, 0]
  v2 : v (z 2) = !₂[1, 0, c]
  v3 : v (z 3) = !₂[1, b, c * V]
  v4 : v (z 4) = !₂[1, -(b * X), c * y]
  fA : ∃ κ : ℝ, κ ≠ 0 ∧ v (ax 0) = κ • !₂[0, t, 1]
  fB : ∃ κ : ℝ, κ ≠ 0 ∧ v (ax 1) = κ • !₂[b, -1, t]
  V0 : 0 < V
  V1 : V < 1
  X0 : 0 < X
  y0 : 0 < y
  y1 : y < 1
  r1 : (1 + c ^ 2) * b ^ 2 * X = c ^ 2 * (1 - V) * (1 - y)

variable {b c V X y t : ℝ} {V' : Type} {v : V' → E} {F : Finset (Finset V')} {t₀ : Finset V'} {z : Fin 5 → V'} {ax : Fin 3 → V'}

set_option maxHeartbeats 1000000 in
/-- **Drop `B, D, C`, prescribe the axis of `B`** (064zzk, section 2, first part). -/
theorem Pos.bdc (p : Pos b c V X y t v F t₀ z ax) (δ0 : 0 ≤ 1 - b ^ 2 * X) (i1 : (1 + b ^ 2) * y * (1 + b ^ 2 + c ^ 2 * V) < b ^ 2 * (1 + b ^ 2 + c ^ 2 * V ^ 2) * (1 + X)) (i2 : t * (1 + b ^ 2 + c ^ 2 * V) < (1 + b ^ 2 + c ^ 2 * V ^ 2) * (b * c)) : False := by
  obtain ⟨k, b0, c0, t0, tt, v0, v1, v2, v3, v4, fA, fB, V0, V1, X0, y0, y1, r1⟩ := p
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = H + c ^ 2 * V ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = H + c ^ 2 * V := ⟨_, rfl⟩
  rw [← hH, ← hQ, ← hN] at i1 i2
  have bb : 0 < b ^ 2 := by positivity
  have cc : 0 < c ^ 2 := by positivity
  have H0 : 0 < H := by rw [hH]; positivity
  have N0 : 0 < N := by rw [hN]; positivity
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have bc : 0 < b * c := mul_pos b0 c0
  have L0 : 0 < 1 - V := by linarith
  have Y0 : 0 < 1 - y := by linarith
  have HV : 0 < H - V := by rw [hH]; linarith
  have NQ : N ≤ Q := by rw [hN, hQ]; have := mul_pos cc (mul_pos V0 L0); linarith
  have J0 : 0 < 1 + c ^ 2 := by positivity
  obtain ⟨ρ, h1, h2, h3, ρ0⟩ : ∃ ρ, c * y / (b * (1 + X)) ≤ ρ ∧ t / H ≤ ρ ∧ ρ * (H * Q) < N * (b * c) ∧ 0 < ρ := by
    refine ⟨max (c * y / (b * (1 + X))) (t / H), le_max_left _ _, le_max_right _ _, ?_, lt_of_lt_of_le (by positivity) (le_max_right _ _)⟩
    rcases max_choice (c * y / (b * (1 + X))) (t / H) with e | e <;> rw [e]
    · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have := mul_lt_mul_of_pos_left i1 c0; linarith
    · rw [show t / H * (H * Q) = t * Q by field_simp]; exact i2
  have e2b : b * (1 + X) * (c * y / (b * (1 + X))) = c * y := by field_simp
  obtain ⟨g, hg⟩ : ∃ g : E, g = (1 / c) • !₂[1, 0, c] := ⟨_, rfl⟩
  have A' : pj g (v (z 0)) = ((1 / c) ^ 2) • !₂[(1 + c ^ 2) * 1 - 1, (1 + c ^ 2) * 0 - 1 * 0, (1 + c ^ 2) * 0 - 1 * c] := by
    rw [hg, UnequalIntervals.pjs, v0, pjE (T := 1 + c ^ 2) (q := 1) (by ring) (by ring)]
  have E' : pj g (v (z 4)) = ((1 / c) ^ 2) • !₂[(1 + c ^ 2) * 1 - (1 + c ^ 2 * y), (1 + c ^ 2) * -(b * X) - (1 + c ^ 2 * y) * 0, (1 + c ^ 2) * (c * y) - (1 + c ^ 2 * y) * c] := by
    rw [hg, UnequalIntervals.pjs, v4, pjE (T := 1 + c ^ 2) (q := 1 + c ^ 2 * y) (by ring) (by ring)]
  have rr : 0 < (1 / c) ^ 2 := by positivity
  have n1 : ⟪(!₂[1, b, 0] : E), !₂[1, b, 0]⟫_ℝ = H := by rw [ip3, hH]; ring
  have n2 : ⟪(!₂[b, -1, 0] : E), !₂[b, -1, 0]⟫_ℝ = H := by rw [ip3, hH]; ring
  have n3 : ⟪(!₂[0, 0, 1] : E), !₂[0, 0, 1]⟫_ℝ = 1 := by rw [ip3]; ring
  have W : 1 + c * V * (c * V / H) = N / H := by rw [hN]; field_simp
  have β2 : 0 < b * (c ^ 2 * (1 - y) + (1 + c ^ 2) * X) := by positivity
  refine PathTwoInteriors.tri k (m := 1) (n := 3) (o := 2) (p₁ := 0) (p₂ := 4) (by decide) (by decide) (by decide) (j := 1) (by decide) (by decide) (e₁ := !₂[1, b, 0]) (e₂ := !₂[b, -1, 0]) (e₃ := !₂[0, 0, 1]) (nz (Or.inl one_ne_zero)) (nz (Or.inl b0.ne')) (nz (Or.inr (Or.inr one_ne_zero)))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1) (γ₃ := c) (s := c * V) (t := 1 / (c * H)) (h := b / (c * H)) (σ := c * V / H) (a := 1 / (b * c)) (b := Q / (H * (b * c))) (c := ρ) (d := ρ) (g := g) one_ne_zero one_ne_zero c0.ne' (by rw [v1, one_smul]) ?_ ?_ ?_ (by rw [n1, n3]; field_simp) (by positivity) (by positivity) (by positivity) ?_ (by positivity) ρ0.le ρ0.le ?_ ?_ ?_ ?_ ?_ !₂[b, -1, t] fB ?_ (Or.inl ⟨by rw [ip3]; ring, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · rw [v3, smv, PairTypes.add3, smv]; refine PairTypes.v3 ?_ ?_ ?_ <;> ring
  · rw [hg, smv, smv, smv, PairTypes.add3, PairTypes.add3]; refine PairTypes.v3 ?_ ?_ ?_ <;> field_simp
    · rw [hH]; ring
    · ring
    · ring
  · rw [hg, smul_smul, mul_one_div_cancel c0.ne', one_smul, v2]
  · rw [show c * V * (1 / (c * H)) = V / H by field_simp, div_lt_one H0]; linarith
  · rw [W, show 1 - c * V * (1 / (c * H)) = (H - V) / H by field_simp, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : b ^ 2 * N ≤ Q * (H - V) := by
      have a := mul_le_mul_of_nonneg_left NQ bb.le; have a2 := mul_pos Q0 L0
      have : H - V = b ^ 2 + (1 - V) := by rw [hH]; ring
      rw [this]; linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ c * H * H); linarith
  · rw [n2, n3, show 1 / (b * c) * ρ * H = ρ * H / (b * c) by ring, div_lt_one bc]
    refine lt_of_mul_lt_mul_right (?_ : _ * Q < _ * Q) Q0.le
    have := mul_le_mul_of_nonneg_right NQ bc.le; linarith
  · rw [n2, n3, W, mul_one, show 1 / (b * c) * ρ * H = ρ * H / (b * c) by ring, div_lt_div_iff₀ bc H0]
    have : H ≤ Q := by rw [hQ]; have := mul_pos cc V0; linarith
    have := mul_le_mul_of_nonneg_left this (mul_pos ρ0 H0).le; linarith
  · rw [n2, n3, W, mul_one, show Q / (H * (b * c)) * ρ * H = ρ * Q / (b * c) by field_simp, div_lt_div_iff₀ bc H0]; linarith
  · rw [n2, n3, W, mul_one, show Q / (H * (b * c)) * ρ * H = ρ * Q / (b * c) by field_simp, div_lt_div_iff₀ bc H0]; linarith
  · rw [ip3]; have : 0 < b * b := by positivity
    intro h; linarith
  · rw [ip3, ip3]; have : 0 < t * (b * b + 1) := by positivity
    have : 0 < 1 / (b * c) * (b * b + -1 * -1 + t * 0) ^ 2 := by
      have : b * b + -1 * -1 + t * 0 = H := by rw [hH]; ring
      rw [this]; positivity
    linarith
  · rw [ip3, ip3]
    have e : b * b + -1 * -1 + t * 0 = H := by rw [hH]; ring
    rw [e, show b * 0 + -1 * 0 + t * 1 = t by ring]
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ H ^ 2)
    have e : t / H * H ^ 2 = t * H := by field_simp
    linarith
  · rw [v0]
    refine PathTwoInteriors.mkIn (κ := 1) (α := 1) (β := b) (γ := 0) one_ne_zero b0 (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) ?_ (by positivity) ?_ ?_
    · have : 0 < 1 / (b * c) * b := by positivity
      linarith
    · have e : -(Q / (H * (b * c))) * b = -(Q / (H * c)) := by field_simp
      rw [e, zero_sub, mul_one, neg_le_neg_iff, div_le_div_iff₀ H0 (by positivity)]
      have : c * V * (H * c) = H * (c ^ 2 * V) := by ring
      rw [this, hQ]; have := mul_pos H0 H0; linarith
    · have : 0 < c * V / H * 1 := by positivity
      have := mul_pos ρ0 b0; linarith
  · rw [v4]
    have β0 : 0 < b * (1 + X) := by positivity
    have l : c * y ≤ ρ * (b * (1 + X)) := by rw [div_le_iff₀ β0] at h1; exact h1
    refine PathTwoInteriors.mkIn (κ := 1) (α := 1 - b ^ 2 * X) (β := b * (1 + X)) (γ := c * y) one_ne_zero β0 (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) ?_ l ?_ ?_
    · have : 0 < 1 / (b * c) * (b * (1 + X)) := by positivity
      have := mul_pos c0 y0; linarith
    · have e : -(Q / (H * (b * c))) * (b * (1 + X)) = -(Q * (1 + X) / (H * c)) := by field_simp
      have e3 : c * V / H * (1 - b ^ 2 * X) ≤ Q * (1 + X) / (H * c) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ H0 (by positivity)]
        have a1 : c ^ 2 * V * (1 - b ^ 2 * X) ≤ Q * (1 + X) := by
          have : 0 < c ^ 2 * V * (b ^ 2 * X) := by positivity
          have : 0 < Q * X := by positivity
          linarith
        have := mul_le_mul_of_nonneg_right a1 H0.le; linarith
      rw [e]; have := mul_pos c0 y0; linarith
    · have : 0 ≤ c * V / H * (1 - b ^ 2 * X) := by positivity
      linarith
  · rw [A']
    have β0 : 0 < c ^ 2 * b := by positivity
    refine PathTwoInteriors.mkIn (κ := (1 / c) ^ 2) (α := c ^ 2) (β := c ^ 2 * b) (γ := -c) rr.ne' β0 (by rw [real_inner_smul_left, ip3]; ring) (by rw [real_inner_smul_left, ip3]; ring) (by rw [real_inner_smul_left, ip3]; ring) ?_ ?_ ?_ ?_
    · apply le_of_eq; field_simp
    · have := mul_pos ρ0 β0; linarith
    · apply le_of_eq; rw [hQ]; field_simp; ring
    · have := mul_pos ρ0 β0; have : 0 < c * V / H * c ^ 2 := by positivity
      linarith
  · rw [E']
    have a1 : c ^ 2 * (1 - y) - (1 + c ^ 2) * b ^ 2 * X = c ^ 2 * V * (1 - y) := by rw [r1]; ring
    have SS : b ^ 2 * (c ^ 2 * (1 - y) + (1 + c ^ 2) * X) = c ^ 2 * (1 - y) * (H - V) := by rw [hH]; linear_combination r1
    have a2 : -(c * (1 - y)) - c * V / H * (c ^ 2 * V * (1 - y)) = -(c * (1 - y) * N / H) := by rw [hN]; field_simp; ring
    refine PathTwoInteriors.mkIn (κ := (1 / c) ^ 2) (α := c ^ 2 * V * (1 - y)) (β := b * (c ^ 2 * (1 - y) + (1 + c ^ 2) * X)) (γ := -(c * (1 - y))) rr.ne' β2 (by rw [real_inner_smul_left, ip3, ← a1]; ring) (by rw [real_inner_smul_left, ip3]; ring) (by rw [real_inner_smul_left, ip3]; ring) ?_ ?_ ?_ ?_
    · have e : 1 / (b * c) * (b * (c ^ 2 * (1 - y) + (1 + c ^ 2) * X)) = c * (1 - y) + (1 + c ^ 2) * X / c := by field_simp
      rw [neg_mul, e]; have : 0 < (1 + c ^ 2) * X / c := by positivity
      linarith
    · have := mul_pos ρ0 β2; have := mul_pos c0 Y0; linarith
    · rw [a2, neg_mul, neg_le_neg_iff]
      have e : Q / (H * (b * c)) * (b * (c ^ 2 * (1 - y) + (1 + c ^ 2) * X)) = Q * (c ^ 2 * (1 - y) + (1 + c ^ 2) * X) / (H * c) := by field_simp
      rw [e, div_le_div_iff₀ H0 (by positivity)]
      have a3 := mul_le_mul_of_nonneg_right NQ (by positivity : 0 ≤ c ^ 2 * (1 - y) * H)
      have a4 : 0 < Q * ((1 + c ^ 2) * X) * H := by positivity
      linarith
    · rw [a2]; have : 0 < c * (1 - y) * N / H := by positivity
      have := mul_pos ρ0 β2; linarith
  · rw [A', E', v4, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ip3, ip3, ip3]
    have e1 : ((1 + c ^ 2) * 1 - 1) * b + ((1 + c ^ 2) * 0 - 1 * 0) * -1 + ((1 + c ^ 2) * 0 - 1 * c) * 0 = c ^ 2 * b := by ring
    have e2 : ((1 + c ^ 2) * 1 - (1 + c ^ 2 * y)) * b + ((1 + c ^ 2) * -(b * X) - (1 + c ^ 2 * y) * 0) * -1 + ((1 + c ^ 2) * (c * y) - (1 + c ^ 2 * y) * c) * 0 = b * (c ^ 2 * (1 - y) + (1 + c ^ 2) * X) := by ring
    have e3 : ((1 + c ^ 2) * 1 - 1) * 1 + ((1 + c ^ 2) * 0 - 1 * 0) * -(b * X) + ((1 + c ^ 2) * 0 - 1 * c) * (c * y) = c ^ 2 * (1 - y) := by ring
    rw [e1, e2, e3]; positivity

end LastRange
