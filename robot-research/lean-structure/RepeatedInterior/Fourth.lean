import RepeatedInterior.Third

/-! # Type 13 (064zzd section 2, 064zzd3 section 3): the two other changes of three stars -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace RepeatedInterior

variable {b u a T n s : ℝ}

set_option maxHeartbeats 1600000 in
/-- **Drop C, D, A** with the axis of `C`; `s = -σ`, `0 < σ < u` (in place of 064zzd, section 2, last case). -/
theorem Re.cda {σ : ℝ} (h : Re b u a T n (-σ)) {q V Z U m δ H p : ℝ} (hq : q = 1 - b ^ 2 * (n * T)) (hV : V = 1 + b ^ 2 * n ^ 2) (hZ : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2) (hU : U = u ^ 2 + q) (hm : m = u ^ 2 * V + q ^ 2)
    (hδ : δ = 1 + a ^ 2 - b ^ 2 * (n * a)) (hH : H = u * n * (1 + a ^ 2) + q + u * a) (hp : p = n + T)
    (u0 : 0 < u) (T0 : 0 < T) (n0 : 0 < n) (σ0 : 0 < σ) (σu : σ < u) (q0 : 0 < q) (δ0 : 0 < δ) (H0 : 0 < H) (puZ : p * u < Z * q) : False := by
  obtain ⟨hb, -, ht, hn, -, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -, -, fC⟩ := h
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have V0 : 0 < V := by rw [hV]; positivity
  have V1 : 1 ≤ V := by rw [hV]; have : 0 ≤ b ^ 2 * n ^ 2 := by positivity
                        linarith
  have m0 : 0 < m := by rw [hm]; positivity
  have U0 : 0 < U := by rw [hU]; positivity
  have p0 : 0 < p := by rw [hp]; positivity
  have b2 : 0 < b ^ 2 := by positivity
  have uσ : 0 < u - σ := by linarith
  have pU : p * U = n * Z * q + m * T := by rw [hp, hU, hZ, hm, hV, hq]; ring
  have UZ : U = Z - b ^ 2 * (p * T) := by rw [hU, hZ, hq, hp]; ring
  have Vp : V - q = b ^ 2 * (n * p) := by rw [hV, hq, hp]; ring
  have VZ : V * Z = b ^ 2 * p ^ 2 + m := by rw [hZ, hm, hV, hq, hp]; ring
  have FQ : q * H - u * (p * δ) = m := by rw [hH, hδ, hm, hp, hV, hq]; linear_combination (-(u * (1 + b ^ 2 * n ^ 2))) * ht
  obtain ⟨D, hD⟩ : ∃ D, D = q * (q + u * σ) + u * (u - σ) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = U * (n * (u - σ) + p * σ) := ⟨_, rfl⟩
  have N10 : 0 < N₁ := by rw [hN₁]; positivity
  obtain ⟨N₂, hN₂⟩ : ∃ N₂, N₂ = u * q * (V - 1) + σ * (u ^ 2 * V + q) := ⟨_, rfl⟩
  have N20 : 0 < N₂ := by rw [hN₂]; have := mul_nonneg (mul_pos u0 q0).le (sub_nonneg.2 V1); have : 0 < σ * (u ^ 2 * V + q) := by positivity
                          linarith
  obtain ⟨c, hc⟩ : ∃ c, c = max (p / Z) (p * δ / H) := ⟨_, rfl⟩
  have c1 : p / Z ≤ c := by rw [hc]; exact le_max_left _ _
  have c2 : p * δ / H ≤ c := by rw [hc]; exact le_max_right _ _
  have c0 : 0 < c := (div_pos p0 Z0).trans_le c1
  have cq : c * u < q := by
    rw [hc]; refine max_lt' ?_ ?_
    · rw [div_mul_eq_mul_div, div_lt_iff₀ Z0]; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ H0]; linarith
  obtain ⟨A, hA⟩ : ∃ A, A = max (b ^ 2 * p ^ 2 * u / (Z * q)) (b ^ 2 * p * N₁ / (Z * D)) := ⟨_, rfl⟩
  have A1 : b ^ 2 * p ^ 2 * u / (Z * q) ≤ A := by rw [hA]; exact le_max_left _ _
  have A2 : b ^ 2 * p * N₁ / (Z * D) ≤ A := by rw [hA]; exact le_max_right _ _
  have A0 : 0 < A := (by positivity : 0 < b ^ 2 * p ^ 2 * u / (Z * q)).trans_le A1
  have Ac : A * (c * Z) < b ^ 2 * p ^ 2 := by
    rw [hA]; refine max_lt' ?_ ?_
    · have e : b ^ 2 * p ^ 2 * u / (Z * q) * (c * Z) = b ^ 2 * p ^ 2 * (c * u) / q := by field_simp
      rw [e, div_lt_iff₀ q0]; exact mul_lt_mul_of_pos_left cq (by positivity)
    · have e : b ^ 2 * p * N₁ / (Z * D) * (c * Z) = b ^ 2 * p * (N₁ * c) / D := by field_simp
      rw [e, div_lt_iff₀ D0]
      have i1 : N₁ * q < u * p * D := by
        have e : u * p * D - q * N₁ = (u - σ) * (m * T) := by rw [hD, hN₁]; linear_combination (u - σ) * pU - (u - σ) * p * hU - (p * q * σ) * hU - (u - σ) * (q * n) * UZ + (u - σ) * (p * q) * hq
        have : 0 < (u - σ) * (m * T) := by positivity
        linarith
      have i2 : N₁ * c < p * D := by
        refine lt_of_mul_lt_mul_right (?_ : _ * u < _ * u) u0.le
        have := mul_lt_mul_of_pos_left cq N10; linarith
      have := mul_lt_mul_of_pos_left i2 (by positivity : 0 < b ^ 2 * p); linarith
  obtain ⟨B, hB⟩ : ∃ B, B = max (u * V / q) (N₂ / D) := ⟨_, rfl⟩
  have B1 : u * V / q ≤ B := by rw [hB]; exact le_max_left _ _
  have B2 : N₂ / D ≤ B := by rw [hB]; exact le_max_right _ _
  have B0 : 0 < B := (by positivity : 0 < u * V / q).trans_le B1
  have Bc : B * c < V := by
    rw [hB]; refine max_lt' ?_ ?_
    · rw [div_mul_eq_mul_div, div_lt_iff₀ q0]; have := mul_lt_mul_of_pos_left cq V0; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ D0]
      have i1 : N₂ * q < V * u * D := by
        have e : V * u * D - q * N₂ = (u - σ) * (q ^ 2 + V * u ^ 2) := by rw [hD, hN₂]; ring
        have : 0 < (u - σ) * (q ^ 2 + V * u ^ 2) := by positivity
        linarith
      refine lt_of_mul_lt_mul_right (?_ : _ * u < _ * u) u0.le
      have := mul_lt_mul_of_pos_left cq N20; linarith
  have qV : q < V := by have : 0 < b ^ 2 * (n * p) := (by positivity); linarith
  have uB : u ≤ B := by
    refine le_trans ?_ B1; rw [le_div_iff₀ q0]; have := mul_lt_mul_of_pos_left qV u0; linarith
  have ρu : u - n = b ^ 2 * p := by rw [hp]; linear_combination (-1 : ℝ) * hn
  -- the frame
  have WC : b * T * (b * n * u) + u * q + 1 * -u = 0 := by rw [hq]; ring
  have NC : b * T * U + u * -(b * p * u) + 1 * (b * (Z * n - p)) = 0 := by rw [hU, hZ, hq, hp]; ring
  have NW : b * n * u * U + q * -(b * p * u) + -u * (b * (Z * n - p)) = 0 := by rw [hU, hZ, hq, hp]; ring
  have NN : U * U + -(b * p * u) * -(b * p * u) + b * (Z * n - p) * (b * (Z * n - p)) = Z * m := by rw [hm, hU, hV, hZ, hq, hp]; ring
  have KK : Z * m - m * (b ^ 2 * T ^ 2) - Z * (b ^ 2 * n ^ 2 * u ^ 2) = U ^ 2 := by rw [hm, hU, hZ, hV, hq]; ring
  have WW : b * n * u * (b * n * u) + q * q + -u * -u = m := by rw [hm, hV]; ring
  have CC : b * T * (b * T) + u * u + 1 * 1 = Z := by rw [hZ]; ring
  obtain ⟨l, hl⟩ : ∃ l, l = Z / (b * p) := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have lb : l * (b * p) = Z := by rw [hl]; field_simp
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = m / (b * p) := ⟨_, rfl⟩
  have τb : τ * (b * p) = m := by rw [hτ]; field_simp
  have E2 : ⟪(!₂[l * (b * n * u), l * q, l * -u] : E), !₂[l * (b * n * u), l * q, l * -u]⟫_ℝ = l ^ 2 * m := by rw [ip3, ← WW]; ring
  have E3 : ⟪(!₂[U, -(b * p * u), b * (Z * n - p)] : E), !₂[U, -(b * p * u), b * (Z * n - p)]⟫_ℝ = Z * m := by rw [ip3, NN]
  have E1 : ⟪(!₂[b * T, u, 1] : E), !₂[b * T, u, 1]⟫_ℝ = Z := by rw [ip3, CC]
  -- slopes from the coordinates
  have sl2 : ∀ x1 x2 x3 : ℝ, x1 * U + x2 * -(b * p * u) + x3 * (b * (Z * n - p)) - τ * (x1 * (b * T) + x2 * u + x3 * 1) = l * (x1 * (b * n * q) - x2 * (u * V) - x3 * q) := fun x1 x2 x3 => by
    refine mul_right_cancel₀ (mul_pos hb p0).ne' ?_
    have e1 : (x1 * U + x2 * -(b * p * u) + x3 * (b * (Z * n - p)) - τ * (x1 * (b * T) + x2 * u + x3 * 1)) * (b * p) = (x1 * U + x2 * -(b * p * u) + x3 * (b * (Z * n - p))) * (b * p) - (τ * (b * p)) * (x1 * (b * T) + x2 * u + x3 * 1) := by ring
    have e2 : l * (x1 * (b * n * q) - x2 * (u * V) - x3 * q) * (b * p) = (l * (b * p)) * (x1 * (b * n * q) - x2 * (u * V) - x3 * q) := by ring
    rw [e1, e2, τb, lb, hm, hU, hZ, hV, hq, hp]; ring
  have two : ∀ p : Fin 5, p ≠ 2 → p ≠ 3 → p ≠ 0 → p = 1 ∨ p = 4 := by decide
  obtain ⟨g, hg⟩ : ∃ g : E, g = (Z * m / U) • !₂[1, 0, 0] := ⟨_, rfl⟩
  have r0 : 0 < (Z * m / U) ^ 2 := by positivity
  have pB : pj g (y (q' 1)) = ((Z * m / U) ^ 2) • !₂[0, b, 0] := by
    rw [hg, UnequalIntervals.pjs, y1, pj3]; congr 1; exact v3 (by ring) (by ring) (by ring)
  have pE : pj g (y (q' 4)) = ((Z * m / U) ^ 2) • !₂[0, -(q + u * σ), u - σ] := by
    rw [hg, UnequalIntervals.pjs, y4, pj3, ← hq]; congr 1; exact v3 (by ring) (by ring) (by ring)
  have inn : ∀ p', p' ≠ 2 → p' ≠ 3 → p' ≠ 0 → UnequalIntervals.InF !₂[b * T, u, 1] !₂[l * (b * n * u), l * q, l * -u] !₂[U, -(b * p * u), b * (Z * n - p)] τ A B c 0 (y (q' p')) ∧ UnequalIntervals.InF !₂[b * T, u, 1] !₂[l * (b * n * u), l * q, l * -u] !₂[U, -(b * p * u), b * (Z * n - p)] τ A B c 0 (pj g (y (q' p'))) := fun p' h1 h2 h3 => by
    have J0 : 0 < u * n + q := by positivity
    rcases two p' h1 h2 h3 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y1]
        refine inF' (l * b) (u * n + q) (p / Z * (u * n + q)) ((b * T + b * u) / (l * b)) (p / Z) (-(u - n)) (by positivity) J0.ne' (by rw [ip3]; ring) ?_ (by rw [ip3]; field_simp; ring) rfl ?_ (by have := div_pos p0 Z0; linarith) c1 (by linarith) (by linarith [mul_pos b2 p0])
        · have e : l * b * (p / Z * (u * n + q)) = u * n + q := by
            have : l * b * (p / Z * (u * n + q)) = l * (b * p) / Z * (u * n + q) := by ring
            rw [this, lb, div_self Z0.ne', one_mul]
          rw [ip3, e, hU, hq, hp]; linear_combination (-u) * hn
        · refine mul_left_cancel₀ (by positivity : l * b ≠ 0) ?_
          have e : l * b * (p / Z * (u * n + q)) = u * n + q := by
            have : l * b * (p / Z * (u * n + q)) = l * (b * p) / Z * (u * n + q) := by ring
            rw [this, lb, div_self Z0.ne', one_mul]
          have e1 := sl2 1 b 0
          have e2 : l * b * (τ * ((b * T + b * u) / (l * b))) = τ * (b * T + b * u) := by field_simp
          have e3 : U - b ^ 2 * (p * u) = u * n + q := by rw [hU, hq, hp]; linear_combination (-u) * hn
          have e4 : b * n * q - b * (u * V) = b * (-(u - n) * (u * n + q)) := by rw [hV, hq]; linear_combination (-(b * n * u)) * hn
          rw [mul_sub, e, e2]; linear_combination e1 + l * e4 - e3
      · rw [pB]
        refine inF' ((Z * m / U) ^ 2 * (l * b)) q (-(b * p * u / l)) (u / l) (-(b ^ 2 * p ^ 2 * u / (Z * q))) (-(u * V / q)) (by positivity) q0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; field_simp; ring) (by rw [smv, ip3]; field_simp; ring) (by rw [← lb]; field_simp) ?_ (by linarith) (by have : 0 < b ^ 2 * p ^ 2 * u / (Z * q) := (by positivity); linarith) (by linarith) (by have : 0 < u * V / q := (by positivity); linarith)
        have e1 := sl2 0 1 0
        have e2 : -(u * V / q) * q = -(u * V) := by field_simp
        rw [e2]; refine mul_left_cancel₀ l0.ne' ?_
        have e3 : l * (-(b * p * u / l) - τ * (u / l)) = -(b * p * u) - τ * u := by field_simp
        rw [e3]; linear_combination e1
    · refine ⟨?_, ?_⟩
      · rw [y4, ← hq]
        refine inF' (-(l * m)) 1 0 (σ * (b * p) / m) 0 (-σ) (by have : 0 < l * m := (by positivity); linarith) one_ne_zero (by rw [ip3]; linear_combination (-l) * WW + (-(σ * l)) * WC) (by rw [ip3]; linear_combination (-σ) * NC + (-1 : ℝ) * NW) ?_ (by ring) ?_ (by linarith) c0.le (by linarith) (by linarith)
        · have e : -(l * m) * (σ * (b * p) / m) = -(σ * (l * (b * p))) := by field_simp
          rw [e, lb, ip3]; linear_combination (-σ) * CC + (-1 : ℝ) * WC
        · have e : τ * (σ * (b * p) / m) = σ * (τ * (b * p)) / m := by ring
          rw [e, τb]; field_simp; ring
      · rw [pE]
        refine inF' (-((Z * m / U) ^ 2 * l)) D (-(b * N₁ / l)) ((u * (q + u * σ) - (u - σ)) / l) (-(b ^ 2 * p * N₁ / (Z * D))) (-(N₂ / D)) (by have : 0 < (Z * m / U) ^ 2 * l := (by positivity); linarith) D0.ne' (by rw [smv, ip3, hD]; ring) ?_ (by rw [smv, ip3]; field_simp; ring) ?_ ?_ ?_ ?_ (by linarith) (by have : 0 < N₂ / D := (by positivity); linarith)
        · have e : (Z * m / U) ^ 2 * (b * N₁) = -((Z * m / U) ^ 2 * l) * -(b * N₁ / l) := by field_simp
          rw [← e, smv, ip3, hN₁]; linear_combination ((Z * m / U) ^ 2 * b) * (p * (u - σ) * hq - n * (u - σ) * UZ - p * σ * hU)
        · rw [← lb]; field_simp
        · have e1 := sl2 0 (-(q + u * σ)) (u - σ)
          refine mul_left_cancel₀ l0.ne' ?_
          have e2 : l * (-(b * N₁ / l) - τ * ((u * (q + u * σ) - (u - σ)) / l)) = -(b * N₁) - τ * (u * (q + u * σ) - (u - σ)) := by field_simp
          have e3 : l * (-(N₂ / D) * D) = -(l * N₂) := by field_simp
          rw [e2, e3, hN₂, hN₁]; linear_combination (-1 : ℝ) * e1 + b * (p * (u - σ) * hq - n * (u - σ) * UZ - p * σ * hU)
        · linarith
        · have : 0 < b ^ 2 * p * N₁ / (Z * D) := by positivity
          linarith
  have sgn : ∀ p s', p ≠ 2 → p ≠ 3 → p ≠ 0 → s' ≠ 2 → s' ≠ 3 → s' ≠ 0 → p < s' → 0 < ⟪pj g (y (q' p)), !₂[l * (b * n * u), l * q, l * -u]⟫_ℝ * ⟪pj g (y (q' s')), !₂[l * (b * n * u), l * q, l * -u]⟫_ℝ * ⟪pj g (y (q' p)), y (q' s')⟫_ℝ := fun p' s' h1 h2 h3 r1 r2 r3 pr => by
    rcases two p' h1 h2 h3 with rfl | rfl <;> rcases two s' r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pB, pE, y4, ← hq]; simp only [smv, ip3]
      have i3 : 0 < ((Z * m / U) ^ 2) ^ 3 * (b * q * l) * (l * D) * (b * (q + u * σ)) := by positivity
      rw [hD] at i3
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim
  have sσ : 1 + 1 / (b * p) * τ = V * Z / (b ^ 2 * p ^ 2) := by rw [VZ, hτ]; field_simp
  have st : 1 - 1 / (b * p) * (b * T * m / U) = n * Z * q / (p * U) := by field_simp; linear_combination pU
  have th : V * Z / (b ^ 2 * p ^ 2) * (Z * m) = V * (l ^ 2 * m) := by rw [hl]; field_simp
  have lm : 0 < l ^ 2 * m := by positivity
  refine UnequalIntervals.unequal k (m := 2) (n := 3) (o := 0) (by decide) (by decide) (by decide) (j := 2) (by decide) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inl (by positivity)))) (nz (Or.inl U0.ne')) (by rw [ip3]; linear_combination l * WC) (by rw [ip3]; exact NC) (by rw [ip3]; linear_combination l * NW)
    (γ₁ := 1) (γ₂ := b * p / Z) (γ₃ := U / (Z * m)) one_ne_zero (by positivity) (by positivity) (s := 1 / (b * p)) (t := b * T * m / U) (h := b ^ 2 * (n * u * p) / U) (by rw [y2, one_smul]) ?_ (g := g) ?_ (by rw [y0, hg, smul_smul, show U / (Z * m) * (Z * m / U) = 1 by field_simp, one_smul]) (by rw [E1, E3, hτ]; field_simp) (by positivity) (by positivity) (by positivity) (by have : 0 < n * Z * q / (p * U) := (by positivity); linarith) A0.le c0.le le_rfl ?_ ?_ ?_ ?_ ?_
    !₂[1 + a ^ 2, b, -(a * b)] fC ?_ (Or.inl ⟨by rw [ip3]; linear_combination b * ht, ?_, ?_⟩) inn sgn
  · rw [y3, smv, ad3, smv]; refine v3 ?_ ?_ ?_
    · field_simp; linear_combination (-1 : ℝ) * UZ
    · field_simp; ring
    · field_simp; ring
  · rw [hg, smv, smv, smv, ad3, ad3]; refine v3 ?_ ?_ ?_
    · rw [hl]; field_simp; linear_combination KK
    · rw [hl]; field_simp; linear_combination (b * u) * pU
    · rw [hl]; field_simp; linear_combination b * pU - (b * Z * n) * hU
  · rw [sσ, st]
    have e1 : b ^ 2 * (n * u * p) / U * (V * Z / (b ^ 2 * p ^ 2)) = u * V / q * (n * Z * q / (p * U)) := by field_simp
    rw [e1]; exact mul_le_mul_of_nonneg_right B1 (by positivity)
  · rw [E2, E3]
    have := mul_lt_mul_of_pos_right Ac (by positivity : 0 < m * l ^ 2 / Z)
    have e1 : A * (c * Z) * (m * l ^ 2 / Z) = A * c * (l ^ 2 * m) := by field_simp
    have e2 : b ^ 2 * p ^ 2 * (m * l ^ 2 / Z) = (l * (b * p)) ^ 2 * m / Z := by ring
    have e3 : Z ^ 2 * m / Z = Z * m := by field_simp
    rw [e1, e2, lb, e3] at this; exact this
  · rw [E2, E3, sσ, th]; have : 0 < V * (l ^ 2 * m) := by positivity
    linarith
  · rw [E2, E3, sσ, th]; exact mul_lt_mul_of_pos_right Bc lm
  · rw [E2, E3, sσ, th]; have : 0 < V * (l ^ 2 * m) := by positivity
    linarith
  · have e : ⟪(!₂[1 + a ^ 2, b, -(a * b)] : E), !₂[l * (b * n * u), l * q, l * -u]⟫_ℝ = l * b * H := by rw [ip3, hH]; ring
    rw [e]; positivity
  all_goals
    have e1 : ⟪(!₂[1 + a ^ 2, b, -(a * b)] : E), !₂[l * (b * n * u), l * q, l * -u]⟫_ℝ = l * b * H := by rw [ip3, hH]; ring
    have e2 : ⟪(!₂[1 + a ^ 2, b, -(a * b)] : E), !₂[U, -(b * p * u), b * (Z * n - p)]⟫_ℝ = Z * δ := by rw [ip3, hU, hZ, hq, hδ, hp]; linear_combination (-(b ^ 2 * (n + T))) * ht
    rw [e1, e2]
  · have : 0 < A * (l * b * H) ^ 2 := by positivity
    have : 0 < Z * δ * (l * b * H) := by positivity
    linarith
  · have i1 := mul_le_mul_of_nonneg_right c2 (by positivity : 0 ≤ (l * b * H) ^ 2)
    have e : p * δ / H * (l * b * H) ^ 2 = l * (b * p) * δ * (l * b * H) := by field_simp
    rw [e, lb] at i1; exact i1

set_option maxHeartbeats 1000000 in
/-- **Drop D, A, C** with the axis of `A`, for `g < 0` (064zzd3, section 3); `N₀` bounds the negative slopes. -/
theorem Re.dac (h : Re b u a T n s) {q V Z J X e N₀ : ℝ} (hq : q = 1 - b ^ 2 * (n * T)) (hV : V = 1 + b ^ 2 * n ^ 2) (hZ : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2) (hJ : J = u * n + q) (hX : X = Z + u * e) (he : e = -(u + T))
    (u0 : 0 < u) (a0 : a < 0) (n0 : 0 < n) (T0 : T < 0) (nT : n < -T) (e0 : 0 < e) (s0 : 0 < s) (sq : s * u < q) (Vq : V < q) (N1 : n ≤ N₀) (N2 : u ≤ N₀) (N3 : -(1 / a) ≤ N₀) (N4 : (s * q + u * V) / (q - s * u) ≤ N₀) (NX : N₀ * e < X) : False := by
  obtain ⟨hb, -, ht, hn, -, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, fA, -⟩ := h
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have V0 : 0 < V := by rw [hV]; positivity
  have V1 : 1 ≤ V := by rw [hV]; have : 0 ≤ b ^ 2 * n ^ 2 := by positivity
                        linarith
  have q0 : 0 < q := by linarith
  have q1 : 1 < q := by linarith
  have J0 : 0 < J := by rw [hJ]; positivity
  have X0 : 0 < X := by rw [hX]; positivity
  have d0 : 0 < q - s * u := by linarith
  have N0 : 0 < N₀ := by linarith
  have b2 : 0 < b ^ 2 := by positivity
  have bn : 0 < b * n := by positivity
  have w0 : 0 < u - b ^ 2 * T := by have := mul_pos b2 (neg_pos.2 T0); linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 1 + u * (u - b ^ 2 * T) := ⟨_, rfl⟩
  have Δ0 : 0 < Δ := by rw [hΔ]; positivity
  have ΔX : Δ ≤ X := by
    have e1 : X - Δ = (u - b ^ 2 * T) * e := by rw [hX, hΔ, hZ, he]; ring
    have := mul_pos w0 e0; linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = e / X := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have μN : N₀ * μ < 1 := by rw [hμ, mul_div_assoc', div_lt_one X0]; exact NX
  have W : 1 + b * n * (b * n) = V := by rw [hV]; ring
  obtain ⟨g, hg⟩ : ∃ g : E, g = (-(V / q)) • !₂[b * T, u, 1] := ⟨_, rfl⟩
  have two : ∀ p : Fin 5, p ≠ 3 → p ≠ 0 → p ≠ 2 → p = 1 ∨ p = 4 := by decide
  have pB : pj g (y (q' 1)) = ((V / q) ^ 2) • !₂[Z + b ^ 2 * (T * e), b * X, b * e] := by
    rw [hg, UnequalIntervals.pjs, neg_sq, y1, pj3]; congr 1; rw [hX, hZ, he]; exact v3 (by ring) (by ring) (by ring)
  have pE : pj g (y (q' 4)) = ((V / q) ^ 2 * Z) • !₂[-(b * n * u), -q, u] := by
    rw [hg, UnequalIntervals.pjs, neg_sq, y4, pj3, ← hq, ← smul_smul]; congr 1; rw [smv, hZ, hq]; exact v3 (by ring) (by ring) (by ring)
  have r0 : 0 < (V / q) ^ 2 := by positivity
  have inn : ∀ p, p ≠ 3 → p ≠ 0 → p ≠ 2 → UnequalIntervals.InF !₂[1, 0, b * n] !₂[0, -1, 0] !₂[b * n, 0, -1] (b * n) N₀ (V * N₀) (V * μ) (V * μ) (y (q' p)) ∧ UnequalIntervals.InF !₂[1, 0, b * n] !₂[0, -1, 0] !₂[b * n, 0, -1] (b * n) N₀ (V * N₀) (V * μ) (V * μ) (pj g (y (q' p))) := fun p h1 h2 h3 => by
    have Vμ : 0 < V * μ := by positivity
    have VN : 0 < V * N₀ := by positivity
    rcases two p h1 h2 h3 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y1]
        exact inF' (-b) 1 (-n) (-(1 / b)) (-n) 0 (neg_ne_zero.2 hb.ne') one_ne_zero (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; field_simp; ring) (by ring) (by field_simp; ring) (by linarith) (by linarith) (by linarith) Vμ.le
      · rw [pB]
        refine inF' (-((V / q) ^ 2 * b)) X (e - n * Δ) (-((Z + b ^ 2 * (T * e)) / b + n * (b * e))) ((e - n * Δ) / X) (V * μ) (neg_ne_zero.2 (by positivity)) X0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3, hΔ, hZ, he]; ring) (by rw [smv, ip3]; field_simp; ring) (by field_simp) (by rw [hμ]; field_simp; rw [hV, hΔ, hZ, he]; ring) ?_ ?_ (by linarith) le_rfl
        · rw [le_div_iff₀ X0]; have := mul_le_mul N1 ΔX Δ0.le N0.le; linarith
        · rw [hμ, mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ X0.le
          have := mul_pos n0 Δ0; have := mul_le_mul_of_nonneg_right V1 e0.le; linarith
    · refine ⟨?_, ?_⟩
      · rw [y4, ← hq]
        have su : 0 < s + u := by linarith
        have hD : 0 < s * q + u * V := by positivity
        refine inF' 1 (q - s * u) (-(s * q + u * V)) (b * (s * T - u * n) + b * n * (s + u)) (-((s * q + u * V) / (q - s * u))) (-(V * ((s + u) / (q - s * u)))) one_ne_zero d0.ne' (by rw [ip3]; ring) (by rw [ip3, hV, hq]; ring) (by rw [ip3]; ring) (by field_simp) (by field_simp; rw [hV, hq]; ring) (by linarith) (by have : 0 < (s * q + u * V) / (q - s * u) := (by positivity); linarith) ?_ (by have : 0 < V * ((s + u) / (q - s * u)) := (by positivity); linarith)
        have i1 : (s + u) / (q - s * u) ≤ N₀ := by
          refine le_trans (div_le_div_of_nonneg_right ?_ d0.le) N4
          have := mul_lt_mul_of_pos_left q1 s0; have := mul_le_mul_of_nonneg_left V1 u0.le; linarith
        have := mul_le_mul_of_nonneg_left i1 V0.le; linarith
      · rw [pE]
        have i1 : V * u ≤ q * u := mul_le_mul_of_nonneg_right Vq.le u0.le
        refine inF' ((V / q) ^ 2 * Z) q (-(u * V)) 0 (-(u * V / q)) (-(V * (u / q))) (by positivity) q0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3, hV]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by field_simp; ring) ?_ (by have : 0 < u * V / q := (by positivity); linarith) ?_ (by have : 0 < V * (u / q) := (by positivity); linarith)
        · have : u * V / q ≤ u := by rw [div_le_iff₀ q0]; linarith
          linarith
        · have : u / q ≤ u := by rw [div_le_iff₀ q0]; have := mul_lt_mul_of_pos_left q1 u0; linarith
          have := mul_le_mul_of_nonneg_left (this.trans N2) V0.le; linarith
  have sgn : ∀ p s', p ≠ 3 → p ≠ 0 → p ≠ 2 → s' ≠ 3 → s' ≠ 0 → s' ≠ 2 → p < s' → 0 < ⟪pj g (y (q' p)), !₂[0, -1, 0]⟫_ℝ * ⟪pj g (y (q' s')), !₂[0, -1, 0]⟫_ℝ * ⟪pj g (y (q' p)), y (q' s')⟫_ℝ := fun p' s' h1 h2 h3 r1 r2 r3 pr => by
    rcases two p' h1 h2 h3 with rfl | rfl <;> rcases two s' r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pB, pE, y4, ← hq]; simp only [smv, ip3]
      have e1 : (Z + b ^ 2 * (T * e)) * (b * (s * T - u * n)) + b * X * (s * u - q) + b * e * (s + u) = -(b * (Z * J)) := by rw [hX, hJ, hZ, he, hq]; ring
      have i3 : 0 < ((V / q) ^ 2) ^ 3 * Z * (b * X) * q * (b * (Z * J)) := by positivity
      have i4 : ((V / q) ^ 2) ^ 3 * Z * (b * X) * q * (b * (Z * J)) = -(((V / q) ^ 2) ^ 3 * Z * (b * X) * q * ((Z + b ^ 2 * (T * e)) * (b * (s * T - u * n)) + b * X * (s * u - q) + b * e * (s + u))) := by rw [e1]; ring
      rw [i4] at i3
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim
  have E2 : ⟪(!₂[0, -1, 0] : E), !₂[0, -1, 0]⟫_ℝ = 1 := by rw [ip3]; ring
  have E3 : ⟪(!₂[b * n, 0, -1] : E), !₂[b * n, 0, -1]⟫_ℝ = V := by rw [ip3, hV]; ring
  have hsT : 1 - b * n * (b * (-T - n) / q) = V / q := by field_simp; rw [hV, hq]; ring
  have V2 : 0 < V * V := by positivity
  have VV : V ≤ V * V := by have := mul_le_mul_of_nonneg_left V1 V0.le; linarith
  have VN : V * (N₀ * μ) < V := by have := mul_lt_mul_of_pos_left μN V0; linarith
  have VVN : V * V * (N₀ * μ) < V * V := by have := mul_lt_mul_of_pos_left μN V2; linarith
  refine UnequalIntervals.unequal k (m := 3) (n := 0) (o := 2) (by decide) (by decide) (by decide) (j := 0) (by decide) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl (by norm_num)))) (nz (Or.inr (Or.inr (by norm_num)))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1 / V) (γ₃ := -(q / V)) one_ne_zero (by positivity) (neg_ne_zero.2 (by positivity)) (s := b * n) (t := b * (-T - n) / q) (h := u * V / q) (by rw [y3, one_smul]) ?_ (g := g) ?_ (by rw [y2, hg, smul_smul, show -(q / V) * -(V / q) = 1 by field_simp, one_smul]) ?_ bn.le (div_nonneg (mul_nonneg hb.le (by linarith)) q0.le) (by positivity) (by have : 0 < V / q := (by positivity); linarith) N0.le (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
    !₂[0, a, 1] fA (by rw [ip3]; intro e; apply a0.ne; linarith) (Or.inr ⟨by rw [ip3, ip3]; ring, ?_, ?_⟩) inn sgn
  · rw [y0, smv, ad3, smv]; refine v3 ?_ ?_ ?_
    · rw [div_mul_eq_mul_div, eq_div_iff V0.ne']; rw [hV]; ring
    · ring
    · ring
  · rw [hg, smv, smv, smv, ad3, ad3]; refine v3 ?_ ?_ ?_
    · field_simp; rw [hV, hq]; ring
    · field_simp; ring
    · field_simp; rw [hV, hq]; ring
  · rw [E3, ip3, hV]; ring
  · rw [W, hsT]
    have := mul_le_mul_of_nonneg_right N2 (by positivity : 0 ≤ V * V / q)
    have e1 : u * V / q * V = u * (V * V / q) := by ring
    have e2 : V * N₀ * (V / q) = N₀ * (V * V / q) := by ring
    rw [e1, e2]; exact this
  · rw [E2, E3]; linarith
  · rw [E2, E3, W]; linarith
  · rw [E2, E3, W]; linarith
  · rw [E2, E3, W]; linarith
  · rw [ip3, ip3, ip3]
    have i1 := mul_le_mul_of_nonneg_left N3 (by positivity : 0 ≤ V * a ^ 2)
    have e : V * a ^ 2 * -(1 / a) = -(V * a) := by field_simp
    rw [e, hV] at i1; rw [hV]; linarith
  · rw [ip3, ip3, ip3]; have : 0 ≤ V * μ * a ^ 2 := by positivity
    have : 0 < (1 + b ^ 2 * n ^ 2) * -a := by have := neg_pos.2 a0; positivity
    linarith

end RepeatedInterior
