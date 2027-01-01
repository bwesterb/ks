import RepeatedInterior.Tests

/-! # Type 13 (064zzd, 064zzd1, 064zzd3): three stars -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace RepeatedInterior

variable {b u a T n s : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Drop D, A, E**, `n < 0 < s`, `s u ≤ q`; `μ` bounds the negative slopes at `A` (064zzd, section 1, `T ≤ u`). -/
theorem Re.dae (h : Re b u a T n s) {q V Z J m p μ : ℝ} (hq : q = 1 - b ^ 2 * (n * T)) (hV : V = 1 + b ^ 2 * n ^ 2) (hZ : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2) (hJ : J = u * n + q) (hm : m = u ^ 2 * V + q ^ 2) (hp : p = n + T)
    (u0 : 0 < u) (a0 : 0 < a) (ua : u < a) (T0 : 0 < T) (n0 : n < 0) (s0 : 0 < s) (p0 : 0 < p) (q0 : 0 < q) (sq : s * u ≤ q) (nq : -n * u ≤ q) (μ0 : 0 ≤ μ) (μq : μ * q < u)
    {Y₁ X₁ Y₂ X₂ : ℝ} (hY₁ : Y₁ = s ^ 2 * Z + m + (q - s * u) * (s * (u + T) - J)) (hX₁ : X₁ = (J - s * (u + T)) * (s + u)) (hY₂ : Y₂ = u * m + s * Z * q) (hX₂ : X₂ = m - s * u * Z)
    (y1' : 0 < Y₁) (x1 : -μ ≤ X₁ / Y₁) (x1' : X₁ / Y₁ ≤ q / u) (x2 : -μ ≤ X₂ / Y₂) (x2' : X₂ / Y₂ ≤ q / u) (pos : 0 < (u + T) * m + s * Z * J) : False := by
  obtain ⟨hb, -, ht, hn, -, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, fA, -⟩ := h
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have V0 : 0 < V := by rw [hV]; positivity
  have m0 : 0 < m := by rw [hm]; positivity
  have V1 : 1 ≤ V := by rw [hV]; have : 0 ≤ b ^ 2 * n ^ 2 := by positivity
                        linarith
  have y20 : 0 < Y₂ := by rw [hY₂]; positivity
  have D0 : 0 < s * q + u * V := by positivity
  have su : 0 < s + u := by linarith
  have bn : 0 < -(b * n) := by have := mul_pos hb (neg_pos.2 n0); linarith
  have TT : 0 < s * T - u * n := by have := mul_pos s0 T0; have := mul_pos u0 (neg_pos.2 n0); linarith
  have sp := mul_pos s0 p0
  have Vp : b ^ 2 * (n * p) = V - q := by rw [hV, hq, hp]; ring
  have qu : 0 < q / u := by positivity
  have EE : ∀ v w : ℝ, v = w → v = w := fun _ _ h => h
  obtain ⟨G, hG⟩ : ∃ G : E, G = !₂[b * (s * T - u * n), s * u - q, s + u] := ⟨_, rfl⟩
  have y4' : y (q' 4) = G := by rw [y4, hG, ← hq]
  have GG : (b * (s * T - u * n)) * (b * (s * T - u * n)) + (s * u - q) * (s * u - q) + (s + u) * (s + u) = s ^ 2 * Z + m := by rw [hZ, hm, hV, hq]; ring
  obtain ⟨g, hg⟩ : ∃ g : E, g = (V / (s * q + u * V)) • G := ⟨_, rfl⟩
  have gr : 0 < V / (s * q + u * V) := by positivity
  have pB : pj g (y (q' 1)) = ((V / (s * q + u * V)) ^ 2) • !₂[s ^ 2 * Z + m - b * (s * (u + T) - J) * (b * (s * T - u * n)), b * Y₁, b * X₁] := by
    rw [hg, UnequalIntervals.pjs, y1, hG, pj3, smv, smv, GG, hY₁, hX₁, hJ, hq]; refine v3 ?_ ?_ ?_ <;> ring
  have pC : pj g (y (q' 2)) = ((V / (s * q + u * V)) ^ 2) • !₂[b * (T * m + s * u * n * Z), Y₂, X₂] := by
    have e : b * (s * T - u * n) * (b * T) + (s * u - q) * u + (s + u) * 1 = s * Z := by rw [hZ, hq]; ring
    rw [hg, UnequalIntervals.pjs, y2, hG, pj3, smv, smv, GG, e, hY₂, hX₂]; refine v3 ?_ ?_ ?_ <;> ring
  -- slope at D from the slope at A for vectors in the plane of `E`
  have conv : ∀ X' Y' W' : ℝ, 0 < Y' → W' * (s * T - u * n) = s * p * X' + -n * (q - s * u) * Y' → -μ ≤ X' / Y' → X' / Y' ≤ q / u → -(V * μ) ≤ W' / Y' ∧ W' / Y' ≤ q / u := fun X' Y' W' Y0 e h1 h2 => by
    have e1 : W' / Y' = (s * p * (X' / Y') + -n * (q - s * u)) / (s * T - u * n) := by rw [eq_div_iff TT.ne', div_mul_eq_mul_div, e]; field_simp
    have i0 : 0 ≤ -n * (q - s * u) := mul_nonneg (by linarith) (by linarith)
    have i1 : s * p ≤ s * T - u * n := by rw [hp]; have := mul_pos s0 (neg_pos.2 n0); have := mul_pos u0 (neg_pos.2 n0); linarith
    rw [e1]; refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ TT]
      have i2 := mul_le_mul_of_nonneg_left h1 sp.le
      have i3 := mul_le_mul_of_nonneg_left i1 μ0
      have i4 := mul_le_mul_of_nonneg_right V1 (mul_nonneg μ0 TT.le)
      linarith
    · rw [div_le_iff₀ TT]
      have i2 := mul_le_mul_of_nonneg_left h2 sp.le
      have i3 : q / u * (s * T - u * n) = q / u * (s * T) + q * -n := by field_simp; ring
      have i4 : q / u * (s * p) = q / u * (s * T) + q / u * (s * n) := by rw [hp]; ring
      have i5 : 0 ≤ q / u * (s * -n) := by have := neg_pos.2 n0; positivity
      have i6 : 0 ≤ -n * (s * u) := by have := neg_pos.2 n0; positivity
      rw [i3]; linarith
  have c1 := conv X₁ Y₁ (X₁ - n * (s ^ 2 * Z + m - b * (s * (u + T) - J) * (b * (s * T - u * n)))) y1' (by rw [hX₁, hY₁, hJ, hm, hZ, hV, hq, hp]; ring) x1 x1'
  have c2 := conv X₂ Y₂ (X₂ - b * n * (b * (T * m + s * u * n * Z))) y20 (by rw [hX₂, hY₂, hm, hZ, hV, hq, hp]; ring) x2 x2'
  have two : ∀ p : Fin 5, p ≠ 3 → p ≠ 0 → p ≠ 4 → p = 1 ∨ p = 2 := by decide
  have W : 1 + b * n * (b * n) = V := by rw [hV]; ring
  have Vμ : 0 ≤ V * μ := mul_nonneg V0.le μ0
  have Vq : 0 < V * (q / u) := by positivity
  have inn : ∀ p, p ≠ 3 → p ≠ 0 → p ≠ 4 → UnequalIntervals.InF !₂[1, 0, b * n] !₂[0, -1, 0] !₂[-(b * n), 0, 1] (-(b * n)) (q / u) (V * (q / u)) (V * μ) (V * μ) (y (q' p)) ∧ UnequalIntervals.InF !₂[1, 0, b * n] !₂[0, -1, 0] !₂[-(b * n), 0, 1] (-(b * n)) (q / u) (V * (q / u)) (V * μ) (V * μ) (pj g (y (q' p))) := fun p h1 h2 h3 => by
    rcases two p h1 h2 h3 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y1]
        exact inF' (-b) 1 n (-(1 / b)) n 0 (neg_ne_zero.2 hb.ne') one_ne_zero (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; field_simp; ring) (by ring) (by field_simp; ring) (by rw [neg_le, le_div_iff₀ u0]; exact nq) (by linarith) (by linarith) Vμ
      · rw [pB]
        exact inF' (-((V / (s * q + u * V)) ^ 2 * b)) Y₁ (-(X₁ - n * (s ^ 2 * Z + m - b * (s * (u + T) - J) * (b * (s * T - u * n))))) (-((s ^ 2 * Z + m - b * (s * (u + T) - J) * (b * (s * T - u * n))) / b + n * X₁ * b)) (-((X₁ - n * (s ^ 2 * Z + m - b * (s * (u + T) - J) * (b * (s * T - u * n)))) / Y₁)) (-(V * (X₁ / Y₁))) (neg_ne_zero.2 (by positivity : 0 < (V / (s * q + u * V)) ^ 2 * b).ne') y1'.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; field_simp; ring) (by field_simp) (by field_simp; rw [hV]; ring) (by linarith [c1.2]) (by linarith [c1.1]) (neg_le_neg (mul_le_mul_of_nonneg_left x1' V0.le)) (by have := mul_le_mul_of_nonneg_left x1 V0.le; linarith)
    · refine ⟨?_, ?_⟩
      · rw [y2]
        have iu : 0 < 1 / u := by positivity
        have q1 : 1 ≤ q := by rw [hq]; have : 0 ≤ b ^ 2 * (-n * T) := by have := neg_pos.2 n0; positivity
                              linarith
        exact inF' (-1) u (-q) (-(b * T + b * n)) (-(q / u)) (-(V * (1 / u))) (by norm_num) u0.ne' (by rw [ip3]; ring) (by rw [ip3, hq]; ring) (by rw [ip3]; ring) (by field_simp) (by field_simp; rw [hV, hq]; ring) le_rfl (by linarith) (neg_le_neg (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q1 u0.le) V0.le)) (by have : 0 < V * (1 / u) := (by positivity); linarith)
      · rw [pC]
        exact inF' (-((V / (s * q + u * V)) ^ 2)) Y₂ (-(X₂ - b * n * (b * (T * m + s * u * n * Z)))) (-(b * (T * m + s * u * n * Z) + b * n * X₂)) (-((X₂ - b * n * (b * (T * m + s * u * n * Z))) / Y₂)) (-(V * (X₂ / Y₂))) (neg_ne_zero.2 (by positivity : 0 < (V / (s * q + u * V)) ^ 2).ne') y20.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by field_simp; rw [hV]; ring) (by linarith [c2.2]) (by linarith [c2.1]) (neg_le_neg (mul_le_mul_of_nonneg_left x2' V0.le)) (by have := mul_le_mul_of_nonneg_left x2 V0.le; linarith)
  have sgn : ∀ p s', p ≠ 3 → p ≠ 0 → p ≠ 4 → s' ≠ 3 → s' ≠ 0 → s' ≠ 4 → p < s' → 0 < ⟪pj g (y (q' p)), !₂[0, -1, 0]⟫_ℝ * ⟪pj g (y (q' s')), !₂[0, -1, 0]⟫_ℝ * ⟪pj g (y (q' p)), y (q' s')⟫_ℝ := fun p' s' h1 h2 h3 r1 r2 r3 pr => by
    rcases two p' h1 h2 h3 with rfl | rfl <;> rcases two s' r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pB, pC, y2]; simp only [smv, ip3]
      have e : (s ^ 2 * Z + m - b * (s * (u + T) - J) * (b * (s * T - u * n))) * (b * T) + b * Y₁ * u + b * X₁ * 1 = b * ((u + T) * m + s * Z * J) := by rw [hY₁, hX₁, hm, hJ, hZ, hV, hq]; ring
      have i3 : 0 < (V / (s * q + u * V)) ^ 6 * (b * Y₁ * Y₂) * (b * ((u + T) * m + s * Z * J)) := by positivity
      rw [← e] at i3
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim
  have E2 : ⟪(!₂[0, -1, 0] : E), !₂[0, -1, 0]⟫_ℝ = 1 := by rw [ip3]; ring
  have E3 : ⟪(!₂[-(b * n), 0, 1] : E), !₂[-(b * n), 0, 1]⟫_ℝ = V := by rw [ip3, hV]; ring
  have hsT : -(b * n) * (b * (s * p) / (s * q + u * V)) = 1 - (s + u) * V / (s * q + u * V) := by
    rw [eq_sub_iff_add_eq, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq D0.ne']; linear_combination (-s) * Vp
  have q2 : 0 < (s + u) * V / (s * q + u * V) := by positivity
  have s1 : 1 + -(b * n) * -(b * n) = V := by rw [← W]; ring
  have μ1 : q / u * μ < 1 := by rw [div_mul_eq_mul_div, div_lt_one u0]; linarith
  have V2 : 0 < V * V := by positivity
  have VV : V ≤ V * V := by have := mul_le_mul_of_nonneg_left V1 V0.le; linarith
  refine UnequalIntervals.unequal k (m := 3) (n := 0) (o := 4) (by decide) (by decide) (by decide) (j := 0) (by decide) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl (by norm_num)))) (nz (Or.inr (Or.inr one_ne_zero))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1 / V) (γ₃ := (s * q + u * V) / V) one_ne_zero (by positivity) (by positivity) (s := -(b * n)) (t := b * (s * p) / (s * q + u * V)) (h := (q - s * u) * V / (s * q + u * V)) (by rw [y3, one_smul]) ?_ (g := g) ?_ (by rw [y4', hg, smul_smul, show (s * q + u * V) / V * (V / (s * q + u * V)) = 1 by field_simp, one_smul]) ?_ bn.le (by positivity) (div_nonneg (mul_nonneg (by linarith) V0.le) D0.le) (by rw [hsT]; linarith) qu.le Vμ Vμ ?_ ?_ ?_ ?_ ?_
    !₂[0, a, 1] fA (by rw [ip3]; intro e; apply a0.ne'; linarith) (Or.inr ⟨by rw [ip3, ip3]; ring, ?_, ?_⟩) inn sgn
  · rw [y0, smv, ad3, smv]; refine v3 ?_ ?_ ?_
    · rw [div_mul_eq_mul_div, eq_div_iff V0.ne']; rw [hV]; ring
    · ring
    · ring
  · rw [hg, hG, smv, smv, smv, ad3, ad3]; refine v3 ?_ ?_ ?_
    · field_simp; rw [hV, hq, hp]; ring
    · field_simp; ring
    · field_simp; rw [hV, hq, hp]; ring
  · rw [E3, ip3, hV]; ring
  · have e1 : 1 - -(b * n) * (b * (s * p) / (s * q + u * V)) = (s + u) * V / (s * q + u * V) := by rw [hsT]; ring
    rw [s1, e1, div_mul_eq_mul_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ D0.le
    have i1 : q - s * u ≤ q / u * (s + u) := by
      have : q / u * (s + u) = q / u * s + q := by field_simp
      rw [this]; have : 0 < q / u * s := by positivity
      have : 0 < s * u := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right i1 V2.le; linarith
  · rw [E2, E3]; have := mul_lt_mul_of_pos_left μ1 V0; linarith
  · rw [E2, E3, s1]; have := mul_lt_mul_of_pos_left μ1 V0; linarith
  · rw [E2, E3, s1]; have := mul_lt_mul_of_pos_left μ1 V2; linarith
  · rw [E2, E3, s1]; have := mul_lt_mul_of_pos_left μ1 V2; linarith
  · rw [ip3, ip3, ip3]
    have ia : 1 / a ≤ q / u := by
      have q1 : 1 ≤ q := by rw [hq]; have : 0 ≤ b ^ 2 * (-n * T) := by have := neg_pos.2 n0; positivity
                            linarith
      rw [div_le_div_iff₀ a0 u0]; have := mul_le_mul_of_nonneg_right q1 a0.le; linarith
    have i1 := mul_le_mul_of_nonneg_left ia (by positivity : 0 ≤ V * a ^ 2)
    have e : V * a ^ 2 * (1 / a) = V * a := by field_simp
    rw [e, hV] at i1; rw [hV]; linarith
  · rw [ip3, ip3, ip3]; have : 0 ≤ V * μ * a ^ 2 := by positivity
    have : 0 < (1 + b ^ 2 * n ^ 2) * a := by positivity
    linarith

end RepeatedInterior
