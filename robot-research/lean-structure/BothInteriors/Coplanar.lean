import BothInteriors.Acute

/-! # Type 10: coplanar blockers (064zb) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace BothInteriors

/-- 064zb, section 2, the stars at `C` and `E`. -/
theorem flat_ce {V : Type} {y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {q : Fin 5 → V} {ax : Fin 3 → V} (k : Five y F t₀ single q ax) {b s d e a κ : ℝ} (hb : 0 < b) (s0 : 0 < s) (e0 : 0 < e) (a0 : 0 < a)
    (bs : b * s = 1 + a ^ 2) (hd : d * (e * (1 + s ^ 2)) = s * (s + b)) (y0 : y (q 0) = !₂[1, 0, 0]) (y1 : y (q 1) = !₂[1, b, 0]) (y2 : y (q 2) = !₂[1, -s, 0]) (y3 : y (q 3) = !₂[1, 0, d]) (y4 : y (q 4) = !₂[1, b, -e])
    (κ0 : κ ≠ 0) (fC : y (ax 2) = κ • !₂[s, 1, a]) : False := by
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + s ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = s + b := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = e * S + a * G := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have G0 : 0 < G := by rw [hG]; positivity
  have D0 : 0 < D := by rw [hD]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = G ^ 2 + e ^ 2 * S := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  rw [← hS, ← hG] at hd
  have d0 : 0 < d := pos_of_mul_pos_left (by rw [hd]; positivity : 0 < d * (e * S)) (mul_pos e0 S0).le
  have asG : a ^ 2 < s * G := by rw [hG]; have := mul_pos s0 s0; linarith
  have hN : ⟪(!₂[s * e, e, G] : E), !₂[s * e, e, G]⟫_ℝ = M := by rw [ip3, hM, hS]; ring
  have h11 : ⟪(!₂[G * s, G, -(e * S)] : E), !₂[G * s, G, -(e * S)]⟫_ℝ = S * M := by rw [ip3, hM, hS]; ring
  have h22 : ⟪(!₂[e ^ 2 + b * G, -(G + s * e ^ 2), -(e * a ^ 2)] : E), !₂[e ^ 2 + b * G, -(G + s * e ^ 2), -(e * a ^ 2)]⟫_ℝ = (1 + b ^ 2 + e ^ 2) * M := by
    have : a ^ 2 = b * s - 1 := by linarith
    rw [ip3, hM, hS, hG, this]; ring
  have h12 : ⟪(!₂[G * s, G, -(e * S)] : E), !₂[e ^ 2 + b * G, -(G + s * e ^ 2), -(e * a ^ 2)]⟫_ℝ = a ^ 2 * M := by
    have : a ^ 2 = b * s - 1 := by linarith
    rw [ip3, hM, hS, hG, this]; ring
  have lp : 0 < (e ^ 2 + b * G) / (s * e) := by positivity
  have n1p : 0 < S * (a * e) / D := by positivity
  have n2p : 0 < a ^ 2 * e / G := by positivity
  have Ge : 0 < G / e := by positivity
  have es : 0 < e / s := by positivity
  refine drop_bounds k (m := 2) (n := 4) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[s * e, e, G]) (w₁ := !₂[G * s, G, -(e * S)]) (w₂ := !₂[e ^ 2 + b * G, -(G + s * e ^ 2), -(e * a ^ 2)])
    (nz (Or.inr (Or.inl e0.ne'))) (nz (Or.inr (Or.inl G0.ne'))) (nz (Or.inl (by positivity)))
    (by rw [ip3, hS]; ring) (by rw [ip3]; rw [hG]; linear_combination (e * (s + b)) * bs) (by rw [y2, ip3]; ring) (by rw [y4, ip3, hG]; ring) (by rw [y2, ip3]; ring) (by rw [y4, ip3]; rw [hG]; linear_combination (-(e ^ 2)) * bs) (by rw [h12]; positivity) (G / e) (S * (a * e) / D) ((e ^ 2 + b * G) / (s * e)) (a ^ 2 * e / G) (by positivity) lp.le ?_
    ?_ ?_ ?_ ?_
  · rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
    · fin_cases p
      · change Bd _ _ _ _ _ _ _ (y (q 0)); rw [y0]
        refine slope (G / e) ((e ^ 2 + b * G) / (s * e)) ?_ ?_ ?_ (by linarith) le_rfl (by linarith) le_rfl <;> rw [ip3]
        · have : 0 < s * e := by positivity
          intro c; linarith
        · rw [ip3]; field_simp; ring
        · rw [ip3]; field_simp; ring
      · change Bd _ _ _ _ _ _ _ (y (q 1)); rw [y1]
        refine slope (G / e) (-(a ^ 2 * e / G)) ?_ ?_ ?_ (by linarith) le_rfl le_rfl (by linarith) <;> rw [ip3]
        · have : 0 < s * e + b * e := by positivity
          intro c; linarith
        · rw [ip3, hG]; field_simp; ring
        · rw [ip3, hG]; field_simp; linear_combination (-(e ^ 2)) * bs
      · exact (p0 rfl).elim
      · change Bd _ _ _ _ _ _ _ (y (q 3)); rw [y3]
        have e1 : a ^ 2 * (e * d) * S = a ^ 2 * (s * G) := by linear_combination a ^ 2 * hd
        refine slope 0 (e / s) ?_ ?_ ?_ (by linarith) (by positivity) (by linarith) ?_ <;> try rw [ip3]
        · have : 0 < s * e + d * G := by positivity
          intro c; linarith
        · rw [ip3]; linear_combination (-1 : ℝ) * hd
        · rw [ip3]; field_simp
          refine mul_left_cancel₀ S0.ne' ?_
          have e2 : a ^ 2 = b * s - 1 := by linarith
          rw [e2] at e1 ⊢; rw [hG, hS] at hd; rw [hG, hS]; linear_combination (-(s * (b * s - 1)) - (s + b)) * hd
        · rw [div_le_div_iff₀ s0 (by positivity)]; have : 0 < b * G * s := by positivity
          linarith
      · exact (p1 rfl).elim
    · rw [Set.mem_singleton_iff.1 hj, fC]
      have hX : ∀ A B : ℝ, A = B → κ * A = κ * B := fun A B h => by rw [h]
      refine slope (S * (G - a * e) / D) (a ^ 2 * (G - a * e) / D) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rw [smv, ip3]
      · have : κ * D ≠ 0 := mul_ne_zero κ0 D0.ne'
        intro c; apply this; rw [hD, hS]; linarith
      · rw [ip3]
        have e1 : κ * s * (s * e) + κ * 1 * e + κ * a * G = κ * D := by rw [hD, hS]; ring
        rw [e1]; field_simp; rw [hS]; ring
      · rw [ip3]
        have e1 : κ * s * (s * e) + κ * 1 * e + κ * a * G = κ * D := by rw [hD, hS]; ring
        have e2 : a ^ 2 = b * s - 1 := by linarith
        rw [e1]; field_simp; linear_combination G * bs
      · rw [← neg_div]; apply div_le_div_of_nonneg_right _ D0.le; have := mul_pos S0 G0; linarith
      · rw [div_le_div_iff₀ D0 e0, hD]; have : 0 < S * (a * e ^ 2) + G * (a * G) := by positivity
        linarith
      · rw [← neg_div, div_le_div_iff₀ G0 D0, hD]; have : 0 < a ^ 2 * G ^ 2 + a ^ 2 * (e ^ 2 * S) := by positivity
        linarith
      · rw [div_le_div_iff₀ D0 (by positivity), hD]
        have i1 : a ^ 2 * s < b * S := by
          have e5 : a ^ 2 * s = (b * s - 1) * s := by rw [bs]; ring
          rw [hS, e5]; linarith
        have i2 := mul_lt_mul_of_pos_right i1 (mul_pos G0 e0)
        have : 0 < a ^ 2 * (a * e) * (s * e) + e ^ 2 * (e * S + a * G) + b * G * (a * G) := by positivity
        linarith
  · rw [hN, h11]; refine mul_lt_mul_of_pos_right ?_ M0
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity), hD]; have : 0 < S * (e * S * e) := by positivity
    linarith
  · rw [hN, h22]; refine mul_lt_mul_of_pos_right ?_ M0
    have e1 : a ^ 2 * e / G * ((e ^ 2 + b * G) / (s * e)) = a ^ 2 * (e ^ 2 + b * G) / (s * G) := by field_simp
    rw [e1, div_lt_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right asG (by positivity : 0 < e ^ 2 + b * G)
    have e3 : a ^ 2 * (e ^ 2 + b * G) = a ^ 2 * e ^ 2 + b * G * (b * s - 1) := by rw [bs]; ring
    have i1 := mul_lt_mul_of_pos_right asG (by positivity : 0 < e ^ 2)
    have : 0 < s * G + b * G := by positivity
    linarith
  · rw [hN, h11, h22, h12]
    have key : S * (a * e) / D * ((e ^ 2 + b * G) / (s * e)) * a ^ 2 < S * (1 + b ^ 2 + e ^ 2) := by
      have e1 : S * (a * e) / D * ((e ^ 2 + b * G) / (s * e)) * a ^ 2 = S * (a * (a ^ 2 * (e ^ 2 + b * G))) / (D * s) := by field_simp
      rw [e1, div_lt_iff₀ (by positivity), mul_assoc]; refine mul_lt_mul_of_pos_left ?_ S0
      have e3 : a ^ 2 * (e ^ 2 + b * G) = a ^ 2 * e ^ 2 + b * G * (b * s - 1) := by rw [bs]; ring
      have i1 := mul_lt_mul_of_pos_right asG (by positivity : 0 < e ^ 2)
      have i2 : a ^ 2 * (e ^ 2 + b * G) < (1 + b ^ 2 + e ^ 2) * (s * G) := by
        have : 0 < s * G + b * G := by positivity
        linarith
      have i3 := mul_lt_mul_of_pos_left i2 a0
      have : 0 < (1 + b ^ 2 + e ^ 2) * (e * S * s) := by positivity
      rw [hD]; linarith
    have := mul_lt_mul_of_pos_right key (mul_pos M0 M0); linarith
  · rw [hN, h11, h22, h12]
    have key : a ^ 2 * e / G * (G / e) * a ^ 2 < S * (1 + b ^ 2 + e ^ 2) := by
      have e1 : a ^ 2 * e / G * (G / e) * a ^ 2 = a ^ 2 * a ^ 2 := by field_simp
      have i1 : a ^ 2 * a ^ 2 < (b * s) * (b * s) := mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by positivity)
      have : 0 < 1 + e ^ 2 + b ^ 2 + s ^ 2 * (1 + e ^ 2) := by positivity
      rw [e1, hS]; linarith
    have := mul_lt_mul_of_pos_right key (mul_pos M0 M0); linarith

/-- 064zb, section 2, the stars at `C` and `D`. -/
theorem flat_cd {V : Type} {y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {q : Fin 5 → V} {ax : Fin 3 → V} (k : Five y F t₀ single q ax) {b s d e a κ : ℝ} (hb : 0 < b) (s0 : 0 < s) (e0 : 0 < e) (d0 : 0 < d) (a0 : 0 < a)
    (bs : b * s = 1 + a ^ 2) (hd : d * (e * (1 + s ^ 2)) = s * (s + b)) (y0 : y (q 0) = !₂[1, 0, 0]) (y1 : y (q 1) = !₂[1, b, 0]) (y2 : y (q 2) = !₂[1, -s, 0]) (y3 : y (q 3) = !₂[1, 0, d]) (y4 : y (q 4) = !₂[1, b, -e])
    (κ0 : κ ≠ 0) (fC : y (ax 2) = κ • !₂[s, 1, -a]) : False := by
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + s ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = s + b := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = d * S + a * s := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have G0 : 0 < G := by rw [hG]; positivity
  have D0 : 0 < D := by rw [hD]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = s ^ 2 + d ^ 2 * S := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  rw [← hS, ← hG] at hd
  have asG : a ^ 2 < s * G := by rw [hG]; have := mul_pos s0 s0; linarith
  have bsG : b * s < s * G := by rw [hG]; have := mul_pos s0 s0; linarith
  have hN : ⟪(!₂[s * d, d, -s] : E), !₂[s * d, d, -s]⟫_ℝ = M := by rw [ip3, hM, hS]; ring
  have h11 : ⟪(!₂[s ^ 2, s, d * S] : E), !₂[s ^ 2, s, d * S]⟫_ℝ = S * M := by rw [ip3, hM, hS]; ring
  have h22 : ⟪(!₂[-d ^ 2, s + s * d ^ 2, d] : E), !₂[-d ^ 2, s + s * d ^ 2, d]⟫_ℝ = (1 + d ^ 2) * M := by rw [ip3, hM, hS]; ring
  have h12 : ⟪(!₂[s ^ 2, s, d * S] : E), !₂[-d ^ 2, s + s * d ^ 2, d]⟫_ℝ = M := by rw [ip3, hM, hS]; ring
  have sd : 0 < s / d := by positivity
  have ds : 0 < d / s := by positivity
  have n1p : 0 < S * (a * d) / D := by positivity
  have lp : 0 < (b * s + a ^ 2 * d ^ 2) / (d * G) := by positivity
  refine drop_bounds k (m := 2) (n := 3) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[s * d, d, -s]) (w₁ := !₂[s ^ 2, s, d * S]) (w₂ := !₂[-d ^ 2, s + s * d ^ 2, d])
    (nz (Or.inr (Or.inl d0.ne'))) (nz (Or.inr (Or.inl s0.ne'))) (nz (Or.inr (Or.inr d0.ne')))
    (by rw [ip3, hS]; ring) (by rw [ip3]; ring) (by rw [y2, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y2, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [h12]; exact M0.le) (s / d) (S * (a * d) / D) ((b * s + a ^ 2 * d ^ 2) / (d * G)) (d / s) sd.le lp.le ?_
    ?_ ?_ ?_ ?_
  · rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
    · fin_cases p
      · change Bd _ _ _ _ _ _ _ (y (q 0)); rw [y0]
        refine slope (s / d) (-(d / s)) ?_ ?_ ?_ (by linarith) le_rfl le_rfl (by linarith) <;> rw [ip3]
        · have : 0 < s * d := by positivity
          intro c; linarith
        · rw [ip3]; field_simp; ring
        · rw [ip3]; field_simp; ring
      · change Bd _ _ _ _ _ _ _ (y (q 1)); rw [y1]
        refine slope (s / d) ((b * s + a ^ 2 * d ^ 2) / (d * G)) ?_ ?_ ?_ (by linarith) le_rfl (by linarith) le_rfl <;> rw [ip3]
        · have : 0 < s * d + b * d := by positivity
          intro c; linarith
        · rw [ip3]; field_simp; ring
        · rw [ip3, hG]; field_simp; linear_combination (d ^ 3 * (s + b)) * bs
      · exact (p0 rfl).elim
      · exact (p1 rfl).elim
      · change Bd _ _ _ _ _ _ _ (y (q 4)); rw [y4]
        have i0 : 0 < a ^ 2 * d / G := by positivity
        refine slope 0 (a ^ 2 * d / G) ?_ ?_ ?_ (by linarith) sd.le (by linarith) ?_ <;> try rw [ip3]
        · have : 0 < s * d + b * d + e * s := by positivity
          intro c; linarith
        · rw [ip3]; linear_combination (-1 : ℝ) * hd - s * hG
        · rw [ip3]; field_simp
          refine mul_left_cancel₀ S0.ne' ?_
          have e2 : a ^ 2 = b * s - 1 := by linarith
          rw [e2]; rw [hG, hS] at hd; rw [hG, hS]; linear_combination (-(s + b) - s * (b * s - 1)) * hd
        · rw [div_le_div_iff₀ G0 (by positivity)]; have : 0 < b * s * G := by positivity
          linarith
    · rw [Set.mem_singleton_iff.1 hj, fC]
      have e1 : κ * s * (s * d) + κ * 1 * d + κ * -a * -s = κ * D := by rw [hD, hS]; ring
      refine slope (S * (s - a * d) / D) ((s - a * d) / D) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rw [smv, ip3]
      · rw [e1]; exact mul_ne_zero κ0 D0.ne'
      · rw [ip3, e1]; field_simp; rw [hS]; ring
      · rw [ip3, e1]; field_simp; ring
      · rw [← neg_div]; apply div_le_div_of_nonneg_right _ D0.le; have := mul_pos S0 s0; linarith
      · rw [div_le_div_iff₀ D0 d0, hD]; have : 0 < S * (a * d ^ 2) + s * (a * s) := by positivity
        linarith
      · rw [← neg_div, div_le_div_iff₀ s0 D0, hD]; have : 0 < s ^ 2 + d ^ 2 * S := by positivity
        linarith
      · rw [div_le_div_iff₀ D0 (by positivity), hD]
        have i1 : G ≤ b * S := by
          have e5 : s * (b * s - 1) = s * a ^ 2 := by rw [bs]; ring
          have : 0 ≤ s * a ^ 2 := by positivity
          rw [hS, hG]; linarith
        have i2 := mul_le_mul_of_nonneg_left i1 (mul_pos s0 d0).le
        have : 0 < a * d * (d * G) + b * s * (a * s) + a ^ 2 * d ^ 2 * (d * S + a * s) := by positivity
        linarith
  · rw [hN, h11]; refine mul_lt_mul_of_pos_right ?_ M0
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity), hD]; have : 0 < S * (d * S * d) := by positivity
    linarith
  · rw [hN, h22]; refine mul_lt_mul_of_pos_right ?_ M0
    have e1 : d / s * ((b * s + a ^ 2 * d ^ 2) / (d * G)) = (b * s + a ^ 2 * d ^ 2) / (s * G) := by field_simp
    rw [e1, div_lt_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right asG (by positivity : 0 < d ^ 2); linarith
  · rw [hN, h11, h22, h12]
    have key : S * (a * d) / D * ((b * s + a ^ 2 * d ^ 2) / (d * G)) < S * (1 + d ^ 2) := by
      rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
      have i1 := mul_lt_mul_of_pos_right asG (by positivity : 0 < d ^ 2)
      have i3 := mul_lt_mul_of_pos_left (by linarith : b * s + a ^ 2 * d ^ 2 < (1 + d ^ 2) * (s * G)) (mul_pos a0 d0)
      have : 0 < (1 + d ^ 2) * (d * S * (d * G)) := by positivity
      have i4 : a * d * (b * s + a ^ 2 * d ^ 2) < (1 + d ^ 2) * (D * (d * G)) := by rw [hD]; linarith
      have := mul_lt_mul_of_pos_left i4 S0; linarith
    have := mul_lt_mul_of_pos_right key (mul_pos M0 M0); linarith
  · rw [hN, h11, h22, h12]
    have key : d / s * (s / d) < S * (1 + d ^ 2) := by
      have e1 : d / s * (s / d) = 1 := by field_simp
      have : 0 < s ^ 2 + d ^ 2 + s ^ 2 * d ^ 2 := by positivity
      rw [e1, hS]; linarith
    have := mul_lt_mul_of_pos_right key (mul_pos M0 M0); linarith

end BothInteriors
