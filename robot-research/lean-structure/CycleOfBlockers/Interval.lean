import CycleOfBlockers.Span

/-! # Type 12: the stars of `D, A, C` with unequal intervals (064zv §2, 064zz §5) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace CycleOfBlockers

set_option maxHeartbeats 1000000 in
/-- **Drop D, A, C** and prescribe the axis of `A`. -/
theorem dac {V' : Type} {y : V' → E} {F : Finset (Finset V')} {t₀ : Finset V'} {q' : Fin 5 → V'} {ax : Fin 3 → V'} (k : Five y F t₀ single q' ax) {b u a t m l ε q V Y : ℝ} (hb : 0 < b) (a0 : a ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (y0 : y (q' 0) = !₂[1, 0, 0]) (y1 : y (q' 1) = !₂[ε, b, 0]) (y2 : y (q' 2) = !₂[b * t, u, -1]) (y3 : y (q' 3) = !₂[1, 0, b * m]) (y4 : y (q' 4) = !₂[b * (l * t), l * u - 1, -(l + u)]) (fA : ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[0, a, -1])
    (hq : q = 1 + b ^ 2 * (m * t)) (hV : V = 1 + b ^ 2 * m ^ 2) (hY : Y = 1 + t * (b ^ 2 * t - ε * u)) (u0 : 0 < u) (m0 : 0 < m) (mt : m < t) (Y0 : 0 < Y) (d0 : 0 < 1 - l * u)
    {A B C D : ℝ} (A0 : 0 ≤ A) (C0 : 0 ≤ C) (D0 : 0 ≤ D) (a1 : -A ≤ ε * m) (c1 : ε * m ≤ C) (a2 : (q * l + u) / (1 - l * u) ≤ A) (c2 : -((q * l + u) / (1 - l * u)) ≤ C) (b2 : (l + u) / (1 - l * u) ≤ B) (e2 : -((l + u) / (1 - l * u)) ≤ D)
    (b3 : (u + ε * t) / Y ≤ B) (e3 : -((u + ε * t) / Y) ≤ D) (a3 : ((t - m) * ((u + ε * t) / Y) + m * u) / t ≤ A) (c3 : -(((t - m) * ((u + ε * t) / Y) + m * u) / t) ≤ C) (a4 : u ≤ A) (b4 : u ≤ B) (b5 : -(1 / a) ≤ B) (e5 : 1 / a ≤ D)
    (ac : A * C < V) (ad : A * D < V) (bc : B * C < V) (bd : B * D < 1) : False := by
  have V0 : 0 < V := by rw [hV]; positivity
  have t0 : 0 < t := m0.trans mt
  have q0 : 0 < q := by rw [hq]; positivity
  have e2' : ε ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> ring
  have bm : 0 < b * m := mul_pos hb m0
  have W : 1 + b * m * (b * m) = V := by rw [hV]; ring
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + u ^ 2 + b ^ 2 * t ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  obtain ⟨g, hg⟩ : ∃ g : E, g = (V / q) • !₂[b * t, u, -1] := ⟨_, rfl⟩
  have two : ∀ p : Fin 5, p ≠ 3 → p ≠ 0 → p ≠ 2 → p = 1 ∨ p = 4 := by decide
  obtain ⟨G, hG⟩ : ∃ G, G = u + ε * t := ⟨_, rfl⟩
  rw [← hG] at b3 e3 a3 c3
  have YZ : Z - u * G = Y := by rw [hZ, hG, hY]; ring
  have pB : pj g (y (q' 1)) = ((V / q) ^ 2) • !₂[Z * ε - b ^ 2 * (G * t), b * Y, b * G] := by
    rw [hg, UnequalIntervals.pjs, y1, pj3]; congr 1; rw [← YZ, hZ, hG]; exact v3 (by ring) (by ring) (by ring)
  have pE : pj g (y (q' 4)) = ((V / q) ^ 2 * Z) • !₂[0, -1, -u] := by
    rw [hg, UnequalIntervals.pjs, y4, pj3, ← smul_smul]; congr 1; rw [smv, hZ]; exact v3 (by ring) (by ring) (by ring)
  have r0 : 0 < (V / q) ^ 2 := by positivity
  have VB : ∀ {p}, p ≤ B → V * p ≤ V * B := fun h => mul_le_mul_of_nonneg_left h V0.le
  have VD : ∀ {p}, -p ≤ D → -(V * p) ≤ V * D := fun {p} h => by have := mul_le_mul_of_nonneg_left h V0.le; linarith
  have key : (m * (Z * ε - b ^ 2 * (G * t)) - G) / Y = -(((t - m) * (G / Y) + m * u) / t) := by
    field_simp; rw [← YZ, hZ, hG]; linear_combination (m * t * u * 0) * e2'
  have inn : ∀ p, p ≠ 3 → p ≠ 0 → p ≠ 2 → UnequalIntervals.InF !₂[1, 0, b * m] !₂[0, 1, 0] !₂[b * m, 0, -1] (b * m) A (V * B) C (V * D) (y (q' p)) ∧ UnequalIntervals.InF !₂[1, 0, b * m] !₂[0, 1, 0] !₂[b * m, 0, -1] (b * m) A (V * B) C (V * D) (pj g (y (q' p))) := fun p h1 h2 h3 => by
    have B0 : 0 ≤ B := u0.le.trans b4
    have VB0 : 0 ≤ V * B := by positivity
    have VD0 : 0 ≤ V * D := by positivity
    rcases two p h1 h2 h3 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y1]
        exact inF' b 1 (ε * m) (ε / b) (ε * m) 0 hb.ne' one_ne_zero (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; field_simp; ring) (by ring) (by field_simp; ring) a1 c1 (by linarith) VD0
      · rw [pB]
        refine inF' ((V / q) ^ 2 * b) Y (m * (Z * ε - b ^ 2 * (G * t)) - G) ((Z * ε - b ^ 2 * (G * t) + b * m * (b * G)) / b) ((m * (Z * ε - b ^ 2 * (G * t)) - G) / Y) (-(V * (G / Y))) (by positivity) Y0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; field_simp; ring) (by field_simp) (by field_simp; rw [hV]; ring) ?_ ?_ ?_ (VD e3)
        · rw [key]; linarith
        · rw [key]; exact c3
        · have := VB b3; linarith
    · refine ⟨?_, ?_⟩
      · rw [y4]
        have d1 : l * u - 1 ≠ 0 := by intro e; linarith
        have f1 : (q * l + u) / (l * u - 1) = -((q * l + u) / (1 - l * u)) := by rw [← neg_sub 1 (l * u), div_neg]
        have f2 : (l + u) / (l * u - 1) = -((l + u) / (1 - l * u)) := by rw [← neg_sub 1 (l * u), div_neg]
        refine inF' 1 (l * u - 1) (q * l + u) (b * (l * t) - b * m * (l + u)) ((q * l + u) / (l * u - 1)) (V * ((l + u) / (l * u - 1))) one_ne_zero d1 (by rw [ip3]; ring) (by rw [ip3, hq]; ring) (by rw [ip3]; ring) (by field_simp) (by field_simp; rw [hV, hq]; ring) ?_ ?_ ?_ ?_
        · rw [f1]; linarith
        · rw [f1]; exact c2
        · rw [f2]; have := VB b2; linarith
        · rw [f2]; have := VD e2; linarith
      · rw [pE]
        refine inF' ((V / q) ^ 2 * Z) (-1) u (-(b * m * u)) (-u) (-(V * u)) (by positivity) (by norm_num) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by ring) (by rw [hV]; ring) (by linarith) (by linarith) ?_ ?_
        · have := VB b4; linarith
        · have : 0 < V * u := by positivity
          linarith
  have sgn : ∀ p s', p ≠ 3 → p ≠ 0 → p ≠ 2 → s' ≠ 3 → s' ≠ 0 → s' ≠ 2 → p < s' → 0 < ⟪pj g (y (q' p)), !₂[0, 1, 0]⟫_ℝ * ⟪pj g (y (q' s')), !₂[0, 1, 0]⟫_ℝ * ⟪pj g (y (q' p)), y (q' s')⟫_ℝ := fun p' s' h1 h2 h3 r1 r2 r3 pr => by
    rcases two p' h1 h2 h3 with rfl | rfl <;> rcases two s' r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pB, pE, y4]; simp only [smv, ip3]
      have e1 : (Z * ε - b ^ 2 * (G * t)) * (b * (l * t)) + b * Y * (l * u - 1) + b * G * -(l + u) = -(b * Z) := by rw [← YZ, hZ, hG]; ring
      have i3 : 0 < ((V / q) ^ 2) ^ 3 * Z * (b * Y) * (b * Z) := by positivity
      have i4 : ((V / q) ^ 2) ^ 3 * Z * (b * Y) * (b * Z) = -(((V / q) ^ 2) ^ 3 * Z * (b * Y) * ((Z * ε - b ^ 2 * (G * t)) * (b * (l * t)) + b * Y * (l * u - 1) + b * G * -(l + u))) := by rw [e1]; ring
      rw [i4] at i3
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim
  have E2 : ⟪(!₂[0, 1, 0] : E), !₂[0, 1, 0]⟫_ℝ = 1 := by rw [ip3]; ring
  have E3 : ⟪(!₂[b * m, 0, -1] : E), !₂[b * m, 0, -1]⟫_ℝ = V := by rw [ip3, hV]; ring
  have hsT : 1 - b * m * (b * (t - m) / q) = V / q := by field_simp; rw [hV, hq]; ring
  have B0 : 0 ≤ B := u0.le.trans b4
  refine UnequalIntervals.unequal k (m := 3) (n := 0) (o := 2) (by decide) (by decide) (by decide) (j := 0) (by decide) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr (by norm_num)))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1 / V) (γ₃ := q / V) one_ne_zero (by positivity) (by positivity) (s := b * m) (t := b * (t - m) / q) (h := u * V / q) (by rw [y3, one_smul]) ?_ (g := g) ?_ (by rw [y2, hg, smul_smul, show q / V * (V / q) = 1 by field_simp, one_smul]) ?_ bm.le (div_nonneg (mul_nonneg hb.le (by linarith)) q0.le) (by positivity) (by have : 0 < V / q := (by positivity); linarith) A0 C0 (by positivity) ?_ ?_ ?_ ?_ ?_
    !₂[0, a, -1] fA (by rw [ip3]; intro e; apply a0; linarith) (Or.inr ⟨by rw [ip3, ip3]; ring, ?_, ?_⟩) inn sgn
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
    have := mul_le_mul_of_nonneg_right b4 (by positivity : 0 ≤ V * V / q)
    have e1 : u * V / q * V = u * (V * V / q) := by ring
    have e2 : V * B * (V / q) = B * (V * V / q) := by ring
    rw [e1, e2]; exact this
  · rw [E2, E3]; linarith
  · rw [E2, E3, W]; have := mul_lt_mul_of_pos_left ad V0; linarith
  · rw [E2, E3, W]; have := mul_lt_mul_of_pos_left bc V0; linarith
  · rw [E2, E3, W]; have := mul_lt_mul_of_pos_left bd (mul_pos V0 V0); linarith
  · rw [ip3, ip3, ip3]
    have i1 := mul_le_mul_of_nonneg_left b5 (by positivity : 0 ≤ V * a ^ 2)
    have e : V * a ^ 2 * -(1 / a) = -(V * a) := by field_simp
    rw [e, hV] at i1; rw [hV]; linarith
  · rw [ip3, ip3, ip3]
    have i1 := mul_le_mul_of_nonneg_left e5 (by positivity : 0 ≤ V * a ^ 2)
    have e : V * a ^ 2 * (1 / a) = V * a := by field_simp
    rw [e, hV] at i1; rw [hV]; linarith

end CycleOfBlockers
