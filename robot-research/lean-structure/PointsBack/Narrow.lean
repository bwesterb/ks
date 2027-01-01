import PointsBack.Back

/-! # Type 2, `x < 0`, `b < 1`: three stars `A`, `B`, `E` with one interval (064zg, section 5), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes

namespace PointsBack

/-- The conditions of the interval test from one bound in the plane of `E`. -/
theorem ok_of {b a f M α β γ T K δ : ℝ} (hb : 0 < b) (b1 : b < 1) (M9 : 9 / 10 ≤ M) (hδ : δ = 1 - b * a) (d1 : |δ| ≤ 2 / 5) (f1 : |f| ≤ 2 / 3) (c0 : 0 < γ) (i1 : -M * γ ≤ β) (i2 : β ≤ γ)
    (j1 : -M * (1 + b ^ 2) * γ ≤ β - b * α) (j2 : β - b * α ≤ γ) (hT : T = (1 + a ^ 2) * γ - f * α + f * a * β) (hK : K = (1 + f ^ 2) * β + a * α + a * f * γ) (T0 : 0 < T) (k1 : -(7 / 10 * T) ≤ K) (k2 : K ≤ 7 / 10 * T) :
    Ok b (-a) f M 1 α β γ := by
  have t : (1 + (-a) ^ 2) * γ - f * α - f * -a * β = T := by rw [hT]; ring
  have t1 : (1 + f ^ 2) * β - -a * α - -a * f * γ = K := by rw [hK]; ring
  have t2 : (1 + f ^ 2 + b * -a) * β - (-a + b * ((-a) ^ 2 + f ^ 2)) * α - (-a - b) * f * γ = δ * K + b * f * T := by rw [hK, hT, hδ]; ring
  have MT := mul_le_mul_of_nonneg_right M9 T0.le
  have g1 : |δ * K| ≤ 2 / 5 * (7 / 10 * T) := by rw [abs_mul]; exact mul_le_mul d1 (abs_le.2 ⟨k1, k2⟩) (abs_nonneg _) (by norm_num)
  have g2 : |b * f * T| ≤ b * (2 / 3) * T := by rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos T0]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f1 hb.le) T0.le
  obtain ⟨g1, g1'⟩ := abs_le.1 g1
  obtain ⟨g2, g2'⟩ := abs_le.1 g2
  have bT := mul_lt_mul_of_pos_right b1 T0
  refine ⟨c0, i1, by linarith, j1, by linarith, by rw [t]; exact T0, ?_, ?_, ?_, ?_⟩ <;> rw [t] <;> first | rw [t1] | rw [t2]
  · linarith
  · linarith
  · have a1 := mul_le_mul_of_nonneg_right MT (by positivity : 0 ≤ 1 + b ^ 2)
    have a2 := mul_nonneg (sq_nonneg (b - 1 / 2)) T0.le
    linarith
  · linarith

set_option maxHeartbeats 1000000 in
/-- **Section 5.** -/
theorem Sq.narrow {B C V r y : ℝ} (h : Sq B C V (-r) y) (r0 : 0 < r) (B1 : B < 1) : False := by
  have N := h.nine r0
  obtain ⟨m, n⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have m0 := n.l0; have eV := n.eV; have BC := n.BC; have lC := n.lC
  have V0 : 0 < V := by linarith
  have H0 : 0 < 1 + B := by linarith
  have CV : C * V = C + B + B * C := by rw [eV]; linear_combination lC
  have C4 : 4 < C := by have := mul_lt_mul_of_pos_right B1 C0; linarith
  have small : 0 < y → C * V * y ≤ 1 := by rcases N with N | N <;> exact N.1
  have e2 : -(C * (1 + B) * y) < B * (1 + r) := by rcases N with N | N <;> exact N.2.1
  have e3 : 1 - y ≤ (V - 1) * r := by rcases N with N | N <;> exact N.2.2.1
  have e4 : B * r < 1 ∨ y ≤ 1 - B * r := by rcases N with N | N <;> [exact Or.inr N.2.2.2; exact Or.inl N.2.2.2]
  obtain ⟨b, c, hB, hC, h⟩ := h
  have cV := h.V0
  obtain ⟨hb, hc, hV, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, ⟨κ, κ0, fA⟩, ⟨κ', κ0', fB⟩, -⟩ := axes k hb hc y0 y1 y2
  have two : 2 ≤ b * c := by refine le_of_mul_le_mul_right ?_ t0; have := sq_nonneg (t - 1); linarith
  have b1 : b < 1 := by by_contra q; have := pow_le_pow_left₀ zero_le_one (not_lt.1 q) 2; linarith
  have c2 : 2 < c := by have := mul_lt_mul_of_pos_right b1 hc; linarith
  have BE := k.non 1 4 (by decide)
  rw [y1, y4, ip3] at BE
  obtain ⟨a, ha⟩ : ∃ a, a = b * r := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = c * y := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = c * V := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - b * a := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have ba : b * a = B * r := by rw [ha, hB]; ring
  have cf : c * f = C * y := by rw [hf, hC]; ring
  have cd : c * d = C * V := by rw [hd, hC]; ring
  have df : d * f = C * V * y := by rw [hd, hf, hC]; ring
  have y4' : u (z 4) = !₂[1, -a, f] := by rw [y4, ha, hf]; exact PairTypes.v3 rfl (by ring) rfl
  have δ0 : δ ≠ 0 := fun q => BE (by rw [hδ, ha] at q; linarith)
  -- `C δ (1+C) ...`
  have dJ : δ * (1 + C) ≤ 1 + C * y := by
    have a1 := mul_le_mul_of_nonneg_left e3 C0.le
    have a2 : C * ((V - 1) * r) = B * r * (1 + C) := by linear_combination r * CV
    rw [hδ, ba]; linarith
  have d4 : 4 < d := by refine lt_of_mul_lt_mul_left (?_ : c * 4 < c * d) hc.le; rw [cd, CV]; have : c * 2 < c * c := mul_lt_mul_of_pos_left c2 hc; have : c * c = C := by rw [hC]; ring
                        have := mul_pos hc (by linarith : 0 < c - 2); have := sq_nonneg (c - 2); linarith
  -- (10)
  have ten : |δ| ≤ 2 / 5 ∧ |f| ≤ 2 / 3 ∧ ((0 < δ ∧ 3 / 5 < a ∧ |f| < 1 / 2) ∨ (δ < 0 ∧ 1 < b * a ∧ 1 < a ∧ f < 0 ∧ c * -δ ≤ -f ∧ -f < 4 / 7)) := by
    rcases lt_or_gt_of_ne δ0 with s | s
    · have ba1 : 1 < b * a := by rw [hδ] at s; linarith
      have a1 : 1 < a := by have := mul_lt_mul_of_pos_right b1 a0; linarith
      have yd : y ≤ δ := by rw [hδ, ba]; rcases e4 with q | q <;> linarith
      have f0 : c * -δ ≤ -f := by rw [hf]; have := mul_le_mul_of_nonneg_left yd hc.le; linarith
      have f1 : f < 0 := by have := mul_pos hc (neg_pos.2 s); linarith
      have f2 : -f < 4 / 7 := by
        -- `c (1+B) F < 1 + B + |δ|`, `|δ| ≤ F / c`
        have a2 : c * (1 + B) * -f < 1 + B - δ := by
          have : c * (1 + B) * -f = -(C * (1 + B) * y) := by linear_combination (-(1 + B)) * cf
          rw [this, hδ, ba]; linarith
        have a3 := mul_lt_mul_of_pos_left a2 hc
        have a4 : c * (c * (1 + B) * -f) = C * (1 + B) * -f := by rw [hC]; ring
        rw [a4] at a3
        by_contra q; push Not at q
        have a5 := mul_le_mul_of_nonneg_left q (by linarith : 0 ≤ C * (1 + B) - 1)
        have h8 : 4 ≤ c ^ 2 * B := by rw [← hC]; linarith
        have h9 : 0 ≤ c * ((c ^ 2 * (1 + B) - 1) * (4 / 7) - c * (1 + B)) := by
          have i1 := mul_nonneg (by linarith : 0 ≤ c ^ 2 * B - 4) (by linarith : 0 ≤ 4 * c - 7)
          have i2 := mul_nonneg (by linarith : 0 ≤ c - 2) (by positivity : 0 ≤ 4 * c ^ 2 + c + 14)
          linarith
        have h10 := (mul_nonneg_iff_of_pos_left hc).1 h9
        rw [← hC] at h10; linarith
      have cδ := mul_lt_mul_of_pos_right c2 (neg_pos.2 s)
      refine ⟨by rw [abs_of_neg s]; linarith, by rw [abs_of_neg f1]; linarith, Or.inr ⟨s, ba1, a1, f1, f0, f2⟩⟩
    · have ba1 : B * r < 1 := by rw [← ba]; rw [hδ] at s; linarith
      have f1 : f < 1 / 2 := by
        rcases le_or_gt y 0 with q | q
        · rw [hf]; have := mul_nonneg hc.le (neg_nonneg.2 q); linarith
        · have := small q; rw [← df] at this
          have f0 : 0 < f := by rw [hf]; positivity
          have := mul_lt_mul_of_pos_right d4 f0; linarith
      have f2 : -(1 / 2) < f := by
        refine lt_of_mul_lt_mul_left (?_ : c * (1 + B) * _ < c * (1 + B) * _) (by positivity)
        have : c * (1 + B) * f = C * (1 + B) * y := by linear_combination (1 + B) * cf
        rw [this]; have := mul_lt_mul_of_pos_right c2 H0; linarith
      have Cy1 : C * y < 1 := by
        rcases le_or_gt y 0 with q | q
        · have := mul_nonneg C0.le (neg_nonneg.2 q); linarith
        · have := small q; have := mul_pos (mul_pos C0 q) (by linarith : 0 < V - 1); linarith
      have d1 : δ < 2 / 5 := by by_contra q; have := mul_le_mul_of_nonneg_right (not_lt.1 q) (by linarith : 0 ≤ 1 + C); linarith
      have ba2 : 3 / 5 < b * a := by rw [hδ] at d1; linarith
      have a1 : 3 / 5 < a := by have := mul_lt_mul_of_pos_right b1 a0; linarith
      refine ⟨by rw [abs_of_pos s]; linarith, by rw [abs_le]; constructor <;> linarith, Or.inl ⟨s, a1, by rw [abs_lt]; constructor <;> linarith⟩⟩
  obtain ⟨T1, T2, T3⟩ := ten
  obtain ⟨d1, d1'⟩ := abs_le.1 T1
  obtain ⟨f1, f1'⟩ := abs_le.1 T2
  have a35 : 3 / 5 < a := by rcases T3 with q | q <;> [exact q.2.1; linarith [q.2.2.1]]
  have fa : -(9 / 10 * a) ≤ f ∧ f ≤ 9 / 10 * a := by
    rcases T3 with ⟨-, q, q'⟩ | ⟨-, -, q, q', -, q''⟩
    · obtain ⟨g, g'⟩ := abs_lt.1 q'; constructor <;> linarith
    · constructor <;> linarith
  have Hf : (1 + b ^ 2) * f ≤ a + b := by
    rcases le_or_gt f 0 with q | q
    · have := mul_nonneg (by positivity : 0 ≤ 1 + b ^ 2) (neg_nonneg.2 q); linarith
    · have y0' : 0 < y := by rw [hf] at q; exact (mul_pos_iff_of_pos_left hc).1 q
      have g := small y0'
      have g1 : c * (V * f) ≤ 1 := by have : c * (V * f) = C * V * y := by rw [hf, hC]; ring
                                      rw [this]; exact g
      have g2 := mul_lt_mul_of_pos_right cV q
      have g3 := mul_lt_mul_of_pos_right c2 (mul_pos V0 q); linarith
  have cb2 : 2 ≤ c * b := by linarith
  obtain ⟨M, M9, M1, rM, j, hj, hfj⟩ : ∃ M : ℝ, 9 / 10 ≤ M ∧ M < 1 ∧ ∃ r : ℝ, ∃ j : Fin 3, (∀ p : Fin 5, p ≠ 0 → p ≠ 1 → p ≠ 4 → single p ≠ some j) ∧
      (-M ≤ r ∧ ((r ≤ 1 ∧ ∃ κ : ℝ, κ ≠ 0 ∧ u (ax j) = κ • !₂[0, r, 1]) ∨ ((1 + b ^ 2) * r ≤ 1 ∧ ∃ κ : ℝ, κ ≠ 0 ∧ u (ax j) = κ • !₂[-(b * r), r, 1]))) := by
    rcases le_or_gt t 1 with q | q
    · exact ⟨9 / 10, le_rfl, by norm_num, t, 0, by decide, by linarith, Or.inl ⟨q, κ, κ0, fA⟩⟩
    · have i0 : 0 < 1 / t := by positivity
      refine ⟨max (9 / 10) (1 / t), le_max_left _ _, max_lt (by norm_num) (by rw [div_lt_one t0]; exact q), -(1 / t), 1, by decide, neg_le_neg (le_max_right _ _), Or.inr ⟨by have := mul_pos (by positivity : 0 < 1 + b ^ 2) i0; linarith, κ' * t, by positivity, ?_⟩⟩
      rw [fB, smv, smv]; exact PairTypes.v3 (by field_simp) (by field_simp) (by ring)
  have M0 : 0 < M := by linarith
  have a2 := pow_pos a0 2
  have b2 := pow_pos hb 2
  have HH : 0 < 1 + b ^ 2 := by positivity
  have f2 : f ^ 2 ≤ 4 / 9 := by have := mul_nonneg (by linarith : 0 ≤ 2 / 3 - f) (by linarith : 0 ≤ 2 / 3 + f); linarith
  have q1 : ∀ q, -M ≤ q → q ≤ 1 → |f * q| ≤ 2 / 3 := fun q h1 h2 => by rw [abs_mul]; have := mul_le_mul T2 (abs_le.2 ⟨by linarith, h2⟩ : |q| ≤ 1) (abs_nonneg _) (by norm_num); linarith
  have le : ∀ q, -M ≤ q → (1 + b ^ 2) * q ≤ 1 → q ≤ 1 := fun q _ h => by
    rcases le_total 0 q with s | s
    · have := mul_nonneg b2.le s; linarith
    · linarith
  have sa := sq_nonneg (a - 1)
  have P0 : ∀ q, -M ≤ q → q ≤ 1 → 0 < 1 + a ^ 2 + a * (f * q) := fun q h1 h2 => by
    obtain ⟨g, -⟩ := abs_le.1 (q1 q h1 h2); have := mul_le_mul_of_nonneg_left g a0.le; linarith
  have W0 : ∀ q, -M ≤ q → q ≤ 1 → 0 < 1 + a ^ 2 + (a + b) * (f * q) := fun q h1 h2 => by
    obtain ⟨g, -⟩ := abs_le.1 (q1 q h1 h2); have := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ a + b); linarith
  have HM : ∀ T : ℝ, 0 < T → -M * (1 + b ^ 2) * T ≤ -M * T := fun T h => by have := mul_nonneg (mul_nonneg M0.le b2.le) h.le; linarith
  have fq : ∀ q, -M ≤ q → q ≤ 1 → -a < f * q := fun q h1 h2 => by
    have : |f * q| ≤ 9 / 10 * a := by rw [abs_mul]; have := mul_le_mul (abs_le.2 fa) (abs_le.2 ⟨by linarith, h2⟩ : |q| ≤ 1) (abs_nonneg _) (by positivity); linarith
    have := (abs_le.1 this).1; linarith
  have s1a : -M ≤ f / a := by rw [le_div_iff₀ a0]; have := mul_le_mul_of_nonneg_right M9 a0.le; linarith
  have s1b : f / a ≤ 1 := by rw [div_le_one a0]; linarith
  have ab0 : 0 < a + b := by positivity
  have s2a : -M ≤ f / (a + b) := by rw [le_div_iff₀ ab0]; have := mul_le_mul_of_nonneg_right M9 a0.le; have := mul_pos M0 hb; linarith
  have s2b : (1 + b ^ 2) * (f / (a + b)) ≤ 1 := by rw [← mul_div_assoc, div_le_one ab0]; exact Hf
  have m1 : (1 : ℝ) + (-a) ^ 2 = 1 + a ^ 2 := by ring
  -- the two cross projections
  have W1 : ∀ q, -M ≤ q → (1 + b ^ 2) * q ≤ 1 → -M * (1 + a ^ 2 + (a + b) * (f * q)) ≤ (1 + f ^ 2 - b * a) * q + a * f ∧ (1 + f ^ 2 - b * a) * q + a * f ≤ 1 * (1 + a ^ 2 + (a + b) * (f * q)) := fun q h1 h2 => by
    have h3 := le q h1 h2
    have T := W0 q h1 h3
    have f3 := fq q h1 h3
    rcases T3 with ⟨s, -, -⟩ | ⟨s, ba1, a1, fn, -, -⟩
    · exact betw (s := f / (a + b)) (k₁ := δ) (k₂ := (a + f * q) * (a + b)) T (by rw [hδ]; field_simp; ring) (by field_simp; ring) s.le (mul_nonneg (by linarith) ab0.le) h1 h3 s2a (le _ s2a s2b)
    · have e : 1 + f ^ 2 - b * a = δ + f ^ 2 := by rw [hδ]; ring
      have g1 : |(δ + f ^ 2) * q| ≤ 4 / 9 := by
        rw [abs_mul]; have := mul_le_mul (abs_le.2 ⟨by have := sq_nonneg f; linarith, by linarith⟩ : |δ + f ^ 2| ≤ 4 / 9) (abs_le.2 ⟨by linarith, h3⟩ : |q| ≤ 1) (abs_nonneg _) (by norm_num); linarith
      obtain ⟨g1, g1'⟩ := abs_le.1 g1
      have g2 := mul_le_mul_of_nonneg_left f1 a0.le
      have g3 : -(2 / 3 * a) ≤ (a + b) * (f * q) := by
        rcases le_total q 0 with w | w
        · have := mul_nonneg ab0.le (mul_nonneg_of_nonpos_of_nonpos fn.le w); linarith
        · have i1 : (a + b) * q ≤ a := by
            have i2 := mul_le_mul_of_nonneg_left h2 a0.le
            have i3 := mul_le_mul_of_nonneg_right ba1.le (mul_nonneg hb.le w); linarith
          have i4 := mul_le_mul_of_nonneg_left i1 (neg_nonneg.2 fn.le); have i5 := mul_le_mul_of_nonneg_right f1 a0.le; linarith
      have g4 := mul_pos a0 (neg_pos.2 fn)
      have T' : 1 + a ^ 2 - 2 / 3 * a ≤ 1 + a ^ 2 + (a + b) * (f * q) := by linarith
      have g5 := mul_le_mul_of_nonneg_right M9 T.le
      have g6 := mul_nonneg (by linarith : 0 ≤ a - 1) a0.le
      rw [e]; constructor <;> linarith
  have P1 : ∀ q, -M ≤ q → q ≤ 1 → -M * (1 + b ^ 2) * (1 + a ^ 2 + a * (f * q)) ≤ (1 + f ^ 2 - b * a) * q + f * (a + b) ∧ (1 + f ^ 2 - b * a) * q + f * (a + b) ≤ 1 * (1 + a ^ 2 + a * (f * q)) := fun q h1 h2 => by
    have T := P0 q h1 h2
    have f3 := fq q h1 h2
    rcases T3 with ⟨s, -, -⟩ | ⟨s, ba1, a1, fn, cδ, -⟩
    · obtain ⟨g, g'⟩ := betw (val := (1 + f ^ 2 - b * a) * q + f * (a + b)) (s := f / a) (k₁ := δ) (k₂ := (a + b + f * q) * a) T (by rw [hδ]; field_simp; ring) (by field_simp; ring) s.le (mul_nonneg (by linarith) a0.le) h1 h2 s1a s1b
      exact ⟨(HM _ T).trans g, g'⟩
    · obtain ⟨g, g'⟩ := betw (lo := -1) (hi := 1) (val := (1 + f ^ 2) * q + a * f) (s := f / a) (k₁ := 1) (k₂ := (a + f * q) * a) T (by field_simp; ring) (by field_simp; ring) zero_le_one (mul_nonneg (by linarith) a0.le) (by linarith) h2 (by linarith) s1b
      obtain ⟨p, hp⟩ : ∃ p, p = (1 + f ^ 2) * q + a * f := ⟨_, rfl⟩
      obtain ⟨T', hT'⟩ : ∃ T', T' = 1 + a ^ 2 + a * (f * q) := ⟨_, rfl⟩
      have e : (1 + f ^ 2 - b * a) * q + f * (a + b) = δ * p + b * f * T' := by rw [hp, hT', hδ]; ring
      rw [e, ← hT']; rw [← hp, ← hT'] at g g'; rw [← hT'] at T
      have g1 : |δ * p| ≤ -δ * T' := by rw [abs_mul, abs_of_neg s]; exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
      obtain ⟨g1, g1'⟩ := abs_le.1 g1
      -- `-δ ≤ b |f| / 2`
      have g2 : 2 * -δ ≤ b * -f := by
        have i1 := mul_le_mul_of_nonneg_left cδ hb.le; have i2 := mul_le_mul_of_nonneg_right two (neg_nonneg.2 s.le); linarith
      have g3 := mul_le_mul_of_nonneg_right g2 T.le
      have g4 := mul_le_mul_of_nonneg_left f1 (mul_pos hb T).le
      have g5 := mul_lt_mul_of_pos_right b1 T
      have g6 := mul_le_mul_of_nonneg_right M9 (mul_pos HH T).le
      have g7 := mul_nonneg (sq_nonneg (b - 1)) T.le
      have g8 := mul_pos (mul_pos hb (neg_pos.2 fn)) T
      constructor <;> linarith
  -- the kept rays
  have sq1 := sq_nonneg (a - 5 / 7)
  have okC : Ok b (-a) f M 1 1 0 c := by
    have T0 : c * (1 + a ^ 2) - 1 / 2 * 1 ≤ (1 + a ^ 2) * c - f * 1 + f * a * 0 ∨ 0 < f := by
      rcases le_or_gt f 0 with q | q
      · left; linarith
      · exact Or.inr q
    have ca := mul_lt_mul_of_pos_right c2 (by positivity : 0 < 1 + a ^ 2)
    have Mc := mul_le_mul_of_nonneg_right M9 hc.le
    have Hc := mul_nonneg (mul_nonneg M0.le b2.le) hc.le
    refine ok_of (T := (1 + a ^ 2) * c - f * 1 + f * a * 0) (K := (1 + f ^ 2) * 0 + a * 1 + a * f * c) hb b1 M9 hδ T1 T2 hc (by linarith) (by linarith) (by linarith) (by linarith) rfl rfl (by linarith) ?_ ?_
    · have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 hc.le) a0.le
      have := mul_nonneg hc.le sa
      linarith
    · rcases le_or_gt f 0 with q | q
      · have := mul_nonneg (mul_pos a0 hc).le (neg_nonneg.2 q); linarith
      · have y0' : 0 < y := by rw [hf] at q; exact (mul_pos_iff_of_pos_left hc).1 q
        have g := small y0'
        have g1 : c * f ≤ 1 := by rw [cf]; have := mul_pos (mul_pos C0 y0') (by linarith : 0 < V - 1); linarith
        have g2 := mul_le_mul_of_nonneg_left g1 a0.le
        have g3 : f < 1 / 2 := by have := mul_lt_mul_of_pos_right c2 q; linarith
        linarith
  have fδ : |f * δ| ≤ 4 / 15 := by rw [abs_mul]; have := mul_le_mul T2 T1 (abs_nonneg _) (by norm_num); linarith
  obtain ⟨fδ1, fδ2⟩ := abs_le.1 fδ
  have okD : Ok b (-a) f M 1 1 b d := by
    have d0 : 0 < d := by linarith
    have da := mul_lt_mul_of_pos_right d4 (by positivity : 0 < 1 + a ^ 2)
    have Md := mul_pos M0 d0
    have Md' := mul_nonneg (mul_nonneg M0.le b2.le) d0.le
    have eT : (1 + a ^ 2) * d - f * 1 + f * a * b = (1 + a ^ 2) * d - f * δ := by rw [hδ]; ring
    have Tl : 9 / 10 * ((1 + a ^ 2) * d) ≤ (1 + a ^ 2) * d - f * δ := by linarith
    have bf : 0 ≤ (4 / 9 - f ^ 2) * b := mul_nonneg (by linarith) hb.le
    have bf' : 0 ≤ (1 + f ^ 2) * b := by positivity
    refine ok_of (T := (1 + a ^ 2) * d - f * 1 + f * a * b) (K := (1 + f ^ 2) * b + a * 1 + a * f * d) hb b1 M9 hδ T1 T2 d0 (by linarith) (by linarith) (by linarith) (by linarith) rfl rfl (by rw [eT]; linarith) ?_ ?_ <;> rw [eT]
    · have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 d0.le) a0.le
      have := mul_nonneg d0.le sa
      linarith
    · rcases le_or_gt f 0 with q | q
      · have := mul_nonneg (mul_pos a0 d0).le (neg_nonneg.2 q); linarith
      · have y0' : 0 < y := by rw [hf] at q; exact (mul_pos_iff_of_pos_left hc).1 q
        have g := small y0'
        rw [← df] at g
        have g2 := mul_le_mul_of_nonneg_left g a0.le
        linarith
  refine interval k (m := 0) (n := 1) (o := 4) (by decide) (by decide) (by decide) hj (v := -a) (g := f) (M := M) (Q := 1) y0 y1 y4' M0.le zero_le_one (by linarith) (f / a) (f / (a + b)) (by field_simp) s1a s1b (by field_simp; ring) s2a s2b
    (fun q h1 h2 => by have := P0 q h1 h2; linarith) (fun q h1 h2 => by have := W0 q h1 (le q h1 h2); linarith) (fun q h1 h2 => ?_) (fun q h1 h2 => ?_) rM hfj.1 hfj.2 (fun _ => 1) (fun _ => 1) (fun p => if p = 3 then b else 0) (fun p => if p = 3 then d else c) (fun _ => one_ne_zero) (fun p p0 p1 p4 => ?_) (fun p p0 p1 p4 => ?_) (fun p q p0 p1 p4 q0 q1 q4 pq => ?_)
  · obtain ⟨g, g'⟩ := W1 q h1 h2; constructor <;> linarith
  · obtain ⟨g, g'⟩ := P1 q h1 h2; constructor <;> linarith
  all_goals have three : ∀ p : Fin 5, p ≠ 0 → p ≠ 1 → p ≠ 4 → p = 2 ∨ p = 3 := by decide
  · rcases three p p0 p1 p4 with rfl | rfl
    · simp only [show ¬(2 : Fin 5) = 3 by decide, if_false]; rw [y2, one_smul]
    · simp only [if_true]; rw [y3, one_smul, hd]
  · rcases three p p0 p1 p4 with rfl | rfl
    · simp only [show ¬(2 : Fin 5) = 3 by decide, if_false]; exact okC
    · simp only [if_true]; exact okD
  · rcases three p p0 p1 p4 with rfl | rfl <;> rcases three q q0 q1 q4 with rfl | rfl
    · exact (lt_irrefl _ pq).elim
    · simp only [show ¬(2 : Fin 5) = 3 by decide, if_true, if_false]
      have d0 : 0 < d := by linarith
      have g1 := mul_le_mul_of_nonneg_left f1' d0.le
      have g2 := mul_lt_mul_of_pos_right c2 d0
      have g3 := mul_le_mul_of_nonneg_left fδ2 hc.le
      have g4 := mul_lt_mul_of_pos_left d4 hc
      have g5 := mul_pos a2 (mul_pos hc d0)
      have g6 := mul_pos hc d0
      have g7 := sq_nonneg f
      have e : (1 + (-a) ^ 2 + f ^ 2) * (1 * 1 + 0 * b + c * d) - (1 + -a * 0 + f * c) * (1 + -a * b + f * d) = (1 + a ^ 2) * (1 + c * d) + f ^ 2 - δ - d * f - c * (f * δ) := by rw [hδ]; ring
      rw [e]; linarith
    · exact absurd pq (by decide)
    · exact (lt_irrefl _ pq).elim

/-- **Type 2 is impossible**, in coordinates. -/
theorem Two.false {b c V x y : ℝ} (h : Two b c V x y) : False := by
  have h' : Sq (b ^ 2) (c ^ 2) V x y := ⟨b, c, rfl, rfl, h⟩
  rcases lt_or_ge x 0 with q | q
  · obtain ⟨r, rfl⟩ : ∃ r, x = -r := ⟨-x, by ring⟩
    rcases le_or_gt 1 (b ^ 2) with s | s
    · exact h'.wide (by linarith) s
    · exact h'.narrow (by linarith) s
  · rcases lt_or_ge x 1 with s | s
    · exact h'.small q s
    · exact h'.big s

/-- **064zg: type 2 is impossible.** -/
theorem type_two {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 2)) (rB : R x (z 1) (z 0) (z 3)) (rC : R x (z 2) (z 1) (z 3)) : False := by
  obtain ⟨y, l, b, c, s, hb, hc, y0, y1, y2, one, -⟩ := normal k.sys.rays (k.non 0 1 (by decide)) (k.non 0 2 (by decide)) (k.inj 0 1 (by decide)) (k.inj 0 2 (by decide)) rA
  have y3 := second_coordinate hb y0 y1 (one _ (k.non 0 3 (by decide))) (s.R.2 rB)
  have rC' := s.R.2 rC
  have e0 := one _ (k.non 0 4 (by decide))
  unfold R at rC'
  rw [y1, y2, y3, ip3, ip3, ip3, ip3] at rC'
  obtain ⟨d, hd⟩ : ∃ d, d = y (z 3) 2 := ⟨_, rfl⟩
  rw [← hd] at y3 rC'
  have cd : c * d = b ^ 2 + c ^ 2 + b ^ 2 * c ^ 2 := by linarith
  refine Two.false (b := b) (c := c) (V := d / c) (x := y (z 4) 1 / b) (y := y (z 4) 2 / c) ⟨hb, hc, by field_simp; linarith, V, y, F, t₀, z, ax, k.same s, y0, y1, y2, ?_, ?_⟩
  · rw [y3]; exact PairTypes.v3 rfl rfl (by field_simp)
  · rw [eta (y (z 4)), e0]; exact PairTypes.v3 rfl (by simp; field_simp) (by simp; field_simp)

end PointsBack
