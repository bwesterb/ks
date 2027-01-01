import ConicBlockers.Mixed

/-! # Type 18 (064o, sections 2, 4, 5, 6) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace ConicBlockers

variable {e a b s x y z : ℝ}

set_option maxHeartbeats 1600000 in
/-- Sections 4 to 6. -/
theorem Co.rest {m : ℝ} (h : Co e (-s) a b x y z) (s0 : 0 < s) (a0 : 0 < a) (ab : a < b) (hm : m * (1 + s ^ 2) = 1 + e ^ 2 + s ^ 2) (am : (1 + e ^ 2) * a ≤ m * s) (bm : m * s ≤ b) (rl : (s ^ 2) ^ 2 ≤ 1 + e ^ 2) : False := by
  obtain ⟨⟨e0, e4⟩, -, ⟨-, y0, z0⟩, -, ⟨-, -, Ryz⟩, ⟨-, Ty, Tz⟩, -⟩ := id h
  obtain ⟨n, hn⟩ : ∃ n, n = m - 1 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = 1 + e ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = s ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = a / s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b / s := ⟨_, rfl⟩
  have eX : a = X * s := by rw [hX]; field_simp
  have eB : b = B * s := by rw [hB]; field_simp
  have b0 : 0 < b := a0.trans ab
  have d0 : 0 < b - a := by linarith
  have r0 : 0 < r := by rw [hr]; positivity
  have X0 : 0 < X := by rw [hX]; positivity
  rw [← hl, ← hr] at hm; rw [← hl] at am rl; rw [← hr] at rl
  have ne : n * (1 + r) = e ^ 2 := by rw [hn]; linarith
  have n0 : 0 < n := by refine pos_of_mul_pos_left (?_ : 0 < n * (1 + r)) (by linarith); rw [ne]; positivity
  have g : Rg X B r l m n := ⟨r0, n0, by rw [hn]; ring, by rw [hn]; linarith, by linarith, X0, by refine le_of_mul_le_mul_right (?_ : _ * s ≤ _ * s) s0; rw [eX] at am; linarith, by refine le_of_mul_le_mul_right (?_ : _ * s ≤ _ * s) s0; rw [eB] at bm; linarith, rl⟩
  obtain ⟨m0, l0, B0, rm, lm, m2, e1, e2⟩ := g.facts
  have gF := g.F
  have XB : 0 < B - X := by refine pos_of_mul_pos_left (?_ : 0 < _ * s) s0.le; rw [eX, eB] at d0; linarith
  have E2 : e ^ 2 = l - 1 := by rw [hl]; ring
  have A1 : 0 < 1 + a ^ 2 := by positivity
  have B1 : 0 < 1 + b ^ 2 := by positivity
  have P0 : 0 < 1 + a * b := by positivity
  have R1 : 0 < 1 + r := by linarith
  have l1 : 0 < l - 1 := by linarith
  have sb : s < b := by
    have := mul_lt_mul_of_pos_right (by linarith : 1 < m) s0; linarith
  have Xr : X * r ≤ 1 := by
    refine le_of_mul_le_mul_left (?_ : l * _ ≤ l * _) l0
    have i1 := mul_le_mul_of_nonneg_right g.hX r0.le
    have i2 : m * r ≤ l := by
      refine le_of_mul_le_mul_right (?_ : _ * (1 + r) ≤ _ * (1 + r)) R1
      have := mul_le_mul_of_nonneg_left rl zero_le_one; linarith [mul_comm r (m * (1 + r)), mul_le_mul_of_nonneg_left e1.le r0.le]
    linarith
  have as1 : a * s ≤ 1 := by rw [eX]; rw [hr] at Xr; linarith
  obtain ⟨h', hh⟩ : ∃ h', h' = (1 + a * b) / (b - a) := ⟨_, rfl⟩
  have h0 : 0 < h' := by rw [hh]; positivity
  have hd : h' * (b - a) = 1 + a * b := by rw [hh]; field_simp
  have ah : a < h' := by rw [hh, lt_div_iff₀ d0]; have : 0 < a * a := by positivity
                         linarith
  have hb1 : 1 < h' * b := by
    rw [hh, div_mul_eq_mul_div, lt_div_iff₀ d0]; have : 0 < a * b * b := by positivity
    linarith
  obtain ⟨Ka, hKa⟩ : ∃ Ka, Ka = (l - 1) * (1 - a * s) + (1 + r) * (1 + a ^ 2) := ⟨_, rfl⟩
  have Ka0 : 0 < Ka := by
    have : 0 ≤ (l - 1) * (1 - a * s) := mul_nonneg l1.le (by linarith)
    have : 0 < (1 + r) * (1 + a ^ 2) := by positivity
    rw [hKa]; linarith
  have nsb : n * (b * s) ≤ b ^ 2 := by
    have i1 := mul_le_mul_of_nonneg_right bm b0.le
    have : 0 < b * s := by positivity
    rw [hn]; linarith
  obtain ⟨Kb, hKb⟩ : ∃ Kb, Kb = (l - 1) * (1 - b * s) + (1 + r) * (1 + b ^ 2) := ⟨_, rfl⟩
  have Kb0 : 0 < Kb := by
    have e3 : Kb = (1 + r) * (n + 1 + (b ^ 2 - n * (b * s))) := by rw [hKb, e2]; ring
    rw [e3]; exact mul_pos R1 (by linarith)
  -- (7), the root `z`
  have hz : z < -s ∨ h' < z := by
    by_contra c; push Not at c
    obtain ⟨c1, c2⟩ := c
    unfold Tri at Tz
    have T1 : (l - 1) * ((s + b) * (b - a)) * ((s + z) * (z - a)) = Ka * (l + b ^ 2 + (1 + b ^ 2) * z ^ 2) := by rw [hKa, hr]; rw [E2] at Tz; rw [hl]; rw [hl] at Tz; linear_combination Tz
    have pos : 0 < (s + z) * (z - a) := by
      refine pos_of_mul_pos_right (?_ : 0 < (l - 1) * ((s + b) * (b - a)) * _) (by positivity); rw [T1]; positivity
    have sz : 0 < s + z := lt_of_le_of_ne (by linarith) fun h => by rw [← h, zero_mul] at pos; exact lt_irrefl _ pos
    have za : 0 < z - a := pos_of_mul_pos_right pos sz.le
    have i1 : (s + z) * (z - a) ≤ (s + h') * (h' - a) := mul_le_mul (by linarith) (by linarith) za.le (by linarith)
    have i2 : (h' - a) * (b - a) = 1 + a ^ 2 := by rw [sub_mul, hd]; ring
    have i3 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ (l - 1) * ((s + b) * (b - a)))
    have i4 : a ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ a0.le (by linarith) 2
    have i5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i4 B1.le) Ka0.le
    have i6 : Ka * (l + b ^ 2 + (1 + b ^ 2) * a ^ 2) ≤ (l - 1) * (s + b) * (s + h') * (1 + a ^ 2) := by rw [← i2]; linarith
    -- F
    have f1 : Ka = (1 + r) * (m - n * r * X + r * X ^ 2) := by rw [hKa, e2, eX, hr, g.hm]; ring
    have f2 : (l - 1) * (s + b) * (s + h') = (1 + r) * (n * (1 + B) * (r * (1 + X) + (1 + r * X ^ 2) / (B - X))) := by
      have f3 : h' = (1 + r * (X * B)) / (s * (B - X)) := by rw [hh, eX, eB, hr]; congr 1 <;> ring
      rw [f3, e2, eB]; field_simp; rw [hr]; ring
    have f4 : Ka * (l + b ^ 2 + (1 + b ^ 2) * a ^ 2) = (1 + r) * ((m - n * r * X + r * X ^ 2) * (r * B ^ 2 + (l + r * X ^ 2) / (1 + r * X ^ 2))) * (1 + a ^ 2) := by
      have f5 : 1 + a ^ 2 = 1 + r * X ^ 2 := by rw [eX, hr]; ring
      have f6 : b ^ 2 = r * B ^ 2 := by rw [eB, hr]; ring
      have f7 : a ^ 2 = r * X ^ 2 := by linarith
      rw [f1, f6, f7]; field_simp; ring
    rw [f2, f4] at i6
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left gF R1) A1; linarith
  -- (7), the root `y`; `σ = p s`
  obtain ⟨L, hL⟩ : ∃ L, L = l + a ^ 2 := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have hy : y < b ∧ s * (1 + a ^ 2) * y < L := by
    unfold Tri at Ty
    have T1 : (l - 1) * ((s + a) * (b - a)) * ((s + y) * (b - y)) = Kb * (L + (1 + a ^ 2) * y ^ 2) := by rw [hKb, hr, hL]; rw [E2] at Ty; rw [hl]; rw [hl] at Ty; linear_combination Ty
    have pos : 0 < (s + y) * (b - y) := by
      refine pos_of_mul_pos_right (?_ : 0 < (l - 1) * ((s + a) * (b - a)) * _) (by positivity); rw [T1]; positivity
    have yb : y < b := by
      by_contra c; push Not at c
      have : 0 ≤ (s + y) * (y - b) := mul_nonneg (by linarith) (by linarith)
      linarith
    refine ⟨yb, ?_⟩
    by_contra c; push Not at c
    have yp : 0 < y := by refine pos_of_mul_pos_right (?_ : 0 < s * (1 + a ^ 2) * y) (by positivity); linarith
    have G : (l - 1) * ((s + a) * (b - a)) * (s * b * (1 + a ^ 2) - L) < Kb * L * (1 + a ^ 2) := by
      have e3 : Kb * L * (1 + a ^ 2) - (l - 1) * ((s + a) * (b - a)) * (s * b * (1 + a ^ 2) - L) = Ka * ((l - 1) * (1 + a * b) + (1 + a ^ 2) * (1 + b ^ 2)) := by rw [hKb, hKa, hL, hr]; ring
      have : 0 < Ka * ((l - 1) * (1 + a * b) + (1 + a ^ 2) * (1 + b ^ 2)) := by positivity
      linarith
    obtain ⟨M, hM⟩ : ∃ M, M = (l - 1) * ((s + a) * (b - a)) := ⟨_, rfl⟩
    have M0 : 0 < M := by rw [hM]; positivity
    rw [← hM] at T1 G
    -- multiply by `s (1 + a²)`
    have j1 : (s + y) * L ≤ s * (L + (1 + a ^ 2) * y ^ 2) := by have := mul_le_mul_of_nonneg_left c yp.le; linarith
    have j2 : (b - y) * (s * (1 + a ^ 2)) ≤ s * b * (1 + a ^ 2) - L := by linarith
    have W0 : 0 < L + (1 + a ^ 2) * y ^ 2 := by positivity
    have j3 : (s + y) * L * ((b - y) * (s * (1 + a ^ 2))) ≤ s * (L + (1 + a ^ 2) * y ^ 2) * (s * b * (1 + a ^ 2) - L) := mul_le_mul j1 j2 (mul_nonneg (by linarith) (by positivity)) (by positivity)
    have j4 := mul_le_mul_of_nonneg_left j3 M0.le
    have j5 := mul_lt_mul_of_pos_left G (by positivity : 0 < s * (L + (1 + a ^ 2) * y ^ 2))
    have j6 : M * ((s + y) * L * ((b - y) * (s * (1 + a ^ 2)))) = Kb * (L + (1 + a ^ 2) * y ^ 2) * (L * (s * (1 + a ^ 2))) := by rw [← T1]; ring
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (l + b ^ 2) / (1 + b ^ 2) := ⟨_, rfl⟩
  have Qb : Q * (1 + b ^ 2) = l + b ^ 2 := by rw [hQ]; field_simp
  have Q1 : 1 < Q := by rw [hQ, lt_div_iff₀ B1]; linarith
  have Q0 : 0 < Q := by linarith
  have hQ' : Q * (1 + b ^ 2) = 1 + e ^ 2 + b ^ 2 := by rw [Qb, hl]
  have bs0 : 0 < b + s := by linarith
  have ib : 0 < 1 / b := by positivity
  have h1b : 1 / b < h' := by rw [div_lt_iff₀ b0]; exact hb1
  rcases lt_or_ge (h' * s) Q with hs | hs
  · -- the test at `b`
    have as2 : a * s < 1 := by
      refine lt_of_le_of_ne as1 fun h1 => ?_
      have i1 : h' * s * (1 + b ^ 2) < l + b ^ 2 := by have := mul_lt_mul_of_pos_right hs B1; linarith
      have i2 : h' * s * (b - a) = s + b := by linear_combination s * hd + b * h1
      have i3 : 0 < s * ((l + b ^ 2) - h' * s * (1 + b ^ 2)) * (b - a) := mul_pos (mul_pos s0 (by linarith)) d0
      have i4 : s * ((l + b ^ 2) - h' * s * (1 + b ^ 2)) * (b - a) = -((1 + r) * (b ^ 2 - n * (b * s) + m)) := by
        have i5 : s * ((l + b ^ 2) - h' * s * (1 + b ^ 2)) * (b - a) = (l + b ^ 2) * (s * b - a * s) - (1 + b ^ 2) * s * (h' * s * (b - a)) := by ring
        rw [i5, i2, h1, hr]; rw [hr] at e1 e2; linear_combination e1 + b * s * e2
      have : 0 < (1 + r) * (b ^ 2 - n * (b * s) + m) := mul_pos R1 (by linarith)
      linarith
    obtain ⟨w, hw⟩ : ∃ w, w = (b * s - 1) / (b + s) := ⟨_, rfl⟩
    have w1 : w < s := by rw [hw, div_lt_iff₀ bs0]; have : 0 < s * s := by positivity
                          linarith
    have w2 : h' * w < 1 := by
      rw [hh, hw, div_mul_div_comm, div_lt_one (by positivity)]
      have := mul_lt_mul_of_pos_right as2 B1; linarith
    have w3 : -(1 / b) ≤ w := by rw [hw, ← neg_div, div_le_div_iff₀ b0 bs0]; have : 0 < b * b * s := by positivity
                                 linarith
    have t1 : (1 + a * b) / (a - b) = -h' := by rw [hh, ← neg_sub b a, div_neg]
    have t2 : (1 + -s * b) / (-s - b) = w := by rw [hw, ← neg_div_neg_eq]; congr 1 <;> ring
    have hk := h.swap12.swap01.swap12
    rcases hz with hz | hz
    · obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = -z := ⟨_, rfl⟩
      have zζ : z = -ζ := by rw [hζ]; ring
      have ζ0 : 0 < ζ := by linarith
      have sζ : s * (1 / ζ) < 1 := by rw [mul_one_div, div_lt_one ζ0]; linarith
      have iζ : 0 < 1 / ζ := by positivity
      have f1 : 1 / z = -(1 / ζ) := by rw [zζ, one_div_neg_eq_neg_one_div]
      have f2 : Q / z = -(Q * (1 / ζ)) := by rw [zζ]; field_simp
      have Qζ : 0 < Q * (1 / ζ) := by positivity
      have sQ : Q * (1 / ζ) * s < Q := by have := mul_lt_mul_of_pos_left sζ Q0; linarith
      have W : ∀ q : ℝ, 0 ≤ q → h' * q < 1 → q ≤ s → 1 / ζ * q < 1 ∧ Q * (1 / ζ) * q < Q ∧ a * q < Q := fun q q0 k1 k2 => by
        have j1 := mul_le_mul_of_nonneg_left k2 iζ.le
        have j2 := mul_le_mul_of_nonneg_left k2 Qζ.le
        have j3 := mul_le_mul_of_nonneg_left k2 a0.le
        exact ⟨by linarith, by linarith, by linarith⟩
      have wm := W (max 0 w) (le_max_left _ _) (by rw [mul_comm]; exact max_lt' (by linarith) (by linarith)) (max_le s0.le w1.le)
      refine hk.drop hQ' (max 0 w) (max h' (1 / ζ)) s (max a (Q * (1 / ζ))) (le_max_left _ _) s0.le (a0.le.trans (le_max_left _ _)) (by linarith [le_max_left h' (1 / ζ)]) (by linarith [le_max_left 0 w]) (by rw [t1]; linarith [le_max_left h' (1 / ζ)]) (by rw [t1]; linarith [le_max_left 0 w]) (by linarith [le_max_left a (Q * (1 / ζ))]) (by linarith) (by rw [t2]; linarith [le_max_left h' (1 / ζ)]) (by rw [t2]; exact le_max_right _ _) (by linarith [le_max_left a (Q * (1 / ζ))]) (by linarith)
        (by rw [f1]; linarith [le_max_right h' (1 / ζ)]) (by rw [f1]; linarith [le_max_left 0 w]) (by rw [f2]; linarith [le_max_right a (Q * (1 / ζ))]) (by rw [f2]; linarith) ?_ (max_lt' (by linarith) sQ) (max_lt' hs (by linarith)) (max_lt' wm.2.2 wm.2.1)
      exact max_lt' (by rw [mul_comm]; exact max_lt' (by linarith) (by linarith)) wm.1
    · have z1 : 0 < z := by linarith
      have iz : 0 < 1 / z := by positivity
      have hz1 : h' * (1 / z) < 1 := by rw [mul_one_div, div_lt_one z1]; exact hz
      have az : a * (1 / z) < 1 := by have := mul_lt_mul_of_pos_right ah iz; linarith
      have f2 : Q / z = Q * (1 / z) := by field_simp
      have Qz : 0 < Q * (1 / z) := by positivity
      have l₁0 : 0 ≤ max (max 0 w) (1 / z) := iz.le.trans (le_max_right _ _)
      refine hk.drop hQ' (max (max 0 w) (1 / z)) h' (max s (Q * (1 / z))) a l₁0 (s0.le.trans (le_max_left _ _)) a0.le (by linarith) (by linarith) (by rw [t1]) (by rw [t1]; linarith) le_rfl (by linarith [le_max_left s (Q * (1 / z))]) (by rw [t2]; linarith) (by rw [t2]; exact (le_max_right _ _).trans (le_max_left _ _)) (by linarith) (by rw [neg_neg]; exact le_max_left _ _)
        (by linarith) (le_max_right _ _) (by rw [f2]; linarith) (by rw [f2]; exact le_max_right _ _) ?_ ?_ ?_ ?_
      · rw [mul_comm]; exact max_lt' (max_lt' (by linarith) (by linarith)) (by linarith)
      · rw [mul_comm]; refine max_lt' (by linarith) ?_; have := mul_lt_mul_of_pos_left az Q0; linarith
      · rw [mul_comm]; refine max_lt' (by linarith) ?_; have := mul_lt_mul_of_pos_left hz1 Q0; linarith
      · rw [mul_comm]; refine max_lt' (max_lt' (by linarith) ?_) (by linarith)
        have := mul_le_mul_of_nonneg_left w1.le a0.le; linarith
  -- three stars
  have hs' : Q * (b - a) ≤ s * (1 + a * b) := by have := mul_le_mul_of_nonneg_right hs d0.le; rw [← hd]; linarith
  have bB : b ^ 2 = r * B ^ 2 := by rw [eB, hr]; ring
  have QB : Q * (1 + r * B ^ 2) = l + r * B ^ 2 := by rw [← bB]; exact Qb
  have hsX : Q * (B - X) ≤ 1 + r * (X * B) := by
    refine le_of_mul_le_mul_right (?_ : _ * s ≤ _ * s) s0; rw [eX, eB] at hs'; rw [hr]; linarith
  have r1 : 1 < r := by
    by_contra c; push Not at c
    have i1 := g.H c
    have i2 := mul_le_mul_of_nonneg_left hsX (by positivity : 0 ≤ 1 + r * B ^ 2)
    have i3 : (1 + r * B ^ 2) * (Q * (B - X)) = (l + r * B ^ 2) * (B - X) := by rw [← QB]; ring
    linarith
  have gI := g.I r1
  have bsB : b * s = r * B := by rw [eB, hr]; ring
  have ab1 : 1 < a * b := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (b * s + Q) < _ * (b * s + Q)) (by positivity)
    have i1 : 2 * (b * s) < b ^ 2 - 1 := by rw [bsB, bB]; linarith
    have i2 := mul_le_mul_of_nonneg_left hs' b0.le
    have i3 : 0 < (Q - 1) * (b ^ 2 - 1) := mul_pos (by linarith) (by have : 0 < b * s := (by positivity); linarith)
    linarith
  have gJ := g.J r1 QB
  obtain ⟨S, hS⟩ : ∃ S, S = s * (1 + a ^ 2) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = L * (1 + a * b) - S * (b - a) := ⟨_, rfl⟩
  -- (8): `p s < u`
  have u1 : L * (b - a) + S * (l + a * b) < Q * b * D := by
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = (1 + a ^ 2) / L := ⟨_, rfl⟩
    have τ0 : 0 < τ := by rw [hτ]; positivity
    have τL : τ * L = 1 + a ^ 2 := by rw [hτ]; field_simp
    have τT : τ * (1 + n * r) ≤ 1 := by
      rw [hτ, div_mul_eq_mul_div, div_le_one L0, hL, g.hl, g.hm]
      have i1 : a ^ 2 * r ≤ 1 := by rw [hr]; have := mul_le_mul as1 as1 (by positivity) zero_le_one; linarith
      have := mul_le_mul_of_nonneg_left i1 n0.le; linarith
    obtain ⟨K, hK⟩ : ∃ K, K = Q ^ 2 + r * B * (2 * Q - 1) := ⟨_, rfl⟩
    rw [← hK] at gJ
    have K0 : 0 < K := by rw [hK]; have : 0 < 2 * Q - 1 := by linarith
                          positivity
    have T0 : 0 < 1 + n * r := by positivity
    have q0 : 0 < Q ^ 2 * B - 1 := pos_of_mul_pos_right (K0.trans gJ) T0.le
    have i1 : τ * K < Q ^ 2 * B - 1 := by
      have j1 := mul_lt_mul_of_pos_left gJ τ0
      have j2 := mul_le_mul_of_nonneg_right τT q0.le
      linarith
    have i2 : 0 < Q * B * (1 + r * (X * B)) - Q * B * τ * r * (B - X) - (B - X) - τ * (l + r * (X * B)) := by
      refine pos_of_mul_pos_left (?_ : 0 < _ * (Q + r * B)) (by positivity)
      have q1 : 0 < Q - 1 := by linarith
      have j1 : 0 ≤ (1 + r * (X * B) - Q * (B - X)) * (Q * r * B ^ 2 + 1 + τ * r * B * (Q - 1)) := mul_nonneg (by linarith) (by positivity)
      have j2 : 0 < (1 + r * B ^ 2) * (Q ^ 2 * B - 1 - τ * K) := mul_pos (by positivity) (by linarith)
      have j3 : (Q * B * (1 + r * (X * B)) - Q * B * τ * r * (B - X) - (B - X) - τ * (l + r * (X * B))) * (Q + r * B) = (1 + r * (X * B) - Q * (B - X)) * (Q * r * B ^ 2 + 1 + τ * r * B * (Q - 1)) + (1 + r * B ^ 2) * (Q ^ 2 * B - 1 - τ * K) := by
        rw [hK]; linear_combination (τ * (Q + r * B)) * QB
      rw [j3]; linarith
    have i3 := mul_pos (mul_pos i2 s0) L0
    have i4 : (Q * B * (1 + r * (X * B)) - Q * B * τ * r * (B - X) - (B - X) - τ * (l + r * (X * B))) * s * L = Q * b * D - (L * (b - a) + S * (l + a * b)) := by
      rw [hD, hS, ← τL, eX, eB, hr]; ring
    linarith
  have Sa : S < a * L := by
    by_contra c; push Not at c
    have i1 : 0 ≤ (S - a * L) * (l + a * b + Q * b * (b - a)) := mul_nonneg (by linarith) (by positivity)
    have i2 : 0 < L * (Q * b * (1 + a ^ 2) - ((b - a) + a * (l + a * b))) := by rw [hD] at u1; linarith
    have i3 := mul_pos (pos_of_mul_pos_right i2 L0.le) B1
    have i4 : (Q * b * (1 + a ^ 2) - ((b - a) + a * (l + a * b))) * (1 + b ^ 2) = (l - 1) * ((b - a) * (1 - a * b)) := by linear_combination b * (1 + a ^ 2) * Qb
    have i5 : 0 < (l - 1) * ((b - a) * (a * b - 1)) := by have : 0 < a * b - 1 := by linarith
                                                          positivity
    linarith
  have D0 : 0 < D := by
    have i1 := mul_lt_mul_of_pos_right Sa d0
    have : 0 < L * (1 + a ^ 2) := by positivity
    rw [hD]; linarith
  have hk := h.swap12.swap01.swap12
  have L' : 1 + e ^ 2 + a ^ 2 = L := by rw [hL, hl]
  obtain ⟨k₃, hk3⟩ : ∃ k, k = (L * (b - a) + S * (1 + a * b)) / D := ⟨_, rfl⟩
  obtain ⟨l₃, hl3⟩ : ∃ k, k = (L * (b - a) + S * (l + a * b)) / D := ⟨_, rfl⟩
  have kl : k₃ ≤ l₃ := by rw [hk3, hl3]; exact div_le_div_of_nonneg_right (by have := mul_pos S0 l1; linarith) D0.le
  have k3b : k₃ * (1 / b) < 1 := by
    rw [mul_one_div, div_lt_one b0, hk3, div_lt_iff₀ D0]
    have : 0 < (a * L - S) * (1 + b ^ 2) := mul_pos (by linarith) B1
    rw [hD]; linarith
  have l3b : l₃ * (1 / b) < Q := by rw [mul_one_div, div_lt_iff₀ b0, hl3, div_lt_iff₀ D0]; exact u1
  obtain ⟨w, hw⟩ : ∃ w, w = (b * s - 1) / (b + s) := ⟨_, rfl⟩
  have w1 : w < s := by rw [hw, div_lt_iff₀ bs0]; have : 0 < s * s := by positivity
                        linarith
  have wb : w * (1 / b) < 1 := by rw [mul_one_div, div_lt_one b0, hw, div_lt_iff₀ bs0]; have : 0 < b * b := by positivity
                                  linarith
  have bs1 : 1 < b * s := by rw [bsB]; have := mul_lt_mul_of_pos_right r1 B0; linarith [g.hB]
  have w0 : 0 < w := by rw [hw]; exact div_pos (by linarith) bs0
  obtain ⟨k₂, hk2⟩ : ∃ k, k = (b - a) / (1 + a * b) := ⟨_, rfl⟩
  have k2s : k₂ < s := by
    rw [hk2, div_lt_iff₀ P0]; have := mul_lt_mul_of_pos_right Q1 d0; linarith
  have k20 : 0 < k₂ := by rw [hk2]; positivity
  have sb1 : s * (1 / b) < 1 := by rw [mul_one_div, div_lt_one b0]; exact sb
  have k2b : k₂ * (1 / b) < 1 := by have := mul_lt_mul_of_pos_right k2s ib; linarith
  obtain ⟨α, hα⟩ : ∃ α, α = max w (max k₂ k₃) := ⟨_, rfl⟩
  have α1 : w ≤ α := by rw [hα]; exact le_max_left _ _
  have α2 : k₂ ≤ α := by rw [hα]; exact (le_max_left _ _).trans (le_max_right _ _)
  have α3 : k₃ ≤ α := by rw [hα]; exact (le_max_right _ _).trans (le_max_right _ _)
  have αb : α * (1 / b) < 1 := by rw [hα]; exact max_lt' wb (max_lt' k2b k3b)
  have Qab : Q / a * (1 / b) < Q := by
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; have := mul_lt_mul_of_pos_left ab1 Q0; linarith
  have g2 : (1 - b * s) / (b + s) ≤ 1 / b := by
    have : (1 - b * s) / (b + s) < 0 := div_neg_of_neg_of_pos (by linarith) bs0
    linarith
  rcases hz with hz | hz
  · obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = -z := ⟨_, rfl⟩
    have zζ : z = -ζ := by rw [hζ]; ring
    have sζ : s < ζ := by linarith
    have ζ0 : 0 < ζ := by linarith
    have iζ : 0 < 1 / ζ := by positivity
    have R' : y * (ζ * (1 + a * b) - (b - a)) = l + a * b + ζ * (b - a) := by unfold Rel at Ryz; rw [zζ] at Ryz; rw [hl]; linear_combination (-1 : ℝ) * Ryz
    have c0 : 0 < ζ * (1 + a * b) - (b - a) := by have := mul_lt_mul_of_pos_right (k2s.trans sζ) P0; rw [hk2, div_mul_cancel₀ _ P0.ne'] at this; linarith
    have l3ζ : l₃ < ζ := by
      rw [hl3, div_lt_iff₀ D0]
      have i1 := mul_lt_mul_of_pos_right hy.2 c0
      have i2 : s * (1 + a ^ 2) * y * (ζ * (1 + a * b) - (b - a)) = S * (l + a * b + ζ * (b - a)) := by rw [← R', hS]; ring
      rw [hD]; linarith
    have Qaζ : Q / a < ζ := by
      rw [div_lt_iff₀ a0]
      refine lt_of_mul_lt_mul_right (?_ : _ * (1 + b ^ 2) < _ * (1 + b ^ 2)) B1.le
      have i1 := mul_lt_mul_of_pos_right hy.1 c0
      rw [R'] at i1; rw [Qb]; linarith
    obtain ⟨β, hβ⟩ : ∃ β, β = max s (max k₂ (max l₃ (Q / a))) := ⟨_, rfl⟩
    have β1 : s ≤ β := by rw [hβ]; exact le_max_left _ _
    have β2 : k₂ ≤ β := by rw [hβ]; exact (le_max_left _ _).trans (le_max_right _ _)
    have β3 : l₃ ≤ β := by rw [hβ]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have β4 : Q / a ≤ β := by rw [hβ]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have βζ : β < ζ := by rw [hβ]; exact max_lt sζ (max_lt (k2s.trans sζ) (max_lt l3ζ Qaζ))
    have αζ : α < ζ := by rw [hα]; exact max_lt (w1.trans sζ) (max_lt (k2s.trans sζ) (kl.trans_lt l3ζ))
    have f2 : Q / z = -(Q / ζ) := by rw [zζ, div_neg]
    have Qζ : 0 < Q / ζ := by positivity
    have lt : ∀ q, q < ζ → q * (Q / ζ) < Q := fun q h => by rw [mul_div_assoc', div_lt_iff₀ ζ0]; have := mul_lt_mul_of_pos_right h Q0; linarith
    exact hk.three hQ' (D₁ := D) (by rw [L', ← hS]; exact hD) a0 ab s0 D0 (α := α) (β := β) (γ := 1 / b) (δ := Q / ζ) (w0.le.trans α1) ib.le Qζ.le le_rfl g2 (by rw [← hw]; exact α1) (by rw [← hk2]; exact α2) (by rw [L', ← hS, ← hk3]; exact α3)
      β1 (by rw [← hk2]; exact β2) (by rw [L', ← hS, ← hl, ← hl3]; exact β3) β4 (by rw [f2]; linarith) (by rw [f2, neg_neg]) αb (lt _ αζ) (by rw [hβ]; exact max_lt' (by linarith) (max_lt' (by linarith) (max_lt' l3b Qab))) (lt _ βζ)
  · have z1 : 0 < z := by linarith
    have Qz : 0 < Q / z := by positivity
    have Qzb : Q / z * (1 / b) < Q := by
      rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
      have i1 : 1 < z * b := by have := mul_lt_mul_of_pos_right hz b0; linarith
      have := mul_lt_mul_of_pos_left i1 Q0; linarith
    obtain ⟨β, hβ⟩ : ∃ β, β = max s (max k₂ (max l₃ (max (Q / a) (Q / z)))) := ⟨_, rfl⟩
    have β1 : s ≤ β := by rw [hβ]; exact le_max_left _ _
    have β2 : k₂ ≤ β := by rw [hβ]; exact (le_max_left _ _).trans (le_max_right _ _)
    have β3 : l₃ ≤ β := by rw [hβ]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have β4 : Q / a ≤ β := by rw [hβ]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have β5 : Q / z ≤ β := by rw [hβ]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact hk.three hQ' (D₁ := D) (by rw [L', ← hS]; exact hD) a0 ab s0 D0 (α := α) (β := β) (γ := 1 / b) (δ := 0) (w0.le.trans α1) ib.le le_rfl le_rfl g2 (by rw [← hw]; exact α1) (by rw [← hk2]; exact α2) (by rw [L', ← hS, ← hk3]; exact α3)
      β1 (by rw [← hk2]; exact β2) (by rw [L', ← hS, ← hl, ← hl3]; exact β3) β4 β5 (by linarith) αb (by rw [mul_zero]; exact Q0) (by rw [hβ]; exact max_lt' (by linarith) (max_lt' (by linarith) (max_lt' l3b (max_lt' Qab Qzb)))) (by rw [mul_zero]; exact Q0)

end ConicBlockers
