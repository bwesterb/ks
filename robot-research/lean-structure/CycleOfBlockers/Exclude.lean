import CycleOfBlockers.Last

/-! # Type 12 (064zzb §5, and the theorem) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace CycleOfBlockers

variable {b u a T n l : ℝ}

/-- `C, E` for `1 < l g` (064zzb (4), (5)). -/
theorem Cy.ceFar (h : Cy b u a T n l) {R d g w q L Z U Δ J V : ℝ} (hR : R = b ^ 2) (hT : T = -d) (m : Mid R u a d n g w q L Z U Δ J V) (l0 : 0 < l) (lg : 1 < l * g) (a0 : 0 < a) (D0 : 0 < 1 + a ^ 2 - R * n * a) (c4 : ∀ H, g = a * H → R * a * d * H ^ 2 < Z) (c5 : R * (u * n) * Z * g * l < Z * J * l ^ 2 + U * Δ) : False := by
  obtain ⟨⟨n0, w0, nd, nu, uw, au⟩, ⟨L1, Z0, U0, Δ0, J1, q1, qV⟩, ⟨N1, N2, N3, N4⟩, E1, E2, E3, E4, E5⟩ := m.facts
  have u0 := m.u0; have R0 := m.R0; have d0 := m.d0; have g0 := m.g0
  obtain ⟨H, hH, H1, Hd, gH, HL, HU⟩ := m.axis a0
  have c4 := c4 H gH
  have H0 : 0 < H := by linarith
  have L0 : 0 < L := by linarith
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have R1 : 0 < 1 + R := by linarith
  have gu : g < u := by rw [m.hg]; linarith
  have lu : 1 < l * u := by have := mul_lt_mul_of_pos_left gu l0; linarith
  have δ0 : 0 < n - d := by linarith
  have t1 : T / l = -(d / l) := by rw [hT, neg_div]
  have t2 : L * (u + T) / l = L * g / l := by rw [m.hg, hT]; congr 2
  have t3 : L * (n + T) / l = L * (n - d) / l := by rw [hT]; congr 2
  have P0 : 0 < L / l ^ 2 := by positivity
  have Lg : 0 < L * g / l := by positivity
  have Lδ : 0 < L * (n - d) / l := by positivity
  have dl : 0 < d / l := by positivity
  have n1 : 0 < u * n * Z / U := by positivity
  have z0 : 0 < Z / Δ := by positivity
  have q' : q = 1 - b ^ 2 * (n * T) := by rw [m.hq, hT, ← hR]; ring
  have Δ' : Δ = 1 + u * (u - b ^ 2 * T) := by rw [m.hΔ, m.hw, hT, ← hR]; ring
  obtain ⟨B, hB⟩ : ∃ B, B = (Z + L * g / l) / Δ := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  have ZB : Z / Δ ≤ B := by rw [hB]; exact div_le_div_of_nonneg_right (by linarith) Δ0.le
  have DB : (-(u * n * Z) + L * (n - d) / l) / U ≤ B := by
    rw [hB, div_le_div_iff₀ U0 Δ0]
    have i1 : 0 < g * U - (n - d) * Δ := by
      refine pos_of_mul_pos_right (?_ : 0 < (1 + R) * _) R1.le
      have e1 : (1 + R) * (g * U - (n - d) * Δ) = g * ((1 + R) * U - Δ) := by linear_combination (-Δ) * N3
      have i2 : (1 + R) * U - Δ = R * Z := by
        have eu : u = (1 + R) * n - R * d := by rw [m.hn, m.hw]; ring
        rw [m.hU, m.hq, m.hZ, m.hL, m.hΔ, ← m.hn, eu]; ring
      rw [e1, i2]; positivity
    have i3 : 0 < L / l * (g * U - (n - d) * Δ) := by positivity
    have i4 : L / l * (g * U - (n - d) * Δ) = L * g / l * U - L * (n - d) / l * Δ := by ring
    have : 0 < u * n * Z * Δ := by positivity
    have : 0 < Z * U := by positivity
    linarith
  have k1 : u * n * Z / U * (Z / Δ) * b ^ 2 < Z := by
    refine qq U0 Δ0 ?_; rw [← hR]; have : 0 < Z * (L * J) := by positivity
    rw [← N1] at this; linarith
  have k2 : u * n * Z / U * H * b ^ 2 < Z := by
    rw [← hR, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ U0]
    have i1 : 0 < U - R * (u * n) * H := pos_of_mul_pos_right (by rw [HU]; positivity) A0.le
    have := mul_pos Z0 i1; linarith
  have k3 : u * n * Z / U * B * b ^ 2 < Z + L / l ^ 2 := by
    rw [hB]; refine qq U0 Δ0 ?_; rw [← hR]
    have i1 : (Z + L / l ^ 2) * (U * Δ) - u * n * Z * (Z + L * g / l) * R = L / l ^ 2 * (Z * J * l ^ 2 + U * Δ - R * (u * n) * Z * g * l) := by
      have : Z * (U * Δ) = Z * (L * J) + R * (u * n) * Z * Z := by rw [← N1]; ring
      have : (Z + L / l ^ 2) * (U * Δ) = Z * (L * J) + R * (u * n) * Z * Z + L / l ^ 2 * (U * Δ) := by rw [← this]; ring
      rw [this]; field_simp; ring
    have i2 : 0 < L / l ^ 2 * (Z * J * l ^ 2 + U * Δ - R * (u * n) * Z * g * l) := mul_pos P0 (by linarith)
    rw [← i1] at i2; linarith
  have k4 : d / l * B * b ^ 2 < Z + L / l ^ 2 := by
    rw [hB]; refine qq l0 Δ0 ?_; rw [← hR]
    have e1 : (Z + L / l ^ 2) * (l * Δ) - d * (Z + L * g / l) * R = Z / l * (Δ * l ^ 2 + L - R * d * l) := by
      have : L * Δ - R * d * (L * g) = L * Z := by linear_combination L * E1
      field_simp; linear_combination this
    have i1 : 0 < Δ * l ^ 2 + L - R * d * l := by
      have e2 : Δ * l ^ 2 + L - R * d * l = L * l ^ 2 + L + R * d * l * (l * u - 1) := by rw [m.hΔ, m.hL, m.hw]; ring
      rw [e2]; have : 0 < R * d * l * (l * u - 1) := mul_pos (by have := m.d0; positivity) (by linarith)
      positivity
    have := mul_pos (by positivity : 0 < Z / l) i1
    rw [← e1] at this; linarith
  have k5 : d / l * H * b ^ 2 < Z + L / l ^ 2 := by
    have i1 : R * d * H < Z * l := by
      refine lt_of_mul_lt_mul_right (?_ : _ * g < _ * g) g0.le
      have := mul_lt_mul_of_pos_left lg Z0
      have e : R * d * H * g = R * a * d * H ^ 2 := by rw [gH]; ring
      rw [e]; linarith
    have : d / l * H * b ^ 2 < Z := by rw [← hR, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ l0]; linarith
    linarith
  have e3 : -(u * n * Z / U) ≤ (-(u * n * Z) + L * (n - d) / l) / U := by rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) U0.le
  have l1 := le_max_left (Z / Δ) H; have l2 := le_max_right (Z / Δ) H
  have l3 := le_max_left B H; have l4 := le_max_right B H
  have l5 := le_max_left (u * n * Z / U) (d / l); have l6 := le_max_right (u * n * Z / U) (d / l)
  have sw : ∀ {x y c N : ℝ}, x * y * c < N → y * (x * c) < N := fun h => by linarith
  have mm : ∀ {x y z c N : ℝ}, x * y * c < N → x * z * c < N → x * max y z * c < N := fun {x y z c N} h1 h2 => by
    rw [show x * max y z * c = max y z * (x * c) by ring]; exact max_lt' (sw h1) (sw h2)
  have mn : ∀ {x x' y c N : ℝ}, x * y * c < N → x' * y * c < N → max x x' * y * c < N := fun {x x' y c N} h1 h2 => by
    rw [mul_assoc]; exact max_lt' (by rw [← mul_assoc]; exact h1) (by rw [← mul_assoc]; exact h2)
  have k6 : d / l * (Z / Δ) * b ^ 2 < Z + L / l ^ 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ZB dl.le) (by positivity)) k4
  exact h.ce (Z := Z) q' m.hL (by rw [m.hZ, ← hR, hT]; ring) m.hU Δ' hH U0.ne' Δ0.ne' (max (Z / Δ) H) (u * n * Z / U) (max B H) (max (u * n * Z / U) (d / l)) (by linarith) (by linarith) n1.le (by rw [t1]; linarith) (by rw [t1]; linarith) (by linarith) l1 (by rw [t2, ← hB]; linarith) (by rw [t2, ← hB]; exact l3) (by rw [neg_div]) (by rw [neg_div]; linarith) (by rw [t3]; linarith) (by rw [t3]; linarith)
    (by linarith) l2 (by linarith) l4 (mm k1 k2) (mn (mm k3 (by linarith)) (mm k4 k5)) (mm k3 (by linarith)) (mn (mm (by linarith) (by linarith)) (mm k6 k5))

/-- 064zzb §5, positive `l` outside (1). -/
theorem Cy.far (h : Cy b u a T n l) {R d g w q L Z U Δ J V : ℝ} (hR : R = b ^ 2) (hT : T = -d) (m : Mid R u a d n g w q L Z U Δ J V) (l0 : 0 < l) (lg : 1 < l * g) (a0 : 0 < a) : False := by
  obtain ⟨⟨n0, w0, nd, nu, uw, au⟩, ⟨L1, Z0, U0, Δ0, J1, q1, qV⟩, ⟨N1, N2, N3, N4⟩, E1, E2, E3, E4, E5⟩ := m.facts
  have u0 := m.u0; have R0 := m.R0; have d0 := m.d0; have g0 := m.g0
  obtain ⟨H, hH, H1, Hd, gH, HL, HU⟩ := m.axis a0
  have H0 : 0 < H := by linarith
  have L0 : 0 < L := by linarith
  have J0 : 0 < J := by linarith
  have V0 : 0 < V := by linarith
  have R1 : 0 < 1 + R := by linarith
  have gu : g < u := by rw [m.hg]; linarith
  have lu : 1 < l * u := by have := mul_lt_mul_of_pos_left gu l0; linarith
  have uniq : ∀ H', g = a * H' → H' = H := fun H' e => mul_left_cancel₀ a0.ne' (by rw [← e, gH])
  have LZ : L ≤ Z := by rw [m.hZ]; have : 0 < R * d ^ 2 := by positivity
                        linarith
  have H2L : H ^ 2 ≤ L := by
    have : H ^ 2 * 1 ≤ H ^ 2 * (1 + a ^ 2) := mul_le_mul_of_nonneg_left (by have := sq_nonneg a; linarith) (sq_nonneg H)
    linarith
  rcases le_or_gt (R * n * a) 1 with c | c
  · refine h.ceFar hR hT m l0 lg a0 (by have : 0 < a ^ 2 := (by positivity); linarith) ?_ ?_
    · intro H' e; rw [uniq H' e]
      have i1 : R * a * d < 1 := by have := mul_lt_mul_of_pos_left nd (by positivity : 0 < R * a); linarith
      have := mul_lt_mul_of_pos_right i1 (by positivity : 0 < H ^ 2); linarith
    · -- discriminant
      have J4 : H ^ 2 < 4 * J := by
        have i0 : 1 + n ^ 2 * (1 + R) = J := by rw [m.hJ, ← m.hn]; ring
        rcases le_or_gt R 3 with r | r
        · have i1 : u ^ 2 ≤ (1 + R) * ((1 + R) * n ^ 2) := by
            have : (1 + R) * ((1 + R) * n ^ 2) = w ^ 2 := by rw [← m.hn]; ring
            rw [this]; exact pow_le_pow_left₀ u0.le uw.le 2
          have i2 : (1 + R) * ((1 + R) * n ^ 2) ≤ 4 * ((1 + R) * n ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          rw [m.hL] at H2L; linarith
        · have i1 : a * d < 1 / 3 := by
            have := mul_lt_mul_of_pos_left nd (by positivity : 0 < R * a)
            have i2 : 3 * (a * d) < R * (a * d) := mul_lt_mul_of_pos_right r (by positivity)
            linarith
          have i3 : H < 4 / 3 := by rw [Hd]; linarith
          have := mul_lt_mul i3 i3.le H0 (by norm_num); linarith
      have i1 : R * (u * n) * g ≤ u * H := by rw [gH]; have := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ u * H); linarith
      have i2 : R * (u * n) * Z * g * l ≤ u * H * (Z * l) := by have := mul_le_mul_of_nonneg_right i1 (by positivity : 0 ≤ Z * l); linarith
      have UZ : Z < U := by have : 0 < R * d * (n - d) := mul_pos (by positivity) (by linarith)
                            linarith
      have Δu : u ^ 2 < Δ := by rw [m.hΔ]; have := mul_lt_mul_of_pos_left uw u0; linarith
      have i3 : Z * u ^ 2 < U * Δ := mul_lt_mul UZ Δu.le (by positivity) U0.le
      have i4 := mul_lt_mul_of_pos_right J4 (by positivity : 0 < Z * l ^ 2)
      have i5 : 0 ≤ Z * (H * l / 2 - u) ^ 2 := by positivity
      linarith
  · by_cases cA : n * (q * l + u) < V * (l * u - 1)
    · have V' : V = 1 + b ^ 2 * n ^ 2 := by rw [m.hV, ← hR]
      have q' : q = 1 - b ^ 2 * (n * T) := by rw [m.hq, hT, ← hR]; ring
      have nuu : n * (1 / u) < 1 := by rw [mul_one_div, div_lt_one u0]; exact nu
      have k2 : n * (q / u) < V := by
        have : n * (q / u) = n * (1 / u) * q := by ring
        rw [this]; have := mul_lt_mul_of_pos_right nuu (by linarith : 0 < q); linarith
      have k3 : n * (1 / a) < V := by rw [mul_one_div, div_lt_iff₀ a0, m.hV]; have := mul_lt_mul_of_pos_right c n0; linarith
      exact h.adPos q' V' u0 a0 (by linarith) l0 lu n0.le le_rfl (Or.inl (by linarith)) (by linarith) k2 k3 (by have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right q1 l0) n0; linarith) cA
    push Not at cA
    -- (6)
    have six : R * (l * g - 1) * J ≤ Δ := by
      have e1 : Δ - R * (l * g - 1) * J = (1 + R) * (n * (q * l + u) - V * (l * u - 1)) := by
        have e2 : q = J - n * u := by linarith
        have e3 : V = J - n ^ 2 := by linarith
        have e4 : R * g = (1 + R) * (u - n) := N4.symm
        have e5 : (1 + R) * J = 1 + R + w ^ 2 := by rw [m.hJ, ← m.hn]; ring
        have eJ : J = 1 + (1 + R) * n ^ 2 := by rw [m.hJ, ← m.hn]; ring
        have : R * (l * g - 1) * J = l * (R * g) * J - R * J := by ring
        rw [this, e4, e2, e3, m.hΔ, ← m.hn]; rw [← m.hn] at e5; linear_combination (-1 : ℝ) * e5 + R * eJ
      have : 0 ≤ (1 + R) * (n * (q * l + u) - V * (l * u - 1)) := mul_nonneg R1.le (by linarith)
      linarith
    have lg0 : 0 < l * g - 1 := by linarith
    have ΔR : Δ < (1 + R) * Z := by
      have e : (1 + R) * Z - Δ = R * (1 + u * (u - d) + d ^ 2 + R * d ^ 2) := by rw [m.hZ, m.hΔ, m.hL, m.hw]; ring
      have : 0 < R * (1 + u * (u - d) + d ^ 2 + R * d ^ 2) := mul_pos R0 (by have : 0 < u * (u - d) := mul_pos u0 (by linarith)
                                                                             positivity)
      linarith
    have condA : J * (l * g - 1) < u * w * Z := by
      refine lt_of_mul_lt_mul_left (?_ : R * _ < R * _) R0.le
      have i1 : 1 + R < R * (u * w) := by
        have : R * (u * w) = (1 + R) * (R * n * u) := by rw [← m.hn]; ring
        rw [this]; have i2 : 1 < R * n * u := by have := mul_lt_mul_of_pos_left au (by positivity : 0 < R * n); linarith
        have := mul_lt_mul_of_pos_left i2 R1; linarith
      have := mul_lt_mul_of_pos_right i1 Z0; linarith
    have condB : d * Δ * l < L * Z → 0 < (1 + R) * Z * L + R * (l * g - 1) * (Z - d * Δ * l) := fun k => by
      have r1 : R * (l * g - 1) < 1 + R := by
        refine lt_of_mul_lt_mul_right (?_ : _ * J < _ * J) J0.le
        have : Δ < (1 + R) * J := by
          have e5 : (1 + R) * J = 1 + R + w ^ 2 := by rw [m.hJ, ← m.hn]; ring
          rw [e5, m.hΔ]; have := mul_lt_mul_of_pos_right uw w0; linarith
        linarith
      have i1 : 0 < R * (l * g - 1) := mul_pos R0 lg0
      have i2 := mul_lt_mul_of_pos_left k i1
      have i3 := mul_lt_mul_of_pos_right r1 (by positivity : 0 < L * Z)
      have : 0 < R * (l * g - 1) * Z := by positivity
      linarith
    rcases lt_or_ge a (R * n) with c' | c'
    · by_cases cB : 1 + a * u < (w - a) * l
      · exact h.bdMid hR hT m l0 lg (Or.inr ⟨a0, c', cB⟩)
      push Not at cB
      refine h.abcMid hR hT m (by linarith) condA (condB ?_)
      have e1 : w - a = d * (1 + a ^ 2 + R) := by rw [m.hw]; linear_combination (-1 : ℝ) * m.hd
      have D0 : 0 < 1 + a ^ 2 + R := by positivity
      refine lt_of_mul_lt_mul_right (?_ : _ * (1 + a ^ 2 + R) < _ * (1 + a ^ 2 + R)) D0.le
      have i1 : d * Δ * l * (1 + a ^ 2 + R) ≤ (1 + a * u) * Δ := by
        rw [e1] at cB; have := mul_le_mul_of_nonneg_right cB Δ0.le; linarith
      have i2 : 1 + a * u < L := by rw [m.hL]; have := mul_lt_mul_of_pos_right au u0; linarith
      have i3 := mul_lt_mul_of_pos_right i2 Δ0
      have i4 := mul_lt_mul_of_pos_left ΔR L0
      have : 0 < L * Z * a ^ 2 := by positivity
      linarith
    · have a1 : 1 < a ^ 2 := by have := mul_le_mul_of_nonneg_right c' a0.le; linarith
      by_cases c5 : R * (u * n) * Z * g * l < Z * J * l ^ 2 + U * Δ
      · refine h.ceFar hR hT m l0 lg a0 (by have := mul_le_mul_of_nonneg_right c' a0.le; linarith) ?_ c5
        intro H' e; rw [uniq H' e]
        have i1 : R * d < a := by have := mul_lt_mul_of_pos_left nd R0; linarith
        have i2 := mul_lt_mul_of_pos_right i1 (by positivity : 0 < a * H ^ 2)
        have i3 : a * (a * H ^ 2) = g ^ 2 := by rw [gH]; ring
        have i4 : g ^ 2 < u ^ 2 := pow_lt_pow_left₀ gu g0.le two_ne_zero
        rw [m.hL] at LZ; linarith
      push Not at c5
      refine h.abcMid hR hT m (by linarith) condA (condB ?_)
      have i1 : J * l < R * (u * n) * g := by
        refine lt_of_mul_lt_mul_right (?_ : _ * (Z * l) < _ * (Z * l)) (by positivity)
        have : 0 < U * Δ := by positivity
        linarith
      have i2 : l < R * g := by
        refine lt_of_mul_lt_mul_left (?_ : J * _ < J * _) J0.le
        have : n * u < J := by linarith
        have := mul_lt_mul_of_pos_right this (by positivity : 0 < R * g); linarith
      have i3 : 2 * (R * d) < u := by
        have j1 : (1 + R) * (R * n) ≤ (1 + R) * (u - (1 + a ^ 2) * d) := by
          refine mul_le_mul_of_nonneg_left ?_ R1.le; have := m.hd; linarith
        have j2 : (1 + R) * (R * n) = R * (u + R * d) := by rw [← m.hw, ← m.hn]; ring
        rw [j2] at j1
        have j3 : 2 * d < (1 + a ^ 2) * d := mul_lt_mul_of_pos_right (by linarith) d0
        have j4 := mul_lt_mul_of_pos_left j3 R1
        have : 0 < R ^ 2 * d := by positivity
        linarith
      have i4 : Δ < 2 * Z := by
        have e : Δ = L + u * (R * d) := by rw [m.hΔ, m.hL, m.hw]; ring
        have := mul_lt_mul_of_pos_left i3 u0
        have : u ^ 2 < L := by rw [m.hL]; linarith
        rw [e]; linarith
      have i5 := mul_lt_mul_of_pos_left i2 (by positivity : 0 < d * Δ)
      have i6 := mul_lt_mul_of_pos_right i3 (by positivity : 0 < g * Δ)
      have i7 := mul_lt_mul_of_pos_left i4 (by positivity : 0 < u * g)
      have i8 : u * g < L := by rw [m.hL]; have := mul_lt_mul_of_pos_left gu u0; linarith
      have i9 := mul_lt_mul_of_pos_right i8 Z0
      linarith

/-- **`T < 0 < u + T`**. -/
theorem Cy.middle (h : Cy b u a T n l) (u0 : 0 < u) (T0 : T < 0) (g0 : 0 < u + T) : False := by
  obtain ⟨hb, an, ht, hn, ⟨-, -, -, ln⟩, -⟩ := id h
  have m : Mid (b ^ 2) u a (-T) n (u + T) (u + b ^ 2 * -T) (1 + b ^ 2 * (n * -T)) (1 + u ^ 2) (1 + u ^ 2 + b ^ 2 * (-T) ^ 2) (u ^ 2 + (1 + b ^ 2 * (n * -T))) (1 + u * (u + b ^ 2 * -T)) (1 + n * (u + b ^ 2 * -T)) (1 + b ^ 2 * n ^ 2) :=
    ⟨by positivity, u0, by linarith, g0, by ring, by linarith, rfl, by linarith, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hT : T = -(-T) := by ring
  have near := fun c => h.abcNear rfl hT m c
  obtain ⟨⟨n0, w0, nd, nu, uw, au⟩, -⟩ := m.facts
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have ga : (u + T) * (1 + a ^ 2) = a * (1 + a * u) := by linear_combination ht
  have neg : a < 0 → 1 < -a * u := fun a0 => by
    by_contra c; push Not at c
    have : a * (1 + a * u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg a0.le (by linarith)
    have := mul_pos g0 A0; linarith
  rcases lt_or_gt_of_ne ln with l0 | l0
  · obtain ⟨p, hp⟩ : ∃ p, p = -l := ⟨_, rfl⟩
    have lp : l = -p := by rw [hp]; ring
    subst lp
    have p0 : 0 < p := by linarith
    rcases lt_or_gt_of_ne an with a0 | a0
    · exact h.adMid rfl hT m p0 (Or.inl ⟨a0, neg a0⟩)
    · rcases le_or_gt (p * (1 + a * u)) (u - a) with c | c
      · exact near (Or.inr ⟨l0, a0, by rw [neg_neg]; exact c⟩)
      · rcases lt_or_ge n (a * (1 + b ^ 2 * n ^ 2)) with c' | c'
        · exact h.adMid rfl hT m p0 (Or.inr ⟨a0, c, c'⟩)
        · exact h.ceNeg rfl hT m p0 a0 c c'
  · rcases le_or_gt (l * (u + T)) 1 with c | c
    · exact near (Or.inl ⟨l0, c⟩)
    · rcases lt_or_gt_of_ne an with a0 | a0
      · refine h.bdMid rfl hT m l0 c (Or.inl ⟨a0, ?_⟩)
        -- `a T > 1`
        have i1 : a * T * (1 + a ^ 2) = 1 + a ^ 2 - (1 + a * u) := by linear_combination a * ht
        have i2 : 1 < a * T := by
          refine lt_of_mul_lt_mul_right (?_ : _ * (1 + a ^ 2) < _ * (1 + a ^ 2)) A0.le
          rw [i1]; have := neg a0; linarith
        have := mul_lt_mul_of_pos_left nd (neg_pos.2 a0); linarith
      · exact h.far rfl hT m l0 c a0

/-- **064zzb**: type 12 does not occur. -/
theorem type_twelve {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 3)) (rB : R x (z 1) (z 2) (z 3)) (rC : R x (z 2) (z 0) (z 4)) : False := by
  obtain ⟨y, b, p, q, d, e, f, a, same, k', hb, hd, a0, eq, y0, y1, y2, y3, y4, fA, fB, fC⟩ := front k rA
  have rB' := (same _ _ _).2 rB
  have rC' := (same _ _ _).2 rC
  unfold R at rB' rC'
  rw [y1, y2, y3, ip3, ip3, ip3, ip3] at rB'
  rw [y2, y0, y4, ip3, ip3, ip3, ip3] at rC'
  have q0 : q ≠ 0 := by
    rintro rfl
    have pb : p = b := by refine mul_left_cancel₀ hb.ne' ?_; linarith
    exact k'.sys.rays.not_parallel (z 1) (z 2) (k'.inj _ _ (by decide)) 1 (by rw [y1, y2, pb, one_smul])
  by_cases p0 : p = 0
  · have k2 := k.perm (pat' := single) (σ := ![0, 2, 1, 4, 3]) (τ := ![0, 2, 1]) (by decide) (by decide) (by decide) (by decide)
    refine SecondInterior.type_three k2 ?_ rC rB
    change R x (z 0) (z 2) (z 1)
    rw [← same]; unfold R; rw [y0, y1, y2, ip3, ip3, ip3, ip3, p0]; ring
  obtain ⟨u, hu⟩ : ∃ u, u = p / q := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 1 / (b * q) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = d / b := ⟨_, rfl⟩
  have eT : b * T * q = 1 := by rw [hT]; field_simp
  have eu : u * q = p := by rw [hu]; field_simp
  have en : b * n = d := by rw [hn]; field_simp
  have u0 : u ≠ 0 := by rw [hu]; exact div_ne_zero p0 q0
  have T0 : T ≠ 0 := by rw [hT]; exact one_div_ne_zero (mul_ne_zero hb.ne' q0)
  have n0 : n ≠ 0 := by rw [hn]; exact div_ne_zero hd.ne' hb.ne'
  have ht : T * (1 + a ^ 2) = a - u := by rw [hT, hu]; field_simp; linarith
  have hn' : (1 + b ^ 2) * n = u - b ^ 2 * T := by rw [hT, hu, hn]; field_simp; linarith
  have g0 : u + T ≠ 0 := by
    have := k'.non 1 2 (by decide); rw [y1, y2, ip3] at this
    intro h0; apply this
    have : 1 * 1 + b * p + 0 * q = b * q * (u + T) := by rw [← eu]; linear_combination (-1 : ℝ) * eT
    rw [this, h0, mul_zero]
  have Δ0 : 1 + u * (u - b ^ 2 * T) ≠ 0 := by
    intro h0
    have k2 := k.perm (pat' := single) (σ := ![2, 1, 0, 3, 4]) (τ := ![2, 1, 0]) (by decide) (by decide) (by decide) (by decide)
    refine PointsBack.type_two k2 ?_ rB rA
    change R x (z 2) (z 1) (z 0)
    rw [← same]; unfold R; rw [y0, y1, y2, ip3, ip3, ip3, ip3]
    rw [← eu]; linear_combination q ^ 2 * h0 + b * T * q * u * b * q * 0 + (b * u * q) * eT
  have L0 : 0 < 1 + u ^ 2 := by positivity
  have CAE : 1 + u ^ 2 = b * T * (u * e + f) := by
    refine mul_right_cancel₀ (pow_ne_zero 2 q0) ?_
    rw [← eu] at rC'; linear_combination rC' - q * (u * e + f) * eT
  have uf : u * f - e ≠ 0 := by
    intro h0
    have e1 : b * f * T = 1 := by refine mul_right_cancel₀ L0.ne' ?_; linear_combination (-1 : ℝ) * CAE + b * T * u * h0
    refine k'.sys.rays.not_parallel (z 2) (z 4) (k'.inj _ _ (by decide)) (f / q) ?_
    rw [y2, y4, smv]; refine v3 ?_ ?_ ?_
    · rw [mul_one, eq_div_iff q0]; refine mul_left_cancel₀ (mul_ne_zero hb.ne' T0) ?_; linarith
    · rw [← eu]; field_simp; linarith
    · field_simp
  obtain ⟨r, hr⟩ : ∃ r, r = (u * f - e) / (1 + u ^ 2) := ⟨_, rfl⟩
  have r0 : r ≠ 0 := by rw [hr]; exact div_ne_zero uf L0.ne'
  have rU : r * (1 + u ^ 2) = u * f - e := by rw [hr]; field_simp
  obtain ⟨l, hl⟩ : ∃ l, l = f / r - u := ⟨_, rfl⟩
  have rl : r * l = f - r * u := by rw [hl]; field_simp
  have E1 : r * (b * (l * T)) = 1 := by
    refine mul_right_cancel₀ L0.ne' ?_
    have e1 : r * (b * (l * T)) * (1 + u ^ 2) = b * T * ((r * l) * (1 + u ^ 2)) := by ring
    rw [e1, rl]; linear_combination (-1 : ℝ) * CAE - b * T * u * rU
  have E2 : r * (l * u - 1) = e := by linear_combination u * rl - rU
  have E3 : r * (l + u) = f := by linear_combination rl
  have l0 : l ≠ 0 := by rintro rfl; rw [zero_mul, mul_zero, mul_zero] at E1; exact zero_ne_one E1
  obtain ⟨w, k2, w5, w3⟩ := FirstTypes.rescale k' (fun i => if i = 2 then 1 / q else if i = 4 then 1 / r else 1) (fun i => by split_ifs; exacts [one_div_ne_zero q0, one_div_ne_zero r0, one_ne_zero])
  have h : Cy b u a T n l := by
    refine ⟨hb, a0, ht, hn', ⟨u0, T0, n0, l0⟩, V, w, F, t₀, z, ax, k2, ?_, ?_, ?_, ?_, ?_, by rw [w3]; exact fA, by rw [w3]; exact fB, by rw [w3]; exact fC⟩
    · rw [w5]; simp [y0]
    · rw [w5]; simp [y1]
    · rw [w5]; simp only [ite_true, y2, smv]; exact v3 (by rw [mul_one, div_eq_iff q0]; linarith) (by rw [← eu]; field_simp) (by field_simp)
    · rw [w5, y3]; simp only [show ¬(3 : Fin 5) = 2 by decide, show ¬(3 : Fin 5) = 4 by decide, ite_false, one_smul, en]
    · rw [w5, y4]; simp only [show ¬(4 : Fin 5) = 2 by decide, ite_false, ite_true, smv]; exact v3 (by rw [mul_one, div_eq_iff r0]; linarith) (by rw [← E2]; field_simp) (by rw [← E3]; field_simp)
  have fin : ∀ {u a T n l : ℝ}, Cy b u a T n l → 0 < u → u + T ≠ 0 → 1 + u * (u - b ^ 2 * T) ≠ 0 → False := fun {u a T n l} h u0 g0 Δ0 => by
    obtain ⟨-, -, -, -, ⟨-, T0, n0, -⟩, -⟩ := id h
    rcases lt_or_gt_of_ne g0 with g | g
    · exact h.low u0 g
    rcases lt_or_gt_of_ne T0 with T1 | T1
    · exact h.middle u0 T1 g
    rcases lt_or_gt_of_ne n0 with n1 | n1
    · exact h.back u0 T1 n1 Δ0
    · exact h.front u0 T1 n1
  rcases lt_or_gt_of_ne u0 with u1 | u1
  · exact fin h.mirror (neg_pos.2 u1) (fun h0 => g0 (by linarith)) (fun h0 => Δ0 (by linarith))
  · exact fin h u1 g0 Δ0

end CycleOfBlockers
