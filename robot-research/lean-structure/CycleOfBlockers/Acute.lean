import CycleOfBlockers.Positive

/-! # Type 12 with `T > 0`, `n > 0` (064zx) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace CycleOfBlockers

variable {b u a T n l : ℝ}

set_option maxHeartbeats 1600000 in
/-- **`0 < n`, `0 < T`** (064zx). -/
theorem Cy.front (h : Cy b u a T n l) (u0 : 0 < u) (T0 : 0 < T) (n0 : 0 < n) : False := by
  obtain ⟨hb, -, ht, hn, ⟨-, -, -, l0⟩, -⟩ := id h
  have four := BothInteriors.four ht
  obtain ⟨ua, ga, H, hH, H0, H1, -⟩ := axisC ht u0 T0
  obtain ⟨R, hR⟩ : ∃ R, R = b ^ 2 := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have R1 : 0 < 1 + R := by linarith
  have a0 : 0 < a := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = u - R * T := ⟨_, rfl⟩
  have hn' : (1 + R) * n = w := by rw [hw, hR]; linarith
  have eu : u = (1 + R) * n + R * T := by linarith
  have w0 : 0 < w := by rw [← hn']; positivity
  obtain ⟨g, hg⟩ : ∃ g, g = u + T := ⟨_, rfl⟩
  have g0 : 0 < g := by linarith
  have RT : 0 < R * T := by positivity
  have wu : w < u := by linarith
  have nw : n < w := by rw [← hn']; have : 0 < R * n := by positivity
                        linarith
  have gw : (1 + R) * T = g - w := by rw [hg, hw]; ring
  have gn : (1 + R) * (T + n) = g := by rw [hg]; linarith
  have Tg : 4 * (T * g) ≤ 1 := by rw [hg]; exact four
  have wT : 4 * (w * T) ≤ 1 := by have := mul_lt_mul_of_pos_right (by linarith : w < g) T0; linarith
  have RnT : 4 * (R * (n * T)) ≤ 1 := by
    have : (1 + R) * n * T * 1 = R * (n * T) + n * T := by ring
    rw [hn'] at this; have : 0 < n * T := by positivity
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - R * (n * T) := ⟨_, rfl⟩
  have q1 : q < 1 := by rw [hq]; have : 0 < R * (n * T) := by positivity
                        linarith
  have q0 : 0 < q := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + R * n ^ 2 := ⟨_, rfl⟩
  have V1 : 1 < V := by rw [hV]; have : 0 < R * n ^ 2 := by positivity
                        linarith
  have q' : q = 1 - b ^ 2 * (n * T) := by rw [hq, hR]
  have V' : V = 1 + b ^ 2 * n ^ 2 := by rw [hV, hR]
  have iu0 : 0 < 1 / u := by positivity
  have ia0 : 0 < 1 / a := by positivity
  have ia : 1 / a ≤ 1 / u := one_div_le_one_div_of_le u0 ua.le
  have qu : q / u ≤ 1 / u := div_le_div_of_nonneg_right q1.le u0.le
  have uiu : u * (1 / u) = 1 := by field_simp
  rcases lt_or_gt_of_ne l0 with l1 | l1
  · obtain ⟨p, hp⟩ : ∃ p, p = -l := ⟨_, rfl⟩
    have lp : l = -p := by rw [hp]; ring
    subst lp
    have p0 : 0 < p := by linarith
    have D0 : 0 < 1 + p * u := by positivity
    have e1 : (-p + u) / (-p * u - 1) = (p - u) / (1 + p * u) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
    have e2 : (q * -p + u) / (-p * u - 1) = (q * p - u) / (1 + p * u) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
    have s1 : (p - u) / (1 + p * u) ≤ 1 / u := by rw [div_le_div_iff₀ D0 u0]; have := sq_nonneg u; linarith
    have s3 : (q * p - u) / (1 + p * u) ≤ (p - u) / (1 + p * u) := div_le_div_of_nonneg_right (by have := mul_lt_mul_of_pos_right q1 p0; linarith) D0.le
    obtain ⟨ν, hν⟩ : ∃ ν, ν = max n (-((q * p - u) / (1 + p * u))) := ⟨_, rfl⟩
    have ν0 : n ≤ ν := by rw [hν]; exact le_max_left _ _
    have ν1 : -((q * p - u) / (1 + p * u)) ≤ ν := by rw [hν]; exact le_max_right _ _
    have k1 : ν * (1 / u) < 1 := by
      have : ν < u := by
        rw [hν, ← neg_div]; refine max_lt (by linarith) ?_; rw [div_lt_iff₀ D0]; have : 0 < q * p := by positivity
        have : 0 < u * (p * u) := by positivity
        linarith
      rw [mul_one_div, div_lt_one u0]; exact this
    exact h.ad q' V' (by have : 0 < p * u := by positivity
                         intro e; linarith) (1 / u) ν (1 / u) ν iu0.le iu0.le (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by have : 0 < q / u := (by positivity); linarith) qu (by rw [e1]; linarith) (by rw [e1]; exact s1) (by rw [e2]; linarith) (by rw [e2]; linarith) (by linarith) ia (by linarith) ia
      k1 (by linarith) (by linarith) (by linarith)
  have un : n < u := by linarith
  by_cases cA : n * (l + u) < V * (l * u - 1)
  · have lu : 1 < l * u := by
      have : 0 < V * (l * u - 1) := lt_trans (by positivity) cA
      linarith [pos_of_mul_pos_right this (by linarith : 0 ≤ V)]
    have nu : n * (1 / u) < 1 := by rw [mul_one_div, div_lt_one u0]; exact un
    have := mul_le_mul_of_nonneg_left qu n0.le
    have := mul_le_mul_of_nonneg_left ia n0.le
    have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right q1 l1) n0
    exact h.adPos q' V' u0 a0 q0 l1 lu n0.le le_rfl (Or.inl (by linarith)) (by linarith) (by linarith) (by linarith) cA (by linarith)
  push Not at cA
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + u ^ 2 := ⟨_, rfl⟩
  have L1 : 1 < L := by rw [hL]; have : 0 < u ^ 2 := by positivity
                        linarith
  have L0 : 0 < L := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = L + R * T ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 1 + u * w := ⟨_, rfl⟩
  have Δ0 : 0 < Δ := by rw [hΔ]; positivity
  obtain ⟨U, hU⟩ : ∃ U, U = u ^ 2 + q := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  obtain ⟨J, hJ⟩ : ∃ J, J = 1 + n * w := ⟨_, rfl⟩
  have J1 : 1 < J := by rw [hJ]; have : 0 < n * w := by positivity
                        linarith
  have J0 : 0 < J := by linarith
  have N1 : U * Δ - R * (u * n) * Z = L * J := by rw [hU, hq, hΔ, hZ, hL, hJ, ← hn', eu]; ring
  have LT : L * g - T * Δ = u * Z := by rw [hZ, hL, hΔ, hw, hg]; ring
  have ZΔ : Z - Δ = R * T * g := by rw [hZ, hL, hΔ, hw, hg]; ring
  have ZJ : (1 + R) * (Z - J) = R * g ^ 2 := by rw [hZ, hL, hJ, hg, ← hn', eu]; ring
  have ZU : Z - U = R * (T * (T + n)) := by rw [hZ, hL, hU, hq]; ring
  have Δ' : Δ = 1 + u * (u - b ^ 2 * T) := by rw [hΔ, hw, hR]
  have b0 : 1 < Z / Δ := by rw [lt_div_iff₀ Δ0]; have : 0 < R * T * g := by positivity
                            linarith
  have lg : 0 < L * (u + T) / l := by positivity
  have P0 : 0 < L / l ^ 2 := by positivity
  by_cases cC : R * (u * n) * Z * g * l < Z * J * l ^ 2 + U * Δ
  · have B1 : Z / Δ < (Z + L * (u + T) / l) / Δ := div_lt_div_of_pos_right (by linarith) Δ0
    have x1 : 0 < T / l := by positivity
    have B2 : T / l ≤ (Z + L * (u + T) / l) / Δ := by
      rw [le_div_iff₀ Δ0, ← hg, (by rw [← LT]; field_simp; ring : Z + L * g / l = T / l * Δ + (Z + u * Z / l))]
      have : 0 < Z + u * Z / l := by positivity
      linarith
    have x4 : 0 < u * n * Z / U := by positivity
    have e1 : -(u * n * Z) / U = -(u * n * Z / U) := neg_div _ _
    have TN : 0 < L * (n + T) / l := by positivity
    have D1 : -(u * n * Z / U) ≤ (-(u * n * Z) + L * (n + T) / l) / U := by rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) U0.le
    have D2 : (-(u * n * Z) + L * (n + T) / l) / U ≤ (Z + L * (u + T) / l) / Δ := by
      rw [div_le_div_iff₀ U0 Δ0, ← hg]
      have i1 : 0 < (g * U - (n + T) * Δ) := by
        refine pos_of_mul_pos_right (?_ : 0 < (1 + R) * _) R1.le
        have : (1 + R) * (g * U - (n + T) * Δ) = g * ((1 + R) * U - Δ) := by linear_combination (-Δ) * gn
        have i2 : (1 + R) * U - Δ = R * Z := by rw [hU, hq, hZ, hL, hΔ, ← hn', eu]; ring
        rw [this, i2]; positivity
      have i3 : 0 < L / l * (g * U - (n + T) * Δ) := by positivity
      have i4 : L / l * (g * U - (n + T) * Δ) = L * g / l * U - L * (n + T) / l * Δ := by ring
      have : 0 < u * n * Z * Δ := by positivity
      have : 0 < Z * U := by positivity
      linarith
    have k1 : u * n * Z / U * (Z / Δ) * b ^ 2 < Z := by
      refine qq U0 Δ0 ?_; rw [← hR]; have : 0 < Z * (L * J) := by positivity
      rw [← N1] at this; linarith
    have k2 : u * n * Z / U * ((Z + L * (u + T) / l) / Δ) * b ^ 2 < Z + L / l ^ 2 := by
      refine qq U0 Δ0 ?_; rw [← hR, ← hg]
      have i1 : (Z + L / l ^ 2) * (U * Δ) - u * n * Z * (Z + L * g / l) * R = L / l ^ 2 * (Z * J * l ^ 2 + U * Δ - R * (u * n) * Z * g * l) := by
        have : Z * (U * Δ) = Z * (L * J) + R * (u * n) * Z * Z := by rw [← N1]; ring
        have : (Z + L / l ^ 2) * (U * Δ) = Z * (L * J) + R * (u * n) * Z * Z + L / l ^ 2 * (U * Δ) := by rw [← this]; ring
        rw [this]; field_simp; ring
      have i2 : 0 < L / l ^ 2 * (Z * J * l ^ 2 + U * Δ - R * (u * n) * Z * g * l) := mul_pos P0 (by linarith)
      rw [← i1] at i2; linarith
    exact h.ce (Z := Z) q' hL (by rw [hZ, hR]) hU Δ' hH U0.ne' Δ0.ne' (Z / Δ) (u * n * Z / U) ((Z + L * (u + T) / l) / Δ) (u * n * Z / U) (by linarith) (by linarith) x4.le (by linarith) B2 (by linarith) le_rfl (by linarith) le_rfl (by rw [e1]) (by rw [e1]; linarith) D1 D2 (by linarith) (by linarith) (by linarith) (by linarith)
      k1 k2 k2 (by linarith)
  push Not at cC
  -- section 3
  obtain ⟨P, hP⟩ : ∃ P, P = 1 / (1 + R) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = R / (1 + R) := ⟨_, rfl⟩
  have P0' : 0 < P := by rw [hP]; positivity
  have K0 : 0 < K := by rw [hK]; positivity
  have PK : P + K = 1 := by rw [hP, hK]; field_simp
  have Pw : P * w = n := by rw [hP, ← hn']; field_simp
  have Kw : K * w = R * n := by rw [hK, ← hn']; field_simp
  have x0 : 0 < u * w := by positivity
  have z0 : 0 < l * g := by positivity
  have PR : P * (1 + R) = 1 := by rw [hP]; field_simp
  have KR : K * (1 + R) = R := by rw [hK]; field_simp
  have h4 : 3 / 4 + P * (u * w) + P * (l * g) ^ 2 ≤ K * (u * w) * (l * g - 1) := by
    have i1 : K * (u * w) * (l * g - 1) = R * (u * n) * (l * g) - R * (u * n) := by rw [show K * (u * w) = u * (K * w) by ring, Kw]; ring
    have i2 : J * l ^ 2 + L * J / Z ≤ R * (u * n) * (l * g) - R * (u * n) := by
      have : J * l ^ 2 + L * J / Z = (Z * J * l ^ 2 + U * Δ) / Z - R * (u * n) := by rw [← N1]; field_simp; ring
      rw [this]; have : (Z * J * l ^ 2 + U * Δ) / Z ≤ R * (u * n) * (l * g) := by rw [div_le_iff₀ Z0]; linarith
      linarith
    have i3 : P * g ^ 2 ≤ J := by
      have e : J - P * g ^ 2 = 1 - T * (g + w) := by
        have : P * g ^ 2 = P * (w + (1 + R) * T) * g := by rw [gw]; ring
        have e2 : P * (w + (1 + R) * T) = n + T := by linear_combination Pw + T * PR
        rw [this, e2, hJ]
        have : n * g = (T + n) * w := by rw [← hn', ← gn]; ring
        linear_combination (-1 : ℝ) * this
      have : 0 ≤ 1 - T * (g + w) := by linarith
      linarith
    have i4 : P * (l * g) ^ 2 ≤ J * l ^ 2 := by have := mul_le_mul_of_nonneg_right i3 (sq_nonneg l); linarith
    have JZ : J ≤ Z := by
      have : 0 < (1 + R) * (Z - J) := by rw [ZJ]; positivity
      linarith [pos_of_mul_pos_right this R1.le]
    have i5 : 3 / 4 + P * (u * w) ≤ L * J / Z := by
      have j1 : J - R * T ^ 2 ≤ L * J / Z := by
        rw [le_div_iff₀ Z0]; have := mul_le_mul_of_nonneg_left JZ (by positivity : 0 ≤ R * T ^ 2); rw [hZ] at this ⊢; linarith
      have j2 : P * (u * w) = n * u := by linear_combination u * Pw
      have j3 : J = 1 + n * u - R * (n * T) := by rw [hJ, hw]; ring
      have j4 : R * (n * T) + R * T ^ 2 ≤ 1 / 4 := by
        have : R * (n * T) + R * T ^ 2 = K * (T * g) := by rw [hK, ← gn]; field_simp; ring
        rw [this]; have := mul_le_mul_of_nonneg_right (by linarith : K ≤ 1) (by positivity : 0 ≤ T * g); linarith
      linarith
    linarith
  have h5 : 1 < l * g → K * (l * g - 1) * (3 / 4 + P * (u * w)) ≤ 5 / 4 * P + P * (u * w) := fun z1 => by
    have j2 : P * (u * w) = n * u := by linear_combination u * Pw
    -- `K (z - 1) (g + n w u) ≤ g (P + n u) + K n w T`
    have i1 : K * (l * g - 1) * (g + n * w * u) ≤ g * (P + n * u) + K * (n * w * T) := by
      have e1 : V * u - n = K * (g + n * w * u) := by
        rw [hV, hK, eq_comm, div_mul_eq_mul_div, div_eq_iff R1.ne', hg, ← hn', eu]; ring
      have e2 : g * (P + n * u) + K * (n * w * T) - K * (l * g - 1) * (g + n * w * u) = g * (n * (l + u) - V * (l * u - 1)) := by
        have : K * (l * g - 1) * (g + n * w * u) = (l * g - 1) * (V * u - n) := by rw [e1]; ring
        rw [this, hV]
        have e3 : K * (n * w * T) = R * n * (n * T) := by linear_combination (n * T) * Kw
        have e4 : g * P = T + n := by rw [← gn]; linear_combination (T + n) * PR
        rw [mul_add, e4, e3, hg]; ring
      have : 0 ≤ g * (n * (l + u) - V * (l * u - 1)) := mul_nonneg g0.le (by linarith)
      linarith
    have i2 : (3 / 4 + n * u) * g ≤ g + n * w * u := by
      have : g - w = (1 + R) * T := gw.symm
      have e1 : n * u * g - n * w * u = (w * T) * u := by linear_combination (n * u) * this + (T * u) * hn'
      have : w * T * u ≤ 1 / 4 * g := by
        have := mul_le_mul_of_nonneg_right wT u0.le; linarith
      linarith
    have i3 : K * (n * w * T) ≤ P * g / 4 := by
      have e1 : K * (n * w * T) = P * (K * w) * (w * T) := by rw [← Pw]; ring
      have : K * w ≤ g := by have := mul_le_mul_of_nonneg_right (by linarith : K ≤ 1) w0.le; linarith
      have := mul_le_mul (mul_le_mul_of_nonneg_left this P0'.le) (by linarith : w * T ≤ 1 / 4) (by positivity) (by positivity)
      rw [e1]; linarith
    rw [j2]
    refine le_of_mul_le_mul_right (?_ : _ * g ≤ _ * g) g0
    have := mul_le_mul_of_nonneg_left i2 (mul_pos K0 (by linarith : 0 < l * g - 1)).le
    linarith
  obtain ⟨z1, zx, Kx⟩ := cost P0' K0 PK x0 z0 h4 h5
  -- `w Z > g (1 + n u)`
  have KX : g * (1 + n * u) < w * Z := by
    have e1 : w * Z = w * J + K * (u * w) * g + w * (K * T) * g := by
      have : Z = J + K * g ^ 2 := by
        refine mul_left_cancel₀ R1.ne' ?_; linear_combination ZJ - g ^ 2 * KR
      rw [this, hg]; ring
    have e2 : w * J = w + n * w * w := by rw [hJ]; ring
    have i1 : g < K * (u * w) * g := by have := mul_lt_mul_of_pos_right Kx g0; linarith
    have e3 : g * (n * u) = n * w * u + w * T * u := by
      have : g = w + (1 + R) * T := by rw [gw]; ring
      rw [this, ← hn']; ring
    have e4 : n * w * u - n * w * w = R * n * (w * T) := by rw [hw]; ring
    have e5 : w * (K * T) * g = R * n * (T * g) := by linear_combination (T * g) * Kw
    have i3 : w * T * u ≤ w := by
      have := mul_le_mul_of_nonneg_left (by have := mul_lt_mul_of_pos_left (by linarith : u < g) T0; linarith : T * u ≤ 1) w0.le; linarith
    have i4 : R * n * (w * T) ≤ R * n * (T * g) := mul_le_mul_of_nonneg_left (by have := mul_lt_mul_of_pos_left (by linarith : w < g) T0; linarith) (by positivity)
    rw [e1, e2, e5]; linarith
  have JZ : J < Z := by
    have : 0 < (1 + R) * (Z - J) := by rw [ZJ]; positivity
    linarith [pos_of_mul_pos_right this R1.le]
  have Jg : J * g < w * Z := by
    have : J ≤ 1 + n * u := by rw [hJ]; have := mul_lt_mul_of_pos_left wu n0; linarith
    have := mul_le_mul_of_nonneg_right this g0.le; linarith
  have ww : u - b ^ 2 * T = w := by rw [hw, hR]
  have UZ : U < Z := by have : 0 < R * (T * (T + n)) := (by positivity); linarith
  have U' : U = 1 + u ^ 2 - b ^ 2 * (n * T) := by rw [hU, hq, hR]; ring
  have lT : l * T < l * g := mul_lt_mul_of_pos_left (by linarith) l1
  have gwl : l * (g - w) < l * g := mul_lt_mul_of_pos_left (by linarith) l1
  -- `(1 + R) T U l < u w Z`
  have k1 : (1 + R) * (T * U * l) < Z * (u * w - l * w) := by
    have e1 : (1 + R) * (T * U * l) = l * (g - w) * U := by rw [← gw]; ring
    have i1 := mul_lt_mul_of_pos_left UZ (mul_pos l1 (by linarith : 0 < g - w))
    have i2 := mul_lt_mul_of_pos_left zx Z0
    rw [e1]; linarith
  have k1' : (1 + R) * (T * U * l) < Z * (u * w) := by have : 0 < Z * (l * w) := (by positivity); linarith
  have lwpos : 0 < l * w := by positivity
  have e2 : (1 - w * l) * (1 * (U + u * (T + n))) + (l + u) * (w * Z - 1 * g) = u * w * Z - J * (l * g - 1) := by
    rw [hU, hq, hZ, hJ, hL, hg, ← hn', eu]; ring
  have e5 : (1 - l * u) * (1 * (U + u * (T + n))) + (l + u) * (w * Z - 1 * g) = Z * (u * w) - (1 + R) * (T * U * l) - J * (l * u - 1) := by
    rw [hU, hq, hZ, hJ, hL, hg, ← hn', eu]; ring
  have e4 : 1 * (u * (T + n)) * (1 - w * l) + (l + u) * (w * Z - 1 * g) = u * (T + n) + u * (w * Z - g) + l * (w * Z - g * (1 + n * u)) := by
    have : w * (T + n) = n * g := by rw [← hn', ← gn]; ring
    linear_combination (-(u * l)) * this
  have e6 : Z * ((1 - l * u) * (1 - w * l) + (1 + R) * (l + u) ^ 2) - l * L * ((1 + R) * (l + u) - w * (1 - w * l)) = (1 + R) * Z * L + R * (l * g - 1) * (Z + T * Δ * l) := by
    rw [hZ, hΔ, hg, hL, hw]; ring
  have wg : 0 < w * Z - g := by have : 0 < g * (n * u) := (by positivity); linarith
  refine h.abc (σ := 1) (W := w) (N := n) (Z := Z) (U := U) (Or.inl rfl) (by rw [ww]; ring) (by ring) (by rw [hZ, hL, hR]) U' u0 w0 n0 (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have : l * (u - w) < l * g := mul_lt_mul_of_pos_left (by linarith) l1
    linarith
  · have : 0 < (1 + b ^ 2) * (u ^ 2 + (u - n) * l) := mul_pos (by positivity) (by have : 0 < (u - n) * l := mul_pos (by linarith) l1
                                                                                  positivity)
    linarith
  · refine pos_of_mul_pos_right (?_ : 0 < (1 + R) * _) R1.le
    have : (1 + R) * (n * Z - n - 1 * T) = w * Z - g := by rw [← hn', ← gn]; ring
    rw [this]; exact wg
  · refine pos_of_mul_pos_right (?_ : 0 < (1 + R) * _) R1.le
    have : (1 + R) * (n * Z * u - 1 * (T * U * l)) = Z * (u * w) - (1 + R) * (T * U * l) := by rw [← hn']; ring
    rw [this]; linarith
  · rw [ww, ← hg, e2]
    have i1 := mul_lt_mul_of_pos_right JZ (by linarith : 0 < l * g - 1)
    have i2 := mul_lt_mul_of_pos_left zx Z0
    linarith
  · rw [ww, ← hR]
    have e : (1 - l * u) * (1 - w * l) + (1 + R) * (l + u) ^ 2 = 1 + l * ((u - w) + 2 * (R * u)) + l ^ 2 * (u * w) + (1 + R) * (l ^ 2 + u ^ 2) := by ring
    rw [e]; have : 0 < u - w := by linarith
    positivity
  · rw [ww, ← hg, e4]
    have : 0 < l * (w * Z - g * (1 + n * u)) := mul_pos l1 (by linarith)
    have : 0 < u * (w * Z - g) := mul_pos u0 wg
    have : 0 < u * (T + n) := by positivity
    linarith
  · rw [← hg, e5]
    have i1 : J * (l * g) < Z * (l * w) := by have := mul_lt_mul_of_pos_left Jg l1; linarith
    have i2 : J * (l * u) < J * (l * g) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) l1) J0
    linarith
  · rw [ww, ← hR, ← hL, e6]
    have : 0 < R * (l * g - 1) * (Z + T * Δ * l) := mul_pos (mul_pos R0 (by linarith)) (by positivity)
    have : 0 < (1 + R) * Z * L := by positivity
    linarith

end CycleOfBlockers
