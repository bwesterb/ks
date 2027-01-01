import RepeatedInterior.Fourth

/-! # Type 13 (064zzd sections 1, 2): `n < 0`, and `T, n > 0` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace RepeatedInterior

variable {b u a T n s : ℝ}

/-- The identities of 064zzd2, section 1, with `p = P g = n + T`. -/
theorem facts {R q V Z U J m p : ℝ} (R0 : 0 < R) (u0 : 0 < u) (hn : (1 + R) * n = u - R * T) (hq : q = 1 - R * (n * T)) (hV : V = 1 + R * n ^ 2) (hZ : Z = 1 + u ^ 2 + R * T ^ 2) (hU : U = u ^ 2 + q) (hJ : J = u * n + q) (hm : m = u ^ 2 * V + q ^ 2) (hp : p = n + T) :
    (u - n = R * p ∧ (1 + R) * p = u + T ∧ V - q = R * (n * p) ∧ J = 1 + (1 + R) * n ^ 2) ∧ (V * Z = R * p ^ 2 + m ∧ p * U = n * Z * q + m * T ∧ U = Z - R * (p * T)) ∧ 0 < J ∧ 0 < V ∧ 1 ≤ V ∧ 0 < Z ∧ 0 < m ∧ m * (1 + R) = J * (1 + R * Z) := by
  have e1 : J = 1 + (1 + R) * n ^ 2 := by rw [hJ, hq]; linear_combination (-n) * hn
  have V0 : 0 ≤ R * n ^ 2 := by positivity
  have V1 : 0 < V := by rw [hV]; linarith
  refine ⟨⟨by rw [hp]; linear_combination (-1 : ℝ) * hn, by rw [hp]; linear_combination hn, by rw [hV, hq, hp]; ring, e1⟩, ⟨by rw [hZ, hm, hV, hq, hp]; ring, by rw [hp, hU, hZ, hm, hV, hq]; ring, by rw [hU, hZ, hq, hp]; ring⟩, by rw [e1]; positivity, V1, by rw [hV]; linarith, by rw [hZ]; positivity, by rw [hm]; positivity, ?_⟩
  have eu : u = (1 + R) * n + R * T := by linarith
  rw [hm, e1, hZ, hV, hq, eu]; ring

/-- The test at `C, E` when no entry is negative. -/
theorem Re.ce_pos (h : Re b u a T n s) {q V Z U J m δ H : ℝ} (hq : q = 1 - b ^ 2 * (n * T)) (hV : V = 1 + b ^ 2 * n ^ 2) (hZ : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2) (hU : U = u ^ 2 + q) (hJ : J = u * n + q) (hm : m = u ^ 2 * V + q ^ 2)
    (hδ : δ = 1 + a ^ 2 - b ^ 2 * (n * a)) (hH : H = u * n * (1 + a ^ 2) + q + u * a) (U0 : 0 < U) (J0 : 0 < J) (δ0 : 0 < δ) (H0 : 0 ≤ H) (un : 0 ≤ u * n) (a3 : 0 ≤ (u * n * Z + m * T / s) / U) (b3 : 0 ≤ Z + m * (u + T) / (s * J)) (d3 : 0 ≤ (n + T) / s) : False := by
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have m0 : 0 ≤ m := by rw [hm, hV]; positivity
  have A0 : 0 ≤ u * n * Z / U := by positivity
  have F0 : 0 ≤ H / δ := by positivity
  have t0 : 0 < Z + m / s ^ 2 := by positivity
  exact h.ce hq hV hZ hU hJ hm hδ hH U0.ne' J0.ne' δ0.ne' (u * n * Z / U + Z + H / δ) 0 ((u * n * Z + m * T / s) / U + (Z + m * (u + T) / (s * J)) + (n + T) / s + H / δ) 0 (by positivity) (by linarith) le_rfl
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by simpa using Z0) (by simpa using t0) (by simpa using t0) (by simpa using t0)

set_option maxHeartbeats 3200000 in
/-- **The case `n < 0`** (064zzd, section 1). -/
theorem Re.neg (h : Re b u a T n s) (u0 : 0 < u) (n0 : n < 0) : False := by
  obtain ⟨hb, an, ht, hn, ⟨-, -, -, sn⟩, -⟩ := id h
  obtain ⟨R, hR⟩ : ∃ R, R = b ^ 2 := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - R * (n * T) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + R * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + u ^ 2 + R * T ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = u ^ 2 + q := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = u * n + q := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = u ^ 2 * V + q ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = n + T := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 + a ^ 2 - R * (n * a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = u * n * (1 + a ^ 2) + q + u * a := ⟨_, rfl⟩
  rw [← hR] at hn
  obtain ⟨⟨f1, f2, f3, f4⟩, ⟨f5, f6, f7⟩, J0, V0, V1, Z0, m0, f8⟩ := facts R0 u0 hn hq hV hZ hU hJ hm hp
  obtain ⟨e, he⟩ : ∃ e, e = -n := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; linarith
  have ne : n = -e := by rw [he]; ring
  have RT : 0 < R * T := by have := mul_pos (by linarith : 0 < 1 + R) e0; rw [ne] at hn; linarith
  have T0 : 0 < T := pos_of_mul_pos_right RT R0.le
  have au : u < a := by have : 0 < T * (1 + a ^ 2) := (by positivity); linarith
  have a0 : 0 < a := u0.trans au
  have p0 : 0 < p := by refine pos_of_mul_pos_right (?_ : 0 < (1 + R) * p) (by linarith); linarith
  have q1 : 1 < q := by rw [hq, ne]; have : 0 < R * (e * T) := by positivity
                        linarith
  have q0 : 0 < q := by linarith
  have Vq : V < q := by have : 0 < R * (e * p) := by positivity
                        rw [ne] at f3; linarith
  have eq' : e * u ≤ q := by rw [hJ, ne] at J0; linarith
  have U0 : 0 < U := by rw [hU]; positivity
  have i1 : 1 / a ≤ 1 / u := one_div_le_one_div_of_le u0 au.le
  have i2 : 1 / u ≤ q / u := div_le_div_of_nonneg_right q1.le u0.le
  have ia : 0 < 1 / a := by positivity
  have iu : 0 < 1 / u := by positivity
  have i3 : e ≤ q / u := by rw [le_div_iff₀ u0]; exact eq'
  have hq' : q = 1 - b ^ 2 * (n * T) := by rw [hq, hR]
  have hV' : V = 1 + b ^ 2 * n ^ 2 := by rw [hV, hR]
  have hZ' : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2 := by rw [hZ, hR]
  rcases lt_or_gt_of_ne sn with s0 | s0
  · -- `s < 0`
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = -s := ⟨_, rfl⟩
    have σ0 : 0 < σ := by rw [hσ]; linarith
    have sσ : s = -σ := by rw [hσ]; ring
    have D0 : 0 < q + u * σ := by positivity
    have qD : q < q + u * σ := by have := mul_pos u0 σ0; linarith
    have e1 : (s + u) / (s * u - q) = (σ - u) / (q + u * σ) := by rw [← neg_div_neg_eq, sσ]; congr 1 <;> ring
    have e2 : (s * q + u * V) / (s * u - q) = (σ * q - u * V) / (q + u * σ) := by rw [← neg_div_neg_eq, sσ]; congr 1 <;> ring
    refine h.ad hq' hV' (by rw [sσ]; intro h0; linarith) (1 / u) (u / (q + u * σ)) (q / u) (u * V / (q + u * σ)) iu.le (by positivity) (by positivity) ?_ ?_ ?_ le_rfl ?_ le_rfl ?_ ?_ ?_ ?_ ?_ i1 ?_ (i1.trans i2) ?_ ?_ ?_ ?_
    · have : 0 < u * V / (q + u * σ) := by positivity
      linarith
    · linarith
    · have : 0 < u / (q + u * σ) := by positivity
      linarith
    · have : 0 < u * V / (q + u * σ) := by positivity
      linarith
    · rw [e1, ← neg_div]; exact div_le_div_of_nonneg_right (by linarith) D0.le
    · rw [e1, div_le_div_iff₀ D0 u0]; have : 0 < u * u := by positivity
      linarith
    · rw [e2, ← neg_div]; exact div_le_div_of_nonneg_right (by have := mul_pos σ0 q0; linarith) D0.le
    · rw [e2, div_le_div_iff₀ D0 u0]; have : 0 < u * V * u := by positivity
      have : 0 < q * q := by positivity
      linarith
    · have : 0 < u / (q + u * σ) := by positivity
      linarith
    · have : 0 < u * V / (q + u * σ) := by positivity
      linarith
    · have e3 : u / (q + u * σ) * (1 / u) = 1 / (q + u * σ) := by field_simp
      rw [e3, div_lt_one D0]; linarith
    · have e3 : u * V / (q + u * σ) * (q / u) = V * q / (q + u * σ) := by field_simp
      rw [e3, div_lt_iff₀ D0]; exact mul_lt_mul_of_pos_left qD V0
    · have e3 : u / (q + u * σ) * (q / u) = q / (q + u * σ) := by field_simp
      rw [e3, div_lt_iff₀ D0]; have := mul_le_mul_of_nonneg_right V1 D0.le; linarith
    · have e3 : u * V / (q + u * σ) * (1 / u) = V / (q + u * σ) := by field_simp
      rw [e3, div_lt_iff₀ D0]; have := mul_lt_mul_of_pos_left (by linarith : 1 < q + u * σ) V0; linarith
  rcases lt_or_ge q (s * u) with sq | sq
  · -- `s > Q`
    have D0 : 0 < s * u - q := by linarith
    have A0 : 0 < (s + u) / (s * u - q) := by positivity
    have B0 : 0 < (s * q + u * V) / (s * u - q) := by positivity
    have qu : 0 < q / u := by positivity
    exact h.ad hq' hV' D0.ne' (1 / u + (s + u) / (s * u - q)) 0 (q / u + (s * q + u * V) / (s * u - q)) 0 (by positivity) (by positivity) le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by simp) (by simpa using V0) (by simpa using V0) (by simpa using V0)
  rcases le_or_gt T u with Tu | uT
  · -- three stars
    obtain ⟨Y₁, hY₁⟩ : ∃ Y₁, Y₁ = s ^ 2 * Z + m + (q - s * u) * (s * (u + T) - J) := ⟨_, rfl⟩
    obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = (J - s * (u + T)) * (s + u) := ⟨_, rfl⟩
    obtain ⟨Y₂, hY₂⟩ : ∃ Y₂, Y₂ = u * m + s * Z * q := ⟨_, rfl⟩
    obtain ⟨X₂, hX₂⟩ : ∃ X₂, X₂ = m - s * u * Z := ⟨_, rfl⟩
    have g0 : 0 < u + T := by linarith
    have y20 : 0 < Y₂ := by rw [hY₂]; positivity
    have k1 : 0 < Y₁ - u * X₁ := by
      have e1 : Y₁ - u * X₁ = e * u * J + (u + T) * U * s + Z * s ^ 2 := by rw [hY₁, hX₁, hm, hU, hJ, he]; linear_combination u ^ 2 * f3 - u ^ 2 * n * f1
      rw [e1]; positivity
    have k2 : 0 < u * Y₁ + q * X₁ := by
      have e1 : u * Y₁ + q * X₁ = u * m + s * J * (U - T * s) := by rw [hU] at f7 ⊢; rw [hY₁, hX₁, hJ]; linear_combination (-(u * s ^ 2)) * f7 - u * T * s ^ 2 * f1
      have : T * s ≤ q := le_trans (by have := mul_le_mul_of_nonneg_left Tu s0.le; linarith) sq
      have : 0 < U - T * s := by rw [hU]; have : 0 < u ^ 2 := by positivity
                                 linarith
      rw [e1]; positivity
    have y10 : 0 < Y₁ := by
      by_contra c; push Not at c
      have x0 : X₁ < 0 := by by_contra c'; push Not at c'; have := mul_nonneg u0.le c'; linarith
      have := mul_nonneg u0.le (neg_nonneg.2 c); have := mul_pos q0 (neg_pos.2 x0); linarith
    have k3 : 0 < u * Y₂ + q * X₂ := by
      have e1 : u * Y₂ + q * X₂ = (u ^ 2 + q) * m := by rw [hY₂, hX₂]; ring
      rw [e1]; positivity
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = max 0 (max (-(X₁ / Y₁)) (-(X₂ / Y₂))) := ⟨_, rfl⟩
    have j0 : 0 ≤ μ := by rw [hμ]; exact le_max_left _ _
    have j1 : -(X₁ / Y₁) ≤ μ := by rw [hμ]; exact (le_max_left _ _).trans (le_max_right _ _)
    have j2 : -(X₂ / Y₂) ≤ μ := by rw [hμ]; exact (le_max_right _ _).trans (le_max_right _ _)
    refine h.dae hq' hV' hZ' hJ hm hp u0 a0 au T0 n0 s0 p0 q0 sq (by rw [← he]; exact eq') j0 ?_ hY₁ hX₁ hY₂ hX₂ y10 (by linarith) ?_ (by linarith) ?_ (by positivity)
    · rw [hμ]; refine max_lt' (by linarith) (max_lt' ?_ ?_)
      · rw [← neg_div, div_mul_eq_mul_div, div_lt_iff₀ y10]; linarith
      · rw [← neg_div, div_mul_eq_mul_div, div_lt_iff₀ y20]; linarith
    · refine le_trans ?_ i2; rw [div_le_div_iff₀ y10 u0]; linarith
    · refine le_trans ?_ i2; rw [div_le_div_iff₀ y20 u0, hX₂, hY₂]
      have : 0 < s * u * Z * u := by positivity
      have : 0 < s * Z * q := by positivity
      linarith
  -- `T > u`: first B, D
  have g0 : 0 < u + T := by linarith
  have ga : u + T < a := by
    have : a - (u + T) = T * a ^ 2 := by linear_combination (-1 : ℝ) * ht
    have : 0 < T * a ^ 2 := by positivity
    linarith
  have ρ0 : 0 < u - n := by linarith
  have ρa : u - n < a := by
    have : R * p < (1 + R) * p := by linarith
    linarith
  have four := BothInteriors.four ht
  have aT : a * T < 1 := by
    have e1 : 1 - a * T = (1 + a * u) / (1 + a ^ 2) := by rw [eq_div_iff (by positivity)]; linear_combination (-a) * ht
    have : 0 < (1 + a * u) / (1 + a ^ 2) := by positivity
    linarith
  have eT : e < T := by rw [hp] at p0; linarith
  have ae : 0 < 1 + a * n := by rw [ne]; have := mul_lt_mul_of_pos_left eT a0; linarith
  have w0 : 0 < a - (1 + R) * n := by rw [ne]; have : 0 < (1 + R) * e := by positivity
                                      linarith
  have sρ : 0 < s + (u - n) := by linarith
  have ρV : (1 + R) * (e * V) ≤ u - n := by
    by_contra c; push Not at c
    obtain ⟨h', hh⟩ : ∃ h', h' = (1 + a * n) / (a - (1 + R) * n) := ⟨_, rfl⟩
    have h0 : 0 < h' := by rw [hh]; positivity
    have hh' : (1 + a * n) / ((1 + b ^ 2) * n - a) = -h' := by rw [hh, ← hR, ← neg_div_neg_eq, neg_div, neg_sub]
    have ha : h' * (u - n) < 1 := by
      rw [hh, div_mul_eq_mul_div, div_lt_one w0]
      have i1 : (1 + a * n) * (u - n) ≤ 1 * (u - n) := mul_le_mul_of_nonneg_right (by rw [ne]; have := mul_pos a0 e0; linarith) ρ0.le
      have : 0 < (1 + R) * e := by positivity
      rw [ne] at *; linarith
    have hV1 : 1 < (1 + R) * V := by have := mul_le_mul_of_nonneg_left V1 (by linarith : 0 ≤ 1 + R); linarith
    have n1 : 1 / n = -(1 / e) := by rw [ne, one_div_neg_eq_neg_one_div]
    obtain ⟨A, hA⟩ : ∃ A, A = max (1 / e) (max (1 / (s + (u - n))) ((1 + R) * h')) := ⟨_, rfl⟩
    have A1 : 1 / e ≤ A := by rw [hA]; exact le_max_left _ _
    have A2 : 1 / (s + (u - n)) ≤ A := by rw [hA]; exact (le_max_left _ _).trans (le_max_right _ _)
    have A3 : (1 + R) * h' ≤ A := by rw [hA]; exact (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨B, hB⟩ : ∃ B, B = max (V / (s + (u - n))) h' := ⟨_, rfl⟩
    have B1 : V / (s + (u - n)) ≤ B := by rw [hB]; exact le_max_left _ _
    have B2 : h' ≤ B := by rw [hB]; exact le_max_right _ _
    have hp1 : 0 < (1 + R) * h' := by positivity
    have iE : 0 < 1 / (s + (u - n)) := by positivity
    have ie : 0 < 1 / e := by positivity
    refine h.bd hV' sρ.ne' (by rw [← hR]; intro h0; linarith) 0 A (u - n) B le_rfl ρ0.le (by linarith) (by rw [n1]; linarith) (by rw [n1]; linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) ?_ ?_ (by rw [hh', ← hR]; linarith) (by rw [hh', ← hR]; linarith) (by rw [hh']; linarith) (by rw [hh']; linarith) ?_ ?_ ?_ ?_
    · refine le_trans (neg_le_neg B1) ?_; rw [← neg_div]; exact div_le_div_of_nonneg_right (by have := mul_pos ρ0 s0; linarith) sρ.le
    · rw [div_le_iff₀ sρ]; have : 0 < (u - n) * (u - n) := by positivity
      linarith
    · rw [mul_zero]; positivity
    · rw [hB]; refine max_lt' ?_ (by linarith)
      rw [div_mul_eq_mul_div, div_lt_iff₀ sρ]; exact mul_lt_mul_of_pos_left (by linarith) V0
    · rw [← hR, hA]; refine max_lt' ?_ (max_lt' ?_ ?_)
      · rw [one_div_mul_eq_div, div_lt_iff₀ e0]; linarith
      · rw [one_div_mul_eq_div, div_lt_iff₀ sρ]; have := mul_lt_mul_of_pos_right hV1 sρ; linarith
      · have := mul_lt_mul_of_pos_left ha (by linarith : 0 < 1 + R); have := mul_le_mul_of_nonneg_left V1 (by linarith : 0 ≤ 1 + R); linarith
    · rw [mul_zero]; positivity
  -- then C, E
  have uv : 4 * (u * (R * e)) < 1 := by
    have Tu2 : 0 < T * T := by positivity
    have eR : (1 + R) * e = R * T - u := by rw [he]; linarith
    have i0 : 4 * (u * T) < 1 := by linarith
    rcases le_or_gt R 1 with r1 | r1
    · have i1 : R * e < R * T := mul_lt_mul_of_pos_left eT R0
      have i2 : R * T ≤ 1 * T := mul_le_mul_of_nonneg_right r1 T0.le
      have := mul_lt_mul_of_pos_left (i1.trans_le i2) u0; linarith
    · have i1 : (1 + R) * e * 1 ≤ (1 + R) * e * V := mul_le_mul_of_nonneg_left V1 (by positivity)
      have i2 : R * e ≤ u := by linarith
      have := mul_le_mul_of_nonneg_left i2 u0.le; have := mul_lt_mul_of_pos_left uT u0; linarith
  have δ1 : 1 + a ^ 2 ≤ δ := by rw [hδ, ne]; have : 0 < R * (e * a) := by positivity
                                linarith
  have δ0 : 0 < δ := by have : 0 < a ^ 2 := (by positivity); linarith
  have Hp : H = U + u * (p * (1 + a ^ 2)) := by rw [hH, hU, hp]; linear_combination (-u) * ht
  have H0 : 0 < H := by rw [Hp]; positivity
  have Jg : J * T ≤ U * (u + T) := by
    have e1 : U * (u + T) - J * T = u * (q + u * T + u ^ 2 + e * T) := by rw [hU, hJ, ne]; ring
    have : 0 < u * (q + u * T + u ^ 2 + e * T) := by positivity
    linarith
  have g1 : u + T ≤ 1 := by
    have i1 : (u + T) * (u + T) ≤ 2 * (T * (u + T)) := by have := mul_le_mul_of_nonneg_right uT.le g0.le; linarith
    by_contra c; push Not at c
    have := mul_lt_mul_of_pos_left c g0; linarith
  have Z1 : 1 ≤ Z := by rw [hZ]; have : 0 < u ^ 2 := by positivity
                        have : 0 < R * T ^ 2 := by positivity
                        linarith
  have mJ : J ≤ m * (1 + R) := by
    have : 0 < J * (R * Z) := by positivity
    linarith
  have pZ : p * J ≤ m * (u + T) := by
    rw [← f2]; have := mul_le_mul_of_nonneg_left mJ p0.le; linarith
  have mZ : m ≤ J * Z := by
    refine le_of_mul_le_mul_right (?_ : _ * (1 + R) ≤ _ * (1 + R)) (by linarith)
    have := mul_le_mul_of_nonneg_left Z1 J0.le; linarith
  have U4 : 3 * Z ≤ 4 * U := by
    have i1 : (u - n) * T ≤ (u + T) * T := mul_le_mul_of_nonneg_right (by linarith) T0.le
    rw [f1] at i1; linarith
  have UZ : U ≤ Z := by have : 0 < R * (p * T) := (by positivity); linarith
  have pg : p < u + T := by have := mul_pos R0 p0; linarith
  have HZ : H ≤ Z * δ := by
    have i1 : u * p ≤ a * a := mul_le_mul au.le (by linarith) p0.le a0.le
    have i2 : u * p ≤ Z - 1 := by
      have i3 : u * p ≤ u * (u + T) := mul_le_mul_of_nonneg_left pg.le u0.le
      have i4 : u * T ≤ R * T * T := mul_le_mul_of_nonneg_right (by have : 0 < (1 + R) * e := by positivity
                                                                    rw [he] at this; linarith) T0.le
      rw [hZ]; linarith
    have i3 := mul_le_mul_of_nonneg_right i2 (by positivity : 0 ≤ a ^ 2)
    have i4 := mul_le_mul_of_nonneg_left δ1 Z0.le
    rw [Hp]; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Z + m * (u + T) / (s * J) := ⟨_, rfl⟩
  have Lp : 0 < m * (u + T) / (s * J) := by positivity
  have L0 : 0 < L := by linarith
  have x4 : 4 * (R * (u * e * Z / U)) ≤ 4 / 3 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ U0 (by norm_num)]
    have := mul_lt_mul_of_pos_right uv Z0; linarith
  have n1 : u * n * Z / U = -(u * e * Z / U) := by rw [ne]; ring
  have ν0 : 0 < u * e * Z / U := by positivity
  have tm : 0 < Z + m / s ^ 2 := by positivity
  have R1 : 0 < b ^ 2 := by positivity
  have main : u * e * Z / U * L * b ^ 2 < Z + m / s ^ 2 := by
    obtain ⟨y, hy⟩ : ∃ y, y = 1 / s := ⟨_, rfl⟩
    have y0 : 0 < y := by rw [hy]; positivity
    obtain ⟨N, hN⟩ : ∃ N, N = m / J := ⟨_, rfl⟩
    have N0 : 0 < N := by rw [hN]; positivity
    have NZ : N ≤ Z := by rw [hN, div_le_iff₀ J0]; linarith
    have NJ : m = J * N := by rw [hN]; field_simp
    have e1 : L = Z + N * (u + T) * y := by rw [hL, hN, hy]; field_simp
    have e2 : m / s ^ 2 = J * N * y ^ 2 := by rw [hN, hy]; field_simp
    have J1 : 1 ≤ J := by rw [f4]; have : 0 ≤ (1 + R) * n ^ 2 := by positivity
                          linarith
    rw [e1, e2, ← hR]
    have e3 : u * e * Z / U * (Z + N * (u + T) * y) * R = R * (u * e * Z / U) * (Z + N * (u + T) * y) := by ring
    rw [e3]
    have i1 : Z + N * (u + T) * y ≤ Z + N * y := by have := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ N * y); linarith
    have i2 := mul_le_mul_of_nonneg_right (by linarith : R * (u * e * Z / U) ≤ 1 / 3) (by positivity : 0 ≤ Z + N * (u + T) * y)
    have i3 := mul_le_mul_of_nonneg_right J1 (by positivity : 0 ≤ N * y ^ 2)
    have i4 : 0 < N * (1 + y ^ 2 - y) := by
      have : 0 < 1 + y ^ 2 - y := by have := sq_nonneg (y - 1); have : 0 < y ^ 2 := by positivity
                                     linarith
      positivity
    have : 0 < N * y ^ 2 := by positivity
    linarith
  have fZ : H / δ ≤ Z := by rw [div_le_iff₀ δ0]; exact HZ
  have f0 : 0 < H / δ := by positivity
  have ps : 0 < p / s := by positivity
  have mTs : 0 < m * T / s := by positivity
  refine h.ce hq' hV' hZ' hU hJ hm (by rw [hδ, hR]) hH U0.ne' J0.ne' δ0.ne' Z (u * e * Z / U) L (u * e * Z / U) Z0.le L0.le ν0.le (by rw [n1]) (by rw [n1]; linarith) ?_ ?_ le_rfl (by linarith) hL.symm.le (by rw [← hp]; linarith) ?_ (by linarith) fZ (by linarith) (by linarith) ?_ main main ?_
  · rw [← n1]; exact div_le_div_of_nonneg_right (by linarith) U0.le
  · have i1 : (u * n * Z + m * T / s) / U ≤ m * T / s / U := div_le_div_of_nonneg_right (by have : 0 < u * e * Z := by positivity
                                                                                            rw [ne]; linarith) U0.le
    have i2 : m * T / s / U ≤ m * (u + T) / (s * J) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left Jg (by positivity : 0 ≤ m * s); linarith
    linarith
  · have i2 : p / s ≤ m * (u + T) / (s * J) := by
      rw [div_le_div_iff₀ s0 (by positivity)]
      have := mul_le_mul_of_nonneg_left pZ s0.le; linarith
    rw [← hp]; linarith
  · rw [← hR]; have := mul_le_mul_of_nonneg_right (by linarith : R * (u * e * Z / U) ≤ 1 / 3) Z0.le; linarith
  · have i1 : Z ≤ L := by linarith
    have := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ u * e * Z / U * b ^ 2); linarith

/-- **The case `T, n > 0`** (064zzd, section 2). -/
theorem Re.pos (h : Re b u a T n s) (u0 : 0 < u) (T0 : 0 < T) (n0 : 0 < n) : False := by
  obtain ⟨hb, an, ht, hn, ⟨-, -, -, sn⟩, -⟩ := id h
  obtain ⟨R, hR⟩ : ∃ R, R = b ^ 2 := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - R * (n * T) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + R * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + u ^ 2 + R * T ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = u ^ 2 + q := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = u * n + q := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = u ^ 2 * V + q ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = n + T := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 + a ^ 2 - R * (n * a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = u * n * (1 + a ^ 2) + q + u * a := ⟨_, rfl⟩
  rw [← hR] at hn
  obtain ⟨⟨f1, f2, f3, f4⟩, ⟨f5, f6, f7⟩, J0, V0, V1, Z0, m0, f8⟩ := facts R0 u0 hn hq hV hZ hU hJ hm hp
  have four := BothInteriors.four ht
  have p0 : 0 < p := by rw [hp]; positivity
  have Rp : 0 < R * p := by positivity
  have nu : n < u := by linarith
  have au : u < a := by have : 0 < T * (1 + a ^ 2) := (by positivity); linarith
  have a0 : 0 < a := u0.trans au
  have RT : 0 < R * T := by positivity
  have Rnu : R * n < u := by linarith
  have uT : 4 * (u * T) < 1 := by have : 0 < T * T := (by positivity); linarith
  have RnT : R * n * T < u * T := mul_lt_mul_of_pos_right Rnu T0
  have q0 : 0 < q := by rw [hq]; linarith
  have q1 : q < 1 := by rw [hq]; have : 0 < R * (n * T) := by positivity
                        linarith
  have qV : q < V := by linarith
  have U0 : 0 < U := by rw [hU]; positivity
  have un : 0 < u * n := by positivity
  have H0 : 0 < H := by rw [hH]; positivity
  have δ0 : 0 < δ := by
    have : R * n * a < a * a := mul_lt_mul_of_pos_right (Rnu.trans au) a0
    rw [hδ]; linarith
  have hq' : q = 1 - b ^ 2 * (n * T) := by rw [hq, hR]
  have hV' : V = 1 + b ^ 2 * n ^ 2 := by rw [hV, hR]
  have hZ' : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2 := by rw [hZ, hR]
  have hδ' : δ = 1 + a ^ 2 - b ^ 2 * (n * a) := by rw [hδ, hR]
  rcases lt_or_gt_of_ne sn with s0 | s0
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ = -s := ⟨_, rfl⟩
    have σ0 : 0 < σ := by rw [hσ]; linarith
    have sσ : s = -σ := by rw [hσ]; ring
    rcases lt_or_ge σ u with σu | uσ
    · rw [sσ] at h
      refine h.cda hq' hV' hZ' hU hm hδ' hH hp u0 T0 n0 σ0 σu q0 δ0 H0 ?_
      refine lt_of_mul_lt_mul_left (?_ : (1 + R) * _ < (1 + R) * _) (by linarith)
      have e1 : (1 + R) * (p * u) = u * (u + T) := by rw [← f2]; ring
      have e2 : (1 + R) * ((1 + u ^ 2) * q) = (1 + R) * (1 + u ^ 2) - (1 + u ^ 2) * (R * ((u - R * T) * T)) := by rw [hq, ← hn]; ring
      have i1 : (1 + R) * ((1 + u ^ 2) * q) ≤ (1 + R) * (Z * q) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ q0.le) (by linarith)
        rw [hZ]; have : 0 < R * T ^ 2 := by positivity
        linarith
      have i2 : (u - R * T) * T ≤ u * T := mul_le_mul_of_nonneg_right (by linarith) T0.le
      have i3 : (1 + u ^ 2) * (R * ((u - R * T) * T)) ≤ (1 + u ^ 2) * (R * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) R0.le) (by positivity)
      rw [e1]; linarith
    · have D0 : 0 < q + u * σ := by positivity
      have e1 : (s + u) / (s * u - q) = (σ - u) / (q + u * σ) := by rw [← neg_div_neg_eq, sσ]; congr 1 <;> ring
      have e2 : (s * q + u * V) / (s * u - q) = (σ * q - u * V) / (q + u * σ) := by rw [← neg_div_neg_eq, sσ]; congr 1 <;> ring
      have i1 : 1 / a ≤ 1 / u := one_div_le_one_div_of_le u0 au.le
      have i2 : q / u ≤ 1 / u := div_le_div_of_nonneg_right q1.le u0.le
      have ia : 0 < 1 / a := by positivity
      have iu : 0 < 1 / u := by positivity
      have iq : 0 < q / u := by positivity
      have nV : n * (1 / u) < V := by rw [mul_one_div, div_lt_iff₀ u0]; have := mul_le_mul_of_nonneg_right V1 u0.le; linarith
      refine h.ad hq' hV' (by rw [sσ]; intro h0; linarith) (1 / u) 0 (1 / u) n iu.le iu.le le_rfl le_rfl (by linarith) (by linarith) le_rfl (by linarith) i2 (by rw [e1]; have := div_nonneg (sub_nonneg.2 uσ) D0.le; linarith) ?_ ?_ ?_ (by linarith) i1 (by linarith) i1 (by simp) nV (by simpa using V0) nV
      · rw [e1, div_le_div_iff₀ D0 u0]; have : 0 < u * u := by positivity
        linarith
      · rw [e2, le_div_iff₀ D0]
        have i3 : 0 ≤ (σ - u) * (q + n * u) := mul_nonneg (by linarith) (by positivity)
        have i4 : 0 < n * (u * n + q) := by positivity
        have i5 : σ * q - u * V + n * (q + u * σ) = (σ - u) * (q + n * u) + n * (u * n + q) := by linear_combination (-u) * f3 + u * n * f1
        linarith
      · rw [e2, div_le_div_iff₀ D0 u0]
        have := mul_le_mul_of_nonneg_left q1.le (mul_pos σ0 u0).le; have : 0 < u * V * u := by positivity
        linarith
  · refine h.ce_pos hq' hV' hZ' hU hJ hm hδ' hH U0 J0 δ0 H0.le un.le (by positivity) (by positivity) (by positivity)

end RepeatedInterior
