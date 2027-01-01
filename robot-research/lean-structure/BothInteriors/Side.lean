import BothInteriors.Third

/-! # Type 10: choosing one of two slope tests (064zt2) -/

namespace BothInteriors

/-- 064zt2, sections 2 and 3, in dimensionless quantities: `β = g/T`, `J = P/(nT)`, `M = T²/P`, `δ = Y/M`, `ε = uv/M`, `r = R n d`. -/
theorem no_crossing {K β J δ ε M r : ℝ} (K0 : 0 < K) (K1 : K < 1) (β1 : 1 < β) (βP : (1 - K) * β < 1) (M0 : 0 < M) (J0 : 0 < J) (r0 : 0 < r) (rK : r ≤ K) (hδ : δ = K + (1 - K) * (β - 1) ^ 2) (hε : ε = K * β - δ) (ε0 : 0 < ε)
    (j1 : J < 1 + r * ((1 - K) * β)) (j2 : β * (M * J ^ 2 + K) < r * (J * (J - δ))) (eq : J - K * β = J * (M * (r * (J - δ) + ε))) : False := by
  have P0 : 0 < 1 - K := by linarith
  have β0 : 0 < β := by linarith
  have PB : 0 < (1 - K) * β := by positivity
  have δK : K ≤ δ := by rw [hδ]; have : 0 ≤ (1 - K) * (β - 1) ^ 2 := by positivity
                        linarith
  have J1 : J < 1 + K * ((1 - K) * β) := by have := mul_le_mul_of_nonneg_right rK PB.le; linarith
  have MJ : 0 < β * (M * J ^ 2) := by positivity
  have x0 : 0 < J - δ := by
    refine pos_of_mul_pos_right (?_ : 0 < r * J * (J - δ)) (by positivity); have := mul_pos β0 K0; linarith
  have b1 : β < J * (J - δ) := by
    refine lt_of_mul_lt_mul_left (?_ : K * _ < K * _) K0.le
    have := mul_le_mul_of_nonneg_right rK (mul_pos J0 x0).le; linarith
  have x1 : J - δ < (1 - K) * (1 + K * β) := by linarith
  have x2 : J - δ < 1 := by have := mul_lt_mul_of_pos_left βP K0; linarith
  have J2 : J < 1 + K := by have := mul_lt_mul_of_pos_left βP K0; linarith
  -- `K + K² < 1`
  have KK : K + K ^ 2 < 1 := by
    have i1 : β < (1 + K) * ((1 - K) * (1 + K * β)) := b1.trans (mul_lt_mul'' J2 x1 J0.le x0.le)
    have i2 : β * (1 - K + K ^ 3) < 1 - K ^ 2 := by linarith
    have i3 : 0 < 1 - K + K ^ 3 := by positivity
    have i4 := mul_lt_mul_of_pos_right β1 i3
    refine lt_of_mul_lt_mul_left (?_ : K * _ < K * _) K0.le
    linarith
  have ε1 : ε ≤ K * (β - 1) := by rw [hε]; linarith
  -- `β (J - K β) > J - δ`
  have key1 : J - δ < β * (J - K * β) := by
    have i1 : J * ε ≤ β - 1 := by
      have k1 := mul_le_mul_of_nonneg_left ε1 J0.le
      have k2 := mul_lt_mul_of_pos_right J2 (mul_pos K0 (sub_pos.2 β1))
      have k3 := mul_lt_mul_of_pos_right KK (sub_pos.2 β1)
      linarith
    have i2 := mul_lt_mul_of_pos_right b1 ε0
    have i3 := mul_le_mul_of_nonneg_left i1 x0.le
    have e : β * (J - K * β) = β * (J - δ) - β * ε := by rw [hε]; ring
    rw [e]; linarith
  -- `r (r (J - δ) + ε) < 1`
  have y0 : 0 < r * (J - δ) + ε := by positivity
  have key2 : r * (r * (J - δ) + ε) < 1 := by
    have i1 : r * (J - δ) < K := by have := mul_lt_mul_of_pos_left x2 r0; linarith
    have i2 : r * (r * (J - δ) + ε) ≤ K * (r * (J - δ) + ε) := mul_le_mul_of_nonneg_right rK y0.le
    have i3 := mul_lt_mul_of_pos_left (by linarith : r * (J - δ) + ε < K * β) K0
    have i4 : K ^ 2 * β < 1 := by
      have := mul_lt_mul_of_pos_right (by linarith : K ^ 2 < 1 - K) β0; linarith
    linarith
  have k1 := mul_lt_mul_of_pos_right key2 x0
  have k2 := mul_lt_mul_of_pos_right j2 y0
  have e : β * (M * J ^ 2) * (r * (J - δ) + ε) = J * (β * (J - K * β)) := by rw [eq]; ring
  have k3 := mul_lt_mul_of_pos_left key1 J0
  have k4 := mul_lt_mul_of_pos_left k1 J0
  have k5 := mul_pos (mul_pos β0 K0) y0
  linarith

/-- **One crossed failure is impossible** (064zt2, sections 2 and 3). -/
theorem no_crossed {R u T a n d : ℝ} (R0 : 0 < R) (u0 : 0 < u) (T0 : 0 < T) (ht : T * (1 + a ^ 2) = a - u) (v0 : 0 < R * T - u) (n0 : 0 < n) (d0 : 0 < d) (nd : n * d * (1 + R) ≤ 1)
    (hm : 1 - u * (R * T - u) + R * (n * d * (u ^ 2 + R * T ^ 2)) = R * (n * (u + T) + d * T)) (nY : n * (u ^ 2 + R * T ^ 2) < T) (dY : d * (u ^ 2 + R * T ^ 2) < u + T)
    (f1 : a * ((1 + R * n ^ 2) * (1 + T * (R * T - u))) ≤ u + T + n * (1 - u * (R * T - u))) (f2 : (1 + R + R * d ^ 2) * (1 + (u + T) * u) ≤ n * ((1 + R) * (T * (1 + R) + d * (1 - u * (R * T - u))))) : False := by
  have H0 : 0 < 1 + R := by linarith
  have g0 : 0 < u + T := by linarith
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have a0 : 0 < a := by have := mul_pos T0 A0; linarith
  have V0 : 0 < 1 + R * n ^ 2 := by positivity
  have Tv := mul_pos T0 v0
  have ga : u + T < a := by have : 0 < T * a ^ 2 := by positivity
                            linarith
  have nT := mul_pos n0 T0
  have Δ1 : 1 - u * (R * T - u) - R * (n * (u + T)) = R * (d * (T - n * (u ^ 2 + R * T ^ 2))) := by linear_combination hm
  have Δ2 : 1 - u * (R * T - u) - R * (d * T) = R * (n * (u + T - d * (u ^ 2 + R * T ^ 2))) := by linear_combination hm
  have r0 : 0 < R * (n * d) := by positivity
  -- (1) of the text, with `a (a + v) ≥ g T H`
  have F1 : (u + T) * (T * (1 + R)) * (1 + R * n ^ 2) * T < R * (n * d) * (T - n * (u ^ 2 + R * T ^ 2)) := by
    have e : a * ((1 + R * n ^ 2) * (1 + T * (R * T - u))) - (u + T + n * (1 - u * (R * T - u))) = T * (a * (a + (R * T - u))) * (1 + R * n ^ 2) - R * (n * d) * (T - n * (u ^ 2 + R * T ^ 2)) := by
      linear_combination (-(1 + R * n ^ 2)) * ht - n * Δ1
    have i1 : (u + T) * (T * (1 + R)) < a * (a + (R * T - u)) := mul_lt_mul'' ga (by linarith) g0.le (by positivity)
    have i2 := mul_lt_mul_of_pos_left i1 (mul_pos T0 V0)
    linarith
  have F2 : 1 < n * (T * (1 + R)) + R * (n * d) * (n * (u + T)) * 1 := by
    have W : 0 < u * (u + T) := by positivity
    have V'0 : 0 < 1 + R + R * d ^ 2 := by positivity
    have e : T * (1 + R) + d * (1 - u * (R * T - u)) = T * (1 + R + R * d ^ 2) + R * (n * d) * (u + T - d * (u ^ 2 + R * T ^ 2)) := by linear_combination d * Δ2
    have i1 : n * ((1 + R) * (R * (n * d) * (u + T - d * (u ^ 2 + R * T ^ 2)))) ≤ n * ((1 + R + R * d ^ 2) * (R * (n * d) * (u + T))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (by have : 0 < R * d ^ 2 := by positivity
                                                       linarith) (mul_le_mul_of_nonneg_left (by have : 0 < d * (u ^ 2 + R * T ^ 2) := by positivity
                                                                                                linarith) r0.le) (mul_nonneg r0.le (by linarith)) V'0.le) n0.le
    rw [e] at f2
    have i2 : (1 + R + R * d ^ 2) * 1 < (1 + R + R * d ^ 2) * (n * (T * (1 + R)) + R * (n * d) * (n * (u + T)) * 1) := by
      have := mul_pos V'0 W; linarith
    exact lt_of_mul_lt_mul_left i2 V'0.le
  -- dimensionless
  have hP : 1 - R / (1 + R) = 1 / (1 + R) := by field_simp; ring
  have JJ : 0 < 1 / (n * T * (1 + R)) := by positivity
  refine no_crossing (K := R / (1 + R)) (β := (u + T) / T) (J := 1 / (n * T * (1 + R))) (δ := (u ^ 2 + R * T ^ 2) / (T ^ 2 * (1 + R))) (ε := u * (R * T - u) / (T ^ 2 * (1 + R))) (M := T ^ 2 * (1 + R)) (r := R * (n * d)) (by positivity) (by rw [div_lt_one H0]; linarith) (by rw [lt_div_iff₀ T0]; linarith) ?_ (by positivity) JJ r0 ?_ ?_ ?_ (by positivity) ?_ ?_ ?_
  · rw [hP, div_mul_div_comm, one_mul, div_lt_one (by positivity)]; linarith
  · rw [le_div_iff₀ H0]; have := mul_le_mul_of_nonneg_left nd R0.le; linarith
  · rw [hP]; field_simp; ring
  · field_simp; ring
  · rw [hP, div_lt_iff₀ (by positivity)]
    have e : (1 + R * (n * d) * (1 / (1 + R) * ((u + T) / T))) * (n * T * (1 + R)) = n * (T * (1 + R)) + R * (n * d) * (n * (u + T)) * 1 := by field_simp
    rw [e]; exact F2
  · have e1 : (u + T) / T * (T ^ 2 * (1 + R) * (1 / (n * T * (1 + R))) ^ 2 + R / (1 + R)) = ((u + T) * (T * (1 + R)) * (1 + R * n ^ 2) * T) / (n ^ 2 * T ^ 3 * (1 + R) ^ 2) := by field_simp
    have e2 : R * (n * d) * (1 / (n * T * (1 + R)) * (1 / (n * T * (1 + R)) - (u ^ 2 + R * T ^ 2) / (T ^ 2 * (1 + R)))) = (R * (n * d) * (T - n * (u ^ 2 + R * T ^ 2))) / (n ^ 2 * T ^ 3 * (1 + R) ^ 2) := by field_simp
    rw [e1, e2]; exact div_lt_div_of_pos_right F1 (by positivity)
  · field_simp; linear_combination hm

end BothInteriors
