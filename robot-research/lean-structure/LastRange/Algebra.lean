import Mathlib

/-! # The inequalities for the last range of type 4

`u = K V`, `h = 1 + u`, `q = 1 + K y`, `z = 1 - y`, `J = 1 + K`, `H = 1 + B`; `r = q / z`, `ξ = X / z`, `R = r V`, `j = B / H`, `j = q₀ u`. -/

namespace LastRange

/-- **The common inequality**: with `Λ ≤ V (1 + u/6)` neither of the two comparisons with the second row of the test `B, A, E` fails. -/
theorem core {u V j q₀ R ρ : ℝ} (u8 : 8 / 3 < u) (V0 : 0 < V) (V1 : V < 1) (j0 : 0 < j) (j1 : j < 1) (hq : q₀ * u = j) (R0 : 0 < R) (hR : R * (1 - q₀) ≤ 1 + j * V) (hρ : 1 - V ≤ (1 + u / 6) * ρ)
    (hj : j * (u + 1) ≤ u * (1 + u / 6) * (1 - j)) : (1 - V + q₀ * V + j) * R ^ 2 < (u + V - q₀ * V - j) * (u * (V + (1 - V) * ρ)) := by
  have u0 : 0 < u := by linarith
  have q0 : 0 < q₀ := pos_of_mul_pos_left (by rw [hq]; exact j0) u0.le
  have L0 : 0 < 1 - V := by linarith
  have ρ0 : 0 < ρ := pos_of_mul_pos_right (by linarith : 0 < (1 + u / 6) * ρ) (by positivity)
  have E : ∀ a : ℝ, 0 < a → a ≤ u → (1 - V) * (6 * a) ≤ (6 + a) * (u * ρ) := fun a a0 au => by
    have h1 : a * (6 + u) ≤ u * (6 + a) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 ρ0.le
    have h3 := mul_le_mul_of_nonneg_left hρ a0.le
    linarith
  have L2 := mul_pos L0 L0
  rcases le_total u 4 with c | c
  · have j4 : j ≤ 4 / 7 := by
      by_contra d; push Not at d
      have a := mul_lt_mul_of_pos_right d (by linarith : 0 < u + 1)
      have b : u * (1 + u / 6) * (1 - j) < u * (1 + u / 6) * (3 / 7) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have : (u - 4) * (u + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    have q4 : q₀ ≤ 3 / 14 := by
      by_contra d; push Not at d; have := mul_lt_mul_of_pos_right d u0; linarith
    have R1 : R ≤ 14 / 11 * (1 + 4 / 7 * V) := by
      have a := mul_le_mul_of_nonneg_left q4 R0.le; have b := mul_le_mul_of_nonneg_right j4 V0.le; linarith
    have R2 : R ^ 2 ≤ (14 / 11 * (1 + 4 / 7 * V)) ^ 2 := pow_le_pow_left₀ R0.le R1 2
    have a1 : 1 - V + q₀ * V + j ≤ 11 / 14 * (2 - V) := by have := mul_le_mul_of_nonneg_right q4 V0.le; linarith
    have a2 : 44 / 21 + 11 / 14 * V ≤ u + V - q₀ * V - j := by have := mul_le_mul_of_nonneg_right q4 V0.le; linarith
    have a3 : 8 / 3 * V + 24 / 13 * (1 - V) ^ 2 ≤ u * (V + (1 - V) * ρ) := by
      have a := mul_le_mul_of_nonneg_left (E (8 / 3) (by norm_num) u8.le) L0.le; have b := mul_lt_mul_of_pos_right u8 V0
      linarith
    have b1 : (1 - V + q₀ * V + j) * R ^ 2 ≤ 11 / 14 * (2 - V) * (14 / 11 * (1 + 4 / 7 * V)) ^ 2 := mul_le_mul a1 R2 (by positivity) (by linarith)
    have b2 : (44 / 21 + 11 / 14 * V) * (8 / 3 * V + 24 / 13 * (1 - V) ^ 2) ≤ (u + V - q₀ * V - j) * (u * (V + (1 - V) * ρ)) := mul_le_mul a2 a3 (by positivity) (by linarith)
    refine lt_of_le_of_lt b1 (lt_of_lt_of_le ?_ b2)
    nlinarith [mul_pos V0 L0, mul_pos V0 L2, sq_nonneg (V - 3 / 10), mul_nonneg V0.le (sq_nonneg (V - 3 / 10))]
  · have q4 : q₀ ≤ 1 / 4 := by
      by_contra d; push Not at d; have := mul_lt_mul_of_pos_right d u0; linarith
    have R1 : R ≤ 4 / 3 * (1 + V) := by
      have a := mul_le_mul_of_nonneg_left q4 R0.le; have b := mul_le_mul_of_nonneg_right j1.le V0.le; linarith
    have R2 : R ^ 2 ≤ (4 / 3 * (1 + V)) ^ 2 := pow_le_pow_left₀ R0.le R1 2
    have a1 : 1 - V + q₀ * V + j ≤ 2 - 3 / 4 * V := by have := mul_le_mul_of_nonneg_right q4 V0.le; linarith
    have a2 : 3 + 3 / 4 * V ≤ u + V - q₀ * V - j := by have := mul_le_mul_of_nonneg_right q4 V0.le; linarith
    have a3 : 4 * V + 12 / 5 * (1 - V) ^ 2 ≤ u * (V + (1 - V) * ρ) := by
      have a := mul_le_mul_of_nonneg_left (E 4 (by norm_num) c) L0.le; have b := mul_le_mul_of_nonneg_right c V0.le
      linarith
    have b1 : (1 - V + q₀ * V + j) * R ^ 2 ≤ (2 - 3 / 4 * V) * (4 / 3 * (1 + V)) ^ 2 := mul_le_mul a1 R2 (by positivity) (by linarith)
    have b2 : (3 + 3 / 4 * V) * (4 * V + 12 / 5 * (1 - V) ^ 2) ≤ (u + V - q₀ * V - j) * (u * (V + (1 - V) * ρ)) := mul_le_mul a2 a3 (by positivity) (by linarith)
    refine lt_of_le_of_lt b1 (lt_of_lt_of_le ?_ b2)
    nlinarith [mul_pos V0 L0, mul_pos V0 L2, sq_nonneg (V - 3 / 10), mul_nonneg V0.le (sq_nonneg (V - 3 / 10))]

/-- **The first row** (064zzk, end of section 3): then `H X ≤ y` is impossible too. -/
theorem first_row {u V j q₀ R : ℝ} (u8 : 8 / 3 < u) (V0 : 0 < V) (V1 : V < 1) (j0 : 0 < j) (j1 : j < 1) (hq : q₀ * u = j) (hR : R * (1 - q₀) ≤ 1 + j * V)
    (hj : j * (u + 1) ≤ u * (1 + u / 6) * (1 - j)) (h4 : 1 - V ≤ q₀ * (R - V)) (cd : (u + V) * V * (1 + (1 - j) * u * V) ≤ R * (1 + u) * (1 - V * (1 - j - q₀))) : False := by
  have u0 : 0 < u := by linarith
  have q0 : 0 < q₀ := pos_of_mul_pos_left (by rw [hq]; exact j0) u0.le
  have g : j * (2 * u + 5) < 2 * u := by
    by_contra d; push Not at d
    have a := mul_le_mul_of_nonneg_right d (by linarith : 0 ≤ u + 1)
    have b := mul_le_mul_of_nonneg_right hj (by linarith : 0 ≤ 2 * u + 5)
    have c : u * (1 + u / 6) * ((1 - j) * (2 * u + 5)) ≤ u * (1 + u / 6) * 5 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : u * (2 * (u + 1)) ≤ u * ((1 + u / 6) * 5) := by linarith
    have := le_of_mul_le_mul_left e u0; linarith
  have q2 : q₀ * (2 * u + 5) < 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * u < _ * u) u0.le
    have : q₀ * (2 * u + 5) * u = j * (2 * u + 5) := by rw [← hq]; ring
    linarith
  have q5 : q₀ < 1 / 5 := by
    by_contra d; push Not at d; have := mul_le_mul_of_nonneg_right d (by linarith : 0 ≤ 2 * u + 5); linarith
  have Q0 : 0 < 1 - q₀ := by linarith
  -- `V > 4/5`
  have V4 : 4 / 5 < V := by
    have a := mul_le_mul_of_nonneg_right h4 Q0.le
    have b := mul_le_mul_of_nonneg_left hR q0.le
    have c : (1 - V) * (1 - 2 * q₀) ≤ V * (q₀ * (j + q₀)) := by linarith
    have d : 4 * (q₀ * (j + q₀)) + 2 * q₀ < 1 := by
      obtain ⟨d, hd⟩ : ∃ d, d = 2 * u + 5 := ⟨_, rfl⟩
      have d0 : 0 < d := by rw [hd]; linarith
      rw [← hd] at g q2
      have jq : (j + q₀) * d < 2 * u + 2 := by linarith
      have x1 : q₀ * d * ((j + q₀) * d) < 2 * (2 * u + 2) := mul_lt_mul'' q2 jq (by positivity) (by positivity)
      have x2 := mul_lt_mul_of_pos_right q2 d0
      refine lt_of_mul_lt_mul_right (?_ : _ * d ^ 2 < _ * d ^ 2) (by positivity)
      have x3 : 8 * (2 * u + 2) + 4 * d < d ^ 2 := by rw [hd]; nlinarith
      linarith
    by_contra e; push Not at e
    have s0 : 0 < q₀ * (j + q₀) := by positivity
    have e1 := mul_le_mul_of_nonneg_right e s0.le
    have e2 : 1 / 5 * (1 - 2 * q₀) ≤ (1 - V) * (1 - 2 * q₀) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  -- the two bounds for `r`
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * u + 5 := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; linarith
  rw [← hd] at g q2
  have m5 : 5 < (1 - j) * d := by rw [sub_mul, one_mul, hd]; rw [hd] at g; linarith
  have k3 : 3 < (1 - j - q₀) * d := by rw [sub_mul]; linarith
  have k0 : 0 < 1 - j - q₀ := pos_of_mul_pos_left (by linarith) d0.le
  have br0 : 0 < 1 - V * (1 - j - q₀) := by have := mul_lt_mul_of_pos_right V1 k0; have := mul_pos q0 u0; linarith
  have f1 : (u + V) * V * (1 + (1 - j) * u * V) * (1 - q₀) ≤ (1 + j * V) * ((1 + u) * (1 - V * (1 - j - q₀))) := by
    have a := mul_le_mul_of_nonneg_right cd Q0.le
    have b := mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ (1 + u) * (1 - V * (1 - j - q₀)))
    linarith
  have l1 : d - 2 ≤ (1 - q₀) * d := by linarith
  have l2 : d + 4 * u ≤ (1 + (1 - j) * u * V) * d := by
    have a := mul_lt_mul_of_pos_right m5 u0
    have b := mul_lt_mul_of_pos_right V4 (by linarith : 0 < (1 - j) * d * u)
    linarith
  have l3 : (u + 4 / 5) * (4 / 5) ≤ (u + V) * V := mul_le_mul (by linarith) V4.le (by norm_num) (by linarith)
  have r1 : (1 + j * V) * d ≤ d + 2 * u := by
    have := mul_le_mul_of_nonneg_left V1.le (mul_pos j0 d0).le; linarith
  have r2 : (1 - V * (1 - j - q₀)) * d ≤ d - 12 / 5 := by
    have := mul_lt_mul_of_pos_right V4 (by linarith : 0 < (1 - j - q₀) * d); linarith
  have L : (u + 4 / 5) * (4 / 5) * (d + 4 * u) * (d - 2) ≤ (u + V) * V * ((1 + (1 - j) * u * V) * d) * ((1 - q₀) * d) := by
    have d2 : 0 ≤ d - 2 := by rw [hd]; linarith
    exact mul_le_mul (mul_le_mul l3 l2 (by positivity) (by positivity)) l1 d2 (by have := lt_of_lt_of_le (by positivity : 0 < d + 4 * u) l2; positivity)
  have Rr : (1 + j * V) * d * ((1 + u) * ((1 - V * (1 - j - q₀)) * d)) ≤ (d + 2 * u) * ((1 + u) * (d - 12 / 5)) :=
    mul_le_mul r1 (mul_le_mul_of_nonneg_left r2 (by linarith)) (by positivity) (by positivity)
  have f2 := mul_le_mul_of_nonneg_right f1 (by positivity : 0 ≤ d ^ 2)
  have f3 : (u + 4 / 5) * (4 / 5) * (d + 4 * u) * (d - 2) ≤ (d + 2 * u) * ((1 + u) * (d - 12 / 5)) := by linarith
  rw [hd] at f3
  nlinarith [mul_pos u0 u0, mul_pos u0 (mul_pos u0 u0), mul_pos (mul_pos u0 u0) (by linarith : 0 < u - 8 / 3), mul_pos u0 (by linarith : 0 < u - 8 / 3)]

end LastRange
