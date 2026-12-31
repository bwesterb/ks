import NineTriples.Bounds

/-! # Coincidences that cannot happen (056ao3, sections 1 (last lines), 2, 3 and 4) -/

open scoped InnerProductSpace
open TriangleRules

namespace NineTriples

set_option maxRecDepth 100000

namespace Numbers
variable {a b : Fin 28 → ℝ}

/-- The barred member of a binary triple, in the chart, against any vector. -/
lemma bar_ip (N : Numbers a b) (u : Fin 28) (h1 : 9 ≤ u) (h2 : u < 15) (y z : ℝ) :
    (a u ^ 2 + b u ^ 2) * (a (u + 6) * y + b (u + 6) * z + 1) = a u ^ 2 + b u ^ 2 - (a u * y + b u * z) := by
  have m := N.mate u h1 h2
  linear_combination y * m.1 + z * m.2

/-- `L = |δ|²`, `|β|² = S L`. -/
lemma lengths (N : Numbers a b) : let U := a 13 ^ 2 + b 13 ^ 2; let V := a 14 ^ 2 + b 14 ^ 2; let w := a 13 * a 14 + b 13 * b 14
    (U * V - w ^ 2) * (a 12 ^ 2 + b 12 ^ 2) = U + V - 2 * w ∧ a 10 ^ 2 + b 10 ^ 2 = U * V * (a 12 ^ 2 + b 12 ^ 2) := by
  intro U V w
  obtain ⟨-, hB, -, hD, D0, -, -⟩ := N.table
  have g1 := gram (a := a) (b := b) (a 12) (b 12) (a 12) (b 12)
  have g2 := gram (a := a) (b := b) (a 10) (b 10) (a 10) (b 10)
  simp only at g1 g2 hB hD D0
  rw [hD.1, hD.2] at g1
  rw [hB.1, hB.2] at g2
  have e1 : (U * V - w ^ 2) * (a 12 ^ 2 + b 12 ^ 2) = U + V - 2 * w := by simp only [U, V, w]; linear_combination g1
  refine ⟨e1, mul_left_cancel₀ D0.ne' ?_⟩
  simp only [U, V, w] at e1 ⊢
  linear_combination g2 - (a 13 ^ 2 + b 13 ^ 2) * (a 14 ^ 2 + b 14 ^ 2) * e1

end Numbers

/-- From the bound 1/3 to the sum of the squared cosines: `P = |β|²`, `Q = |δ|²`, `κ = β·δ`. -/
lemma sum_of_third {P Q κ : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (c : κ ^ 2 ≤ P * Q) (h : 9 * (κ + P * Q) ^ 2 ≤ P * Q * ((P + 1) * (Q + 1))) :
    2 * (P * Q) ≤ 4 + P + Q := by
  have pq : 1 ≤ P * Q := by nlinarith
  obtain ⟨z, hz⟩ : ∃ z, z = √(P * Q) := ⟨_, rfl⟩
  have z2 : z ^ 2 = P * Q := by rw [hz]; exact Real.sq_sqrt (by linarith)
  have z1 : 1 ≤ z := by rw [hz]; exact Real.one_le_sqrt.2 pq
  have k : -z ≤ κ := by have := abs_le_of_sq_le_sq (by rw [z2]; exact c : κ ^ 2 ≤ z ^ 2) (by linarith); exact (abs_le.1 this).1
  have s : 2 * z ≤ P + Q := by nlinarith [sq_nonneg (P - Q)]
  rw [← z2] at h ⊢
  have l : (z * (z - 1)) ^ 2 ≤ (κ + z ^ 2) ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by linarith) 2
  have m : 9 * (z - 1) ^ 2 ≤ (P + 1) * (Q + 1) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < z ^ 2)
    linarith [show z ^ 2 * (9 * (z - 1) ^ 2) = 9 * (z * (z - 1)) ^ 2 by ring]
  rcases le_total z 2 with t | t
  · nlinarith [mul_nonneg (sub_nonneg.2 t) (by linarith : 0 ≤ 1 + z)]
  · nlinarith [mul_nonneg (sub_nonneg.2 t) (by linarith : 0 ≤ z - 1)]

/-- The bound 1/3 for `B̄ = (-β/|β|², 1)`, `D̄ = (-δ/|δ|², 1)`. -/
lemma third_scalar {a b c d a' b' c' d' : ℝ} (hP : 0 < a ^ 2 + b ^ 2) (hQ : 0 < c ^ 2 + d ^ 2)
    (m1 : (a ^ 2 + b ^ 2) * a' = -a ∧ (a ^ 2 + b ^ 2) * b' = -b) (m2 : (c ^ 2 + d ^ 2) * c' = -c ∧ (c ^ 2 + d ^ 2) * d' = -d)
    (t : 9 * (a' * c' + b' * d' + 1) ^ 2 ≤ (a' * a' + b' * b' + 1) * (c' * c' + d' * d' + 1)) :
    9 * (a * c + b * d + (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) * ((a ^ 2 + b ^ 2 + 1) * (c ^ 2 + d ^ 2 + 1)) := by
  have hP' := hP; have hQ' := hQ
  obtain ⟨P, eP⟩ : ∃ P, P = a ^ 2 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = c ^ 2 + d ^ 2 := ⟨_, rfl⟩
  rw [← eP] at m1 hP; rw [← eQ] at m2 hQ
  rw [← eP, ← eQ]
  have q1 : P * Q * (a' * c' + b' * d' + 1) = a * c + b * d + P * Q := by linear_combination Q * c' * m1.1 - a * m2.1 + Q * d' * m1.2 - b * m2.2
  have q2 : P * (a' * a' + b' * b' + 1) = P + 1 := mul_left_cancel₀ hP.ne' (by
    linear_combination (P * a' - a) * m1.1 + (P * b' - b) * m1.2 - eP)
  have q3 : Q * (c' * c' + d' * d' + 1) = Q + 1 := mul_left_cancel₀ hQ.ne' (by
    linear_combination (Q * c' - c) * m2.1 + (Q * d' - d) * m2.2 - eQ)
  rw [← q1, ← q2, ← q3]
  have := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ P ^ 2 * Q ^ 2)
  linarith

lemma five_of {S L : ℝ} (hL : 1 ≤ L) (h : 2 * (S * L * L) ≤ 4 + S * L + L) : S * L ≤ 5 := by
  by_contra hh
  have := mul_nonneg (sub_nonneg.2 hL) (by linarith : 0 ≤ 2 * (S * L) - 1)
  linarith

lemma cos_sum {P Q c d : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hc : c * (1 + P) = 1) (hd : d * (1 + Q) = 1) (h : 2 * (P * Q) ≤ 4 + P + Q) : 2 / 3 ≤ c + d := by
  have e1 : c = 1 / (1 + P) := by rw [eq_div_iff (by linarith)]; exact hc
  have e2 : d = 1 / (1 + Q) := by rw [eq_div_iff (by linarith)]; exact hd
  rw [e1, e2, div_add_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by norm_num) (mul_pos (by linarith) (by linarith))]
  linarith

lemma w_of {U V w L : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (D0 : 0 < U * V - w ^ 2) (l1 : (U * V - w ^ 2) * L = U + V - 2 * w) (five : U * V * L ≤ 5) : -1 < w := by
  by_contra hh
  have hw : w ≤ -1 := not_lt.1 hh
  have k : U * V * (U + V - 2 * w) ≤ 5 * (U * V - w ^ 2) := by
    rw [← l1]; linarith [mul_le_mul_of_nonneg_left five D0.le]
  have w2 : 1 ≤ w ^ 2 := by nlinarith
  have S0 : 0 < U * V := by positivity
  have k0 := mul_nonneg S0.le (by linarith : 0 ≤ U + V - 2 * w - 4)
  have k1 : 5 ≤ U * V := by linarith
  have k2 : 4 < U + V := by
    by_contra h
    have := sq_nonneg (U - V)
    have : (U + V) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by linarith) (not_lt.1 h) 2
    linarith
  have k3 := mul_pos S0 (by linarith : 0 < U + V - 2 * w - 5)
  linarith

/-- **Section 2**: `S L ≤ 5`, and `w > -1`. -/
theorem Pattern.bounds {x : Fin 28 → E} (H : Pattern x) {a b : Fin 28 → ℝ} (F : Flat x a b) :
    let U := a 13 ^ 2 + b 13 ^ 2; let V := a 14 ^ 2 + b 14 ^ 2; let w := a 13 * a 14 + b 13 * b 14; let L := a 12 ^ 2 + b 12 ^ 2
    9 * ⟪x 16, x 18⟫_ℝ ^ 2 ≤ ⟪x 16, x 16⟫_ℝ * ⟪x 18, x 18⟫_ℝ ∧ 2 / 3 ≤ cosSq (x 27) (x 10) + cosSq (x 27) (x 12) ∧ U * V * L ≤ 5 ∧ -1 < w := by
  intro U V w L
  have N := H.numbers F
  have T1 := H.triple (0, 1, 2) (by decide); have T2 := H.triple (6, 7, 8) (by decide)
  have c := fun e he => H.contact e he
  have third := third_bound (H.ne_zero 0) (H.ne_zero 1) (H.ne_zero 2) (H.ne_zero 6) (H.ne_zero 7) (H.ne_zero 8) T1.1 T1.2.1 T1.2.2 T2.1 T2.2.1 T2.2.2
    (c (2, 8) (by decide)) (c (0, 16) (by decide)) (c (6, 16) (by decide)) (c (1, 18) (by decide)) (c (7, 18) (by decide))
  obtain ⟨-, -, -, -, D0, hU, hV⟩ := N.table
  obtain ⟨l1, l2⟩ := N.lengths
  have lB := N.low 10 (by decide) (by decide); have lD := N.low 12 (by decide) (by decide)
  have sum : 2 * ((a 10 ^ 2 + b 10 ^ 2) * (a 12 ^ 2 + b 12 ^ 2)) ≤ 4 + (a 10 ^ 2 + b 10 ^ 2) + (a 12 ^ 2 + b 12 ^ 2) := by
    refine sum_of_third (κ := a 10 * a 12 + b 10 * b 12) lB lD (by nlinarith [sq_nonneg (a 10 * b 12 - b 10 * a 12)]) ?_
    obtain ⟨s, s0, ip⟩ := F.ip
    have t := third
    rw [ip 16 18 (by decide) (by decide), ip 16 16 (by decide) (by decide), ip 18 18 (by decide) (by decide)] at t
    have p1 := s0 16 (by decide); have p2 := s0 18 (by decide)
    have t' : 9 * (a 16 * a 18 + b 16 * b 18 + 1) ^ 2 ≤ (a 16 * a 16 + b 16 * b 16 + 1) * (a 18 * a 18 + b 18 * b 18 + 1) := by
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < s 16 ^ 2 * s 18 ^ 2)
      linarith
    exact third_scalar (by linarith) (by linarith) (N.mate 10 (by decide) (by decide)) (N.mate 12 (by decide) (by decide)) t'
  rw [l2] at sum
  have five := five_of lD sum
  exact ⟨third, cos_sum lB lD (by linarith [F.height 10 (by decide)]) (by linarith [F.height 12 (by decide)]) (by rw [l2]; exact sum), five,
    w_of hU hV D0 l1 five⟩

/-- The final inequality of section 3. -/
lemma final_ineq {S w : ℝ} (h1 : 1 ≤ S) (h5 : S ≤ 5) (w0 : 0 < w) (wS : w ^ 2 < S) :
    (S + 1) * (1 + w) * (2 * S * w - 1 - w ^ 2) < (S + w) * ((S + w) ^ 2 + 2 * (S - w ^ 2)) := by
  obtain ⟨t, ht⟩ : ∃ t, t = √S := ⟨_, rfl⟩
  have t2 : t ^ 2 = S := by rw [ht]; exact Real.sq_sqrt (by linarith)
  have t1 : 1 ≤ t := by rw [ht]; exact Real.one_le_sqrt.2 h1
  have t3 : t < 9 / 4 := by nlinarith
  have k1 : 0 ≤ w * (w - t) ^ 2 := by positivity
  have k2 : 0 ≤ (t - 1) * (S - w ^ 2) := mul_nonneg (by linarith) (by linarith)
  have k3 : 0 < 2 - S + 2 * t := by nlinarith
  have k4 : 0 ≤ S * (w * (w - t) ^ 2) := by positivity
  have k5 : 0 ≤ S * t * ((t - 1) * (S - w ^ 2)) := by positivity
  have k6 : 0 < S ^ 2 * (2 - S + 2 * t) := by positivity
  have e : (S + w) * ((S + w) ^ 2 + 2 * (S - w ^ 2)) - (S + 1) * (1 + w) * (2 * S * w - 1 - w ^ 2) =
      S * (w * (w - t) ^ 2) + 2 * (S * t * ((t - 1) * (S - w ^ 2))) + S ^ 2 * (2 - S + 2 * t) + (S * w + S + 1 + w + w ^ 2) := by
    rw [← t2]; ring
  have : 0 < S * w + S + 1 + w + w ^ 2 := by positivity
  linarith

/-- Equation (1) of section 3: `u v z` an orthogonal triple, `c ⟂ v`, `d ⟂ z`. -/
lemma parseval {u v z c d : E} (v0 : v ≠ 0) (z0 : z ≠ 0) (uv : ⟪u, v⟫_ℝ = 0) (uz : ⟪u, z⟫_ℝ = 0) (vz : ⟪v, z⟫_ℝ = 0)
    (cv : ⟪v, c⟫_ℝ = 0) (dz : ⟪z, d⟫_ℝ = 0) : ⟪d, c⟫_ℝ * ⟪u, u⟫_ℝ = ⟪d, u⟫_ℝ * ⟪u, c⟫_ℝ := by
  obtain ⟨g, x0, x1, y0, y2⟩ := exists_frame v0 z0 vz
  have tr : ∀ u v, ⟪u, v⟫_ℝ = g u 0 * g v 0 + g u 1 * g v 1 + g u 2 * g v 2 := fun u v => by rw [← g.inner_map_map, ip_coord]
  have x2 : g v 2 ≠ 0 := fun h => v0 (by have : g v = 0 := ext3 x0 x1 h
                                         simpa using this)
  have y1 : g z 1 ≠ 0 := fun h => z0 (by have : g z = 0 := ext3 y0 h y2
                                         simpa using this)
  rw [tr, x0, x1] at uv cv
  rw [tr, y0, y2] at uz dz
  have u2 : g u 2 = 0 := by simpa [x2] using uv
  have c2 : g c 2 = 0 := by simpa [x2] using cv
  have u1 : g u 1 = 0 := by simpa [y1] using uz
  have d1 : g d 1 = 0 := by simpa [y1] using dz
  simp only [tr, u2, c2, u1, d1]; ring

/-- The lengths and products of section 3.  `p = μ·e`, `q = μ·e'`; `A = |α|²`, `B = |β|²`, `G = |γ|²`; `Y = |μ|²`, `d = μ·δ`, `c = μ·γ`, `k = γ·δ`. -/
lemma products {U V w p q A B G Y d c k : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (D0 : 0 < U * V - w ^ 2)
    (g1 : (U * V - w ^ 2) * A = V * p * U - w * (p * (-1) + q * U) + U * q * (-1)) (g2 : (U * V - w ^ 2) * A = V * U * U - w * (U * (-1) + (-1) * U) + U * (-1) * (-1))
    (g3 : (U * V - w ^ 2) * B = V * p * U - w * (p * V + q * U) + U * q * V) (g4 : (U * V - w ^ 2) * B = V * U * U - w * (U * V + V * U) + U * V * V)
    (g5 : (U * V - w ^ 2) * Y = V * p * p - w * (p * q + q * p) + U * q * q) (g6 : (U * V - w ^ 2) * d = V * p * (-1) - w * (p * (-1) + q * (-1)) + U * q * (-1))
    (g7 : (U * V - w ^ 2) * c = V * p * (-1) - w * (p * V + q * (-1)) + U * q * V) (g8 : (U * V - w ^ 2) * G = V * (-1) * (-1) - w * ((-1) * V + V * (-1)) + U * V * V)
    (g9 : (U * V - w ^ 2) * k = V * (-1) * (-1) - w * ((-1) * (-1) + V * (-1)) + U * V * (-1)) :
    (U * V - w ^ 2) ^ 2 * (Y + 1) = (U * V - w ^ 2) ^ 2 + U * V * (U * V + 1 + 2 * w) * (U + V - 2 * w) ∧
    (U * V - w ^ 2) * (d + 1) = U - V - U * V + 2 * U * w - w ^ 2 ∧ (U * V - w ^ 2) * (G - k) = (V + 1) * (U * V + w) ∧
    (U * V - w ^ 2) * (G - c) = 2 * V * (U + 1) * (1 + w) := by
  have D1 := D0.ne'
  have e1 : p * (V * U + w) - q * (w * U + U) = V * U ^ 2 + 2 * w * U + U := by linear_combination g2 - g1
  have e2 : p * (V * U - w * V) + q * (U * V - w * U) = V * U ^ 2 - 2 * w * U * V + U * V ^ 2 := by linear_combination g4 - g3
  have det : U * (V + 1) ≠ 0 := by positivity
  have hp : (U * V - w ^ 2) * p = 2 * U * (U * V - w ^ 2) - U * (U * V - w * (V - 1) - V) :=
    mul_left_cancel₀ det (by linear_combination (U * V - w * U) * e1 + (w * U + U) * e2)
  have hq : (U * V - w ^ 2) * q = (V - 1) * (U * V - w ^ 2) - w * (U * V - w * (V - 1) - V) :=
    mul_left_cancel₀ det (by linear_combination -(V * U - w * V) * e1 + (V * U + w) * e2)
  refine ⟨mul_left_cancel₀ D1 ?_, mul_left_cancel₀ D1 ?_, by linear_combination g8 - g9, mul_left_cancel₀ D1 ?_⟩
  · linear_combination (U * V - w ^ 2) ^ 2 * g5 + V * ((U * V - w ^ 2) * p + (2 * U * (U * V - w ^ 2) - U * (U * V - w * (V - 1) - V))) * hp -
      2 * w * ((U * V - w ^ 2) * q * hp + (2 * U * (U * V - w ^ 2) - U * (U * V - w * (V - 1) - V)) * hq) +
      U * ((U * V - w ^ 2) * q + ((V - 1) * (U * V - w ^ 2) - w * (U * V - w * (V - 1) - V))) * hq
  · linear_combination (U * V - w ^ 2) * g6 + (w - V) * hp + (w - U) * hq
  · linear_combination (U * V - w ^ 2) * g8 - (U * V - w ^ 2) * g7 + (V + w * V) * hp - (w + U * V) * hq

/-- The inequalities of section 3. -/
lemma no_equality {U V w L : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (D0 : 0 < U * V - w ^ 2) (lD : 1 ≤ L) (five : U * V * L ≤ 5) (hw : -1 < w)
    (main : (V + 1) * (U * V + w) * ((U * V - w ^ 2) + U * V * (U * V + 1 + 2 * w) * L) = 2 * V * (U + 1) * (1 + w) * (U - V - U * V + 2 * U * w - w ^ 2)) :
    False := by
  obtain ⟨M, hM⟩ : ∃ M, M = U - V - U * V + 2 * U * w - w ^ 2 := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ'⟩ : ∃ Δ, Δ = U * V - w ^ 2 := ⟨_, rfl⟩
  have hΔ := hΔ'.symm
  rw [← hM, hΔ] at main
  rw [hΔ] at D0
  obtain ⟨S, hS⟩ : ∃ S, S = U * V := ⟨_, rfl⟩
  rw [← hS] at main five hΔ hM
  have US : U ≤ S := by rw [hS]; nlinarith
  have S1 : 1 ≤ S := hU.trans US
  have S5 : S ≤ 5 := by nlinarith
  have J0 : 0 < S + 1 + 2 * w := by nlinarith [sq_nonneg (1 + w)]
  have low : (S + w) ^ 2 + 2 * Δ ≤ Δ + S * (S + 1 + 2 * w) * L := by
    have : S * (S + 1 + 2 * w) * 1 ≤ S * (S + 1 + 2 * w) * L := mul_le_mul_of_nonneg_left lD (by positivity)
    rw [← hΔ]
    linarith
  have Sw : 0 < S + w := by linarith
  have pos : 0 < (S + w) ^ 2 + 2 * Δ := by positivity
  have w1 : 0 < 1 + w := by linarith
  have M0 : 0 < M := by
    have : 0 < 2 * V * (U + 1) * (1 + w) * M := by
      rw [← main]; exact mul_pos (mul_pos (by linarith) Sw) (by linarith)
    exact pos_of_mul_pos_right this (by positivity)
  have w0 : 0 < w := by
    by_contra hh
    nlinarith [mul_nonneg (by linarith : 0 ≤ U) (by linarith : 0 ≤ -w), sq_nonneg w]
  have M1 : M ≤ 2 * S * w - 1 - w ^ 2 := by
    rw [hM]
    have : 0 ≤ (U + 1) * (V - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg w0.le (sub_nonneg.2 US)]
  have c3 : 2 * V * (U + 1) ≤ (V + 1) * (S + 1) := by
    have : 0 ≤ (V - 1) * (S - 1) := mul_nonneg (by linarith) (by linarith)
    rw [hS] at this ⊢; linarith
  have fin := final_ineq S1 S5 w0 (by linarith)
  rw [hΔ] at fin
  have a1 : (V + 1) * ((S + w) * ((S + w) ^ 2 + 2 * Δ)) ≤ (V + 1) * (S + w) * (Δ + S * (S + 1 + 2 * w) * L) := by
    rw [mul_assoc]; gcongr
  have a2 : 2 * V * (U + 1) * (1 + w) * M ≤ (V + 1) * (S + 1) * (1 + w) * (2 * S * w - 1 - w ^ 2) := by
    gcongr
  have a3 := mul_lt_mul_of_pos_left fin (by linarith : 0 < V + 1)
  linarith

/-- Equation (1) in these numbers. -/
lemma equation {S V U w D L M m n a3 b3 a4 b4 a5 b5 : ℝ} (D1 : D ≠ 0) (l1 : D * L = U + V - 2 * w)
    (p' : (a4 * a5 + b4 * b5 + 1) * (m * m + n * n + 1) = (a4 * m + b4 * n + 1) * (m * a5 + n * b5 + 1))
    (c1 : (a3 ^ 2 + b3 ^ 2) * (a5 * a4 + b5 * b4 + 1) = a3 ^ 2 + b3 ^ 2 - (a3 * a4 + b3 * b4))
    (c2 : (a3 ^ 2 + b3 ^ 2) * (a5 * m + b5 * n + 1) = a3 ^ 2 + b3 ^ 2 - (a3 * m + b3 * n))
    (f1 : D ^ 2 * (m * m + n * n + 1) = D ^ 2 + S * (S + 1 + 2 * w) * (U + V - 2 * w)) (f2 : D * (m * a4 + n * b4 + 1) = M)
    (f3 : D * (a3 * a3 + b3 * b3 - (a3 * a4 + b3 * b4)) = (V + 1) * (S + w)) (f4 : D * (a3 * a3 + b3 * b3 - (m * a3 + n * b3)) = 2 * V * (U + 1) * (1 + w)) :
    (V + 1) * (S + w) * (D + S * (S + 1 + 2 * w) * L) = 2 * V * (U + 1) * (1 + w) * M := by
  have k : (a3 * a3 + b3 * b3 - (a3 * a4 + b3 * b4)) * (m * m + n * n + 1) = (m * a4 + n * b4 + 1) * (a3 * a3 + b3 * b3 - (m * a3 + n * b3)) := by
    linear_combination (a3 ^ 2 + b3 ^ 2) * p' - (m * m + n * n + 1) * c1 + (a4 * m + b4 * n + 1) * c2
  refine mul_left_cancel₀ (pow_ne_zero 2 D1) ?_
  have : (D * (a3 * a3 + b3 * b3 - (a3 * a4 + b3 * b4))) * (D ^ 2 * (m * m + n * n + 1)) =
      D * ((D * (m * a4 + n * b4 + 1)) * (D * (a3 * a3 + b3 * b3 - (m * a3 + n * b3)))) := by linear_combination D ^ 3 * k
  rw [f1, f2, f3, f4, ← l1] at this
  linear_combination D * this

/-- **Section 3**: in the ordinary pattern (`m₂ ⟂ D`), `m₀ = f₀` is impossible. -/
theorem Pattern.m0_ne_f0 {x : Fin 28 → E} (H : Pattern x) (ord : ⟪x 5, x 12⟫_ℝ = 0) : ¬Par (x 3) (x 0) := by
  intro hp
  obtain ⟨a, b, F⟩ := H.flat
  have N := H.numbers F
  obtain ⟨hA, hB, hC, hD, D0, hU, hV⟩ := N.table
  obtain ⟨l1, -⟩ := N.lengths
  obtain ⟨-, -, five, hw⟩ := H.bounds F
  have lD := N.low 12 (by decide) (by decide); have lC := N.low 11 (by decide) (by decide)
  have T := H.triple (3, 4, 5) (by decide)
  have p := parseval (H.ne_zero 4) (H.ne_zero 5) T.1 T.2.1 T.2.2 (H.contact (4, 17) (by decide)) ord
  -- replace `m₀` by `f₀`
  obtain ⟨r, r0, hr⟩ := hp
  rw [hr] at p
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real] at p
  obtain ⟨s, s0, ip⟩ := F.ip
  rw [ip 12 17 (by decide) (by decide), ip 0 0 (by decide) (by decide), ip 12 0 (by decide) (by decide), ip 0 17 (by decide) (by decide)] at p
  have s1 := s0 12 (by decide); have s2 := s0 17 (by decide); have s3 := s0 0 (by decide)
  have p' : (a 12 * a 17 + b 12 * b 17 + 1) * (a 0 * a 0 + b 0 * b 0 + 1) = (a 12 * a 0 + b 12 * b 0 + 1) * (a 0 * a 17 + b 0 * b 17 + 1) :=
    mul_left_cancel₀ (by positivity : r ^ 2 * s 12 * s 17 * s 0 ^ 2 ≠ 0) (by linear_combination p)
  have eC : (11 : Fin 28) + 6 = 17 := rfl
  have c1 := N.bar_ip 11 (by decide) (by decide) (a 12) (b 12); have c2 := N.bar_ip 11 (by decide) (by decide) (a 0) (b 0)
  rw [eC] at c1 c2
  -- the two conditions at `f₀`
  have fA := N.orth 0 15 (by decide) (by decide) (Or.inl (by decide)); have fB := N.orth 0 16 (by decide) (by decide) (Or.inl (by decide))
  have bA := N.bar_ip 9 (by decide) (by decide) (a 0) (b 0); have bB := N.bar_ip 10 (by decide) (by decide) (a 0) (b 0)
  have eA : (9 : Fin 28) + 6 = 15 := rfl
  have eB : (10 : Fin 28) + 6 = 16 := rfl
  rw [eA] at bA; rw [eB] at bB
  have mA : a 0 * a 9 + b 0 * b 9 = a 9 * a 9 + b 9 * b 9 := by linear_combination bA - (a 9 ^ 2 + b 9 ^ 2) * fA
  have mB : a 0 * a 10 + b 0 * b 10 = a 10 * a 10 + b 10 * b 10 := by linear_combination bB - (a 10 ^ 2 + b 10 ^ 2) * fB
  have gm := fun y1 y2 z1 z2 => Numbers.gram (a := a) (b := b) y1 y2 z1 z2
  have g1 := gm (a 0) (b 0) (a 9) (b 9); have g2 := gm (a 9) (b 9) (a 9) (b 9)
  have g3 := gm (a 0) (b 0) (a 10) (b 10); have g4 := gm (a 10) (b 10) (a 10) (b 10)
  have g5 := gm (a 0) (b 0) (a 0) (b 0); have g6 := gm (a 0) (b 0) (a 12) (b 12); have g7 := gm (a 0) (b 0) (a 11) (b 11)
  have g8 := gm (a 11) (b 11) (a 11) (b 11); have g9 := gm (a 11) (b 11) (a 12) (b 12)
  simp only [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2, hD.1, hD.2] at g1 g2 g3 g4 g5 g6 g7 g8 g9
  rw [mA] at g1; rw [mB] at g3
  obtain ⟨f1, f2, f3, f4⟩ := products (Y := a 0 * a 0 + b 0 * b 0) (d := a 0 * a 12 + b 0 * b 12) (c := a 0 * a 11 + b 0 * b 11) (k := a 11 * a 12 + b 11 * b 12)
    (G := a 11 * a 11 + b 11 * b 11) hU hV D0 g1 g2 g3 g4 g5 g6 g7 g8 g9
  refine no_equality hU hV D0 lD five hw ?_
  generalize (a 13 ^ 2 + b 13 ^ 2) = U at *
  generalize (a 14 ^ 2 + b 14 ^ 2) = V at *
  generalize a 13 * a 14 + b 13 * b 14 = w at *
  exact equation D0.ne' l1 p' c1 c2 f1 f2 f3 f4

/-! ### The mirror `E ↔ F` -/

/-- Exchange of `E, F`, of `A, C`, of `f, g` and of `m₀, m₁`. -/
def mir : Fin 28 → Fin 28 := ![6, 7, 8, 4, 3, 5, 0, 1, 2, 11, 10, 9, 12, 14, 13, 17, 16, 15, 18, 20, 19, 23, 22, 21, 24, 26, 25, 27]

theorem Pattern.mirror {x : Fin 28 → E} (H : Pattern x) : Pattern fun i => x (mir i) := by
  refine ⟨fun i => H.ne_zero _, fun t ht => ?_, fun e he => ?_, fun i hi => H.active _ ?_, fun i h1 h2 => H.low _ ?_ ?_, fun h => H.differ ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  · have k : ∀ t ∈ triples, (mir t.1, mir t.2.1, mir t.2.2) ∈ triples ∨ (mir t.2.1, mir t.1, mir t.2.2) ∈ triples := ball (by decide +kernel)
    rcases k t ht with h | h
    · exact H.triple _ h
    · have := H.triple _ h
      exact ⟨ip_zero_comm this.1, this.2.2, this.2.1⟩
  · have k : ∀ e ∈ contacts ++ polar, (mir e.1, mir e.2) ∈ contacts ++ polar ∨ (mir e.2, mir e.1) ∈ contacts ++ polar := ball (by decide +kernel)
    rcases k e he with h | h
    · exact H.contact _ h
    · exact ip_zero_comm (H.contact _ h)
  · revert i; decide
  · revert i; decide
  · revert i; decide

/-- **Section 3**, the mirror image: `m₁ = g₀` is impossible. -/
theorem Pattern.m1_ne_g0 {x : Fin 28 → E} (H : Pattern x) (ord : ⟪x 5, x 12⟫_ℝ = 0) : ¬Par (x 4) (x 6) :=
  H.mirror.m0_ne_f0 ord

/-- Last lines of section 1: `m₁ = B̄` is impossible. -/
theorem Pattern.m1_ne_barB {x : Fin 28 → E} (H : Pattern x) : ¬Par (x 4) (x 16) := by
  intro hp
  obtain ⟨a, b, F⟩ := H.flat
  have N := H.numbers F
  obtain ⟨s, s0, ip⟩ := F.ip
  have z := (hp.orth ⟨1, one_ne_zero, (one_smul _ _).symm⟩).1 (H.contact (4, 17) (by decide))
  rw [ip 16 17 (by decide) (by decide)] at z
  have z := (mul_eq_zero.1 z).resolve_left (mul_ne_zero (s0 16 (by decide)) (s0 17 (by decide)))
  obtain ⟨-, hB, hC, -, -, hU, hV⟩ := N.table
  have b1 := N.bar_ip 10 (by decide) (by decide) (a 17) (b 17); have b2 := N.bar_ip 11 (by decide) (by decide) (a 10) (b 10)
  have e1 : (10 : Fin 28) + 6 = 16 := rfl
  have e2 : (11 : Fin 28) + 6 = 17 := rfl
  rw [e1, z] at b1; rw [e2] at b2
  have l1 := N.low 10 (by decide) (by decide); have l2 := N.low 11 (by decide) (by decide)
  -- `β·γ = -|β|²|γ|²`
  have k : a 10 * a 11 + b 10 * b 11 = -((a 10 ^ 2 + b 10 ^ 2) * (a 11 ^ 2 + b 11 ^ 2)) := by
    linear_combination b2 - (a 11 ^ 2 + b 11 ^ 2) * b1
  have sq : (a 10 + a 11) ^ 2 + (b 10 + b 11) ^ 2 ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.2 l1) (sub_nonneg.2 l2)]
  have s1 : a 10 + a 11 = 0 := by nlinarith [sq_nonneg (a 10 + a 11), sq_nonneg (b 10 + b 11)]
  have s2 : b 10 + b 11 = 0 := by nlinarith [sq_nonneg (a 10 + a 11), sq_nonneg (b 10 + b 11)]
  have := hB.2; have := hC.2
  have : 2 * (a 14 ^ 2 + b 14 ^ 2) = 0 := by linear_combination a 14 * s1 + b 14 * s2 - hB.2 - hC.2
  linarith

/-- The mirror image: `m₀ = B̄` is impossible. -/
theorem Pattern.m0_ne_barB {x : Fin 28 → E} (H : Pattern x) : ¬Par (x 3) (x 16) := H.mirror.m1_ne_barB

/-! ### Section 4 -/

/-- The 26 positions as positions of the pattern: position 5 is `D̄`, position 21 is `H_B`. -/
def sec : Fin 26 → Fin 28 := ![0, 1, 2, 3, 4, 18, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27]

/-- `a` and `b` are joined by a contact or lie in one triple. -/
def joined (a b : Fin 28) : Bool := (contacts ++ polar).any (fun e => e.1 == a && e.2 == b) ||
  triples.any fun t => (t.1 == a && t.2.1 == b) || (t.1 == a && t.2.2 == b) || (t.2.1 == a && t.2.2 == b)

lemma Pattern.joined_orth {x : Fin 28 → E} (H : Pattern x) {i j : Fin 28} (h : joined i j = true) : ⟪x i, x j⟫_ℝ = 0 := by
  rcases (Bool.or_eq_true_iff.1 h) with h | h
  · obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1, ← h.2]; exact H.contact e he
  · obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h
    have := H.triple t ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, h'⟩ <;> rw [← h, ← h']
    exacts [this.1, this.2.1, this.2.2]

/-- If `H_B = H_D`, the chart of 056ao2 applies to every pattern. -/
theorem Pattern.outer {x : Fin 28 → E} (H : Pattern x) (hBD : Par (x 22) (x 24)) : Outer fun i => x (sec i) := by
  have rf : ∀ i, Par (x i) (x i) := fun i => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have hD := H.triple (12, 18, 24) (by decide)
  have k : ∀ a b, G26.Adj a b → (a ≠ 3 ∧ a ≠ 4) → (b ≠ 3 ∧ b ≠ 4) → joined (sec a) (sec b) = true ∨ joined (sec b) (sec a) = true ∨
      (b = 21 ∧ (a = 5 ∨ a = 12)) ∨ (a = 21 ∧ (b = 5 ∨ b = 12)) := by decide +kernel
  have o1 : ⟪x 18, x 22⟫_ℝ = 0 := ((rf 18).orth hBD).2 hD.2.2
  have o2 : ⟪x 12, x 22⟫_ℝ = 0 := ((rf 12).orth hBD).2 hD.2.1
  obtain ⟨a, b, F⟩ := H.flat
  have N := H.numbers F
  refine ⟨fun i => H.ne_zero _, fun a b h h1 h2 => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases k a b h h1 h2 with h | h | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    exacts [H.joined_orth h, ip_zero_comm (H.joined_orth h), o1, o2, ip_zero_comm o1, ip_zero_comm o2]
  · exact H.active 12 (by decide) ((h.symm.orth (rf 12)).2 (ip_zero_comm hD.1))
  · exact H.active 18 (by decide) ((h.symm.orth (rf 18)).2 hD.1)
  · exact H.active 13 (by decide) (ip_zero_comm ((h.orth (rf 27)).2 (H.contact (22, 27) (by decide))))
  · exact H.active 14 (by decide) (ip_zero_comm ((h.orth (rf 27)).2 (H.contact (22, 27) (by decide))))
  · -- `E = F` contradicts the table
    obtain ⟨s, s0, ip⟩ := F.ip
    have z := ((rf 9).orth h).2 (H.contact (9, 14) (by decide))
    change ⟪x 9, x 13⟫_ℝ = 0 at z
    rw [ip 9 13 (by decide) (by decide)] at z
    have z := (mul_eq_zero.1 z).resolve_left (mul_ne_zero (s0 9 (by decide)) (s0 13 (by decide)))
    obtain ⟨hA, -, -, -, -, hU, -⟩ := N.table
    linarith [hA.1]

/-- **Section 4**: `H_A = H_C` is impossible, in both patterns. -/
theorem Pattern.HA_ne_HC {x : Fin 28 → E} (H : Pattern x) : ¬Par (x 21) (x 23) := by
  intro hp
  have rf : ∀ i, Par (x i) (x i) := fun i => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨a, b, F⟩ := H.flat
  have N := H.numbers F
  obtain ⟨hA, hB, hC, hD, D0, hU, hV⟩ := N.table
  -- two active rays with the same normal are collinear in the chart
  have col : ∀ i j h : Fin 28, i < 21 → j < 21 → 21 ≤ h → h < 27 → ⟪x i, x h⟫_ℝ = 0 → ⟪x j, x h⟫_ℝ = 0 → a i * b j = b i * a j := by
    intro i j h hi hj h1 h2 o1 o2
    obtain ⟨p, q, n, e, k⟩ := F.polar i h hi h1 h2 o1
    have e' := (k j hj).1 o2
    by_cases hp : p = 0
    · have hq : q ≠ 0 := fun h => n ⟨hp, h⟩
      rw [hp] at e e'
      have e1 : b i = 0 := by simpa [hq] using e
      have e2 : b j = 0 := by simpa [hq] using e'
      rw [e1, e2]; ring
    · exact mul_left_cancel₀ hp (by linear_combination b j * e - b i * e')
  have c := col 9 11 21 (by decide) (by decide) (by decide) (by decide) (H.triple (9, 15, 21) (by decide)).2.1
    (((rf 11).orth hp).2 (H.triple (11, 17, 23) (by decide)).2.1)
  have S1 : (a 13 ^ 2 + b 13 ^ 2) * (a 14 ^ 2 + b 14 ^ 2) = 1 := by
    have : (a 9 * a 13 + b 9 * b 13) * (a 11 * a 14 + b 11 * b 14) - (a 9 * a 14 + b 9 * b 14) * (a 11 * a 13 + b 11 * b 13) =
      (a 9 * b 11 - b 9 * a 11) * (a 13 * b 14 - b 13 * a 14) := by ring
    rw [hA.1, hA.2, hC.1, hC.2, c, sub_self, zero_mul] at this
    linarith
  have U1 : a 13 ^ 2 + b 13 ^ 2 = 1 := by nlinarith
  have V1 : a 14 ^ 2 + b 14 ^ 2 = 1 := by nlinarith
  -- then `β = -δ`, so `H_B = H_D`
  rw [U1, V1] at hB
  have d0 : a 13 * b 14 - b 13 * a 14 ≠ 0 := fun h => by
    have : (a 13 ^ 2 + b 13 ^ 2) * (a 14 ^ 2 + b 14 ^ 2) - (a 13 * a 14 + b 13 * b 14) ^ 2 = 0 := by linear_combination (a 13 * b 14 - b 13 * a 14) * h
    linarith
  have s1 : a 10 = -a 12 := mul_left_cancel₀ d0 (by linear_combination b 14 * hB.1 - b 13 * hB.2 + b 14 * hD.1 - b 13 * hD.2)
  have s2 : b 10 = -b 12 := mul_left_cancel₀ d0 (by linear_combination a 13 * hB.2 - a 14 * hB.1 + a 13 * hD.2 - a 14 * hD.1)
  have hBD : Par (x 22) (x 24) := by
    have oB := H.triple (10, 16, 22) (by decide); have oD := H.triple (12, 18, 24) (by decide)
    obtain ⟨p, q, n, e, k⟩ := F.polar 12 24 (by decide) (by decide) (by decide) oD.2.1
    have o := (k 10 (by decide)).2 (by rw [s1, s2]; linear_combination -e)
    have c0 : cr (x 27) (x 10) ≠ 0 := by
      intro e
      have k : ⟪cr (x 27) (x 10), cr (x 27) (x 10)⟫_ℝ = ⟪x 27, x 27⟫_ℝ * ⟪x 10, x 10⟫_ℝ - ⟪x 27, x 10⟫_ℝ ^ 2 := by
        simp only [ip_coord]; simp [cr]; ring
      rw [e, inner_zero_left] at k
      have l := H.low 10 (by decide) (by decide)
      have p := mul_pos (real_inner_self_pos.2 (H.ne_zero 27)) (real_inner_self_pos.2 (H.ne_zero 10))
      rw [cosSq, div_le_iff₀ p] at l
      linarith
    exact (par_cr (ip_zero_comm (H.contact (22, 27) (by decide))) oB.2.1 (H.ne_zero 22) c0).trans
      (par_cr (ip_zero_comm (H.contact (24, 27) (by decide))) o (H.ne_zero 24) c0).symm
  obtain ⟨g, h, r, h0, r0, q, eP⟩ := (H.outer hBD).exists_chart
  have q1 := q 25 (by decide) (by decide); have q2 := q 13 (by decide) (by decide)
  have e := cosSq_par q1 q2
  have e0 : cosSq (g (x 27)) (g (x 13)) = cosSq (x 27) (x 13) := by simp only [cosSq, g.inner_map_map]
  have e1 := F.height 13 (by decide)
  have e2 : cosSq (std h r 25) (std h r 13) = r ^ 2 / (1 + h ^ 2 + r ^ 2) := by
    simp only [cosSq, ip_coord]; simp [std, tab]; field_simp
  change cosSq (g (x 27)) (g (x 13)) = _ at e
  rw [e0, e2] at e
  rw [e, show 1 + a 13 ^ 2 + b 13 ^ 2 = 2 by linarith] at e1
  have T1 : r ^ 2 = 1 + h ^ 2 := by field_simp at e1; linarith
  rw [T1] at eP
  have v0 : 0 < h ^ 2 := by positivity
  generalize h ^ 2 = v at *
  have id : eqP v (1 + v) = 16 * (1 + v) ^ 2 * (2 * (1 - v ^ 2) ^ 2 + v * (1 - v ^ 2 + v ^ 4) + 2 * v ^ 4) := by unfold eqP; ring
  have : 0 < 1 - v ^ 2 + v ^ 4 := by nlinarith [sq_nonneg (v ^ 2 - 1 / 2)]
  have : 0 < eqP v (1 + v) := by rw [id]; positivity
  linarith

end NineTriples
