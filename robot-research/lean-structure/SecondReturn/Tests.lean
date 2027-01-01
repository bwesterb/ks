import ReturnTypes.EightType
import SecondInterior.End

/-! # Type 9 (064zn): coordinates and the tests on two stars (064zn1, section 2) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SecondReturn

/-- The coordinates of 064zn1, section 1: `C = (-bt,u,1)`, `D = (1,0,-bm)`, `E = (1,b,-bz)`, `z = u+M`. -/
def Nin (b u a t m z M : ℝ) : Prop := 0 < b ∧ a ≠ 0 ∧ (t ≠ 0 ∧ m ≠ 0 ∧ z ≠ 0 ∧ M ≠ 0) ∧ t * (1 + a ^ 2) = u - a ∧ b ^ 2 * (M * t) = 1 + u ^ 2 ∧ z = u + M ∧
  ∃ (Y : Type) (y : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (z' : Fin 5 → Y) (ax : Fin 3 → Y), Five y F t₀ single z' ax ∧
  y (z' 0) = !₂[1, 0, 0] ∧ y (z' 1) = !₂[1, b, 0] ∧ y (z' 2) = !₂[-(b * t), u, 1] ∧ y (z' 3) = !₂[1, 0, -(b * m)] ∧ y (z' 4) = !₂[1, b, -(b * z)] ∧
  (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[0, a, 1]) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[b, -1, a]) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[1 + a ^ 2, b, -(a * b)]

variable {b u a t m z M : ℝ}

theorem Nin.ut (h : Nin b u a t m z M) : u ≠ t := by
  obtain ⟨hb, a0, -, ht, hm, hz, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -⟩ := h
  rintro rfl; have := k.non 1 2 (by decide); rw [y1, y2, ip3] at this; exact this (by ring)

/-- **Drop A, B.** -/
theorem Nin.ab (h : Nin b u a t m z M) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (c1 : -n₁ ≤ u) (c2 : u ≤ l₁) (c3 : -n₂ ≤ b ^ 2 * t + u) (c4 : b ^ 2 * t + u ≤ l₂) (d1 : -n₂ ≤ 1 / m) (d2 : 1 / m ≤ l₂) (e1 : -n₁ ≤ -1 / z) (e2 : -1 / z ≤ l₁)
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + b ^ 2) (c12 : n₁ * l₂ < 1 + b ^ 2) (c21 : n₂ * l₁ < 1 + b ^ 2) : False := by
  obtain ⟨hb, a0, ⟨-, m0, z0, -⟩, ht, hm, hz, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -⟩ := h
  refine drop_bounds k (m := 0) (n := 1) (by decide) (G := ∅) Set.subsingleton_empty (fun j h => h.elim) (Or.inr ⟨by decide, by decide⟩) (N := !₂[0, 0, 1]) (w₁ := !₂[0, 1, 0]) (w₂ := !₂[-b, 1, 0])
    (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inl one_ne_zero)))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith)
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, -⟩)
  · fin_cases p
    · exact (p0 rfl).elim
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 2)); rw [y2]
      refine slope u (b ^ 2 * t + u) ?_ ?_ ?_ c1 c2 c3 c4 <;> rw [ip3]
      · norm_num
      · rw [ip3]; ring
      · rw [ip3]; ring
    · change Bd _ _ _ _ _ _ _ (y (q 3)); rw [y3]
      refine slope 0 (1 / m) ?_ ?_ ?_ (by linarith) hl₁ d1 d2 <;> rw [ip3]
      · have := mul_ne_zero hb.ne' m0; intro e; apply this; linarith
      · rw [ip3]; ring
      · rw [ip3]; field_simp; ring
    · change Bd _ _ _ _ _ _ _ (y (q 4)); rw [y4]
      refine slope (-1 / z) 0 ?_ ?_ ?_ e1 e2 (by linarith) hl₂ <;> rw [ip3]
      · have := mul_ne_zero hb.ne' z0; intro e; apply this; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; ring
  · exact hj.elim

/-- **Drop B, E** and prescribe the axis of `B`. -/
theorem Nin.be (h : Nin b u a t m z M) (J0 : b ^ 2 * t + u ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₂ ≤ -z) (a2 : -z ≤ l₂) (c1 : -n₁ ≤ 1 / (b ^ 2 * t + u)) (c2 : 1 / (b ^ 2 * t + u) ≤ l₁) (c3 : -n₂ ≤ (1 + b ^ 2 + b ^ 2 * z * (u - t)) / (b ^ 2 * t + u)) (c4 : (1 + b ^ 2 + b ^ 2 * z * (u - t)) / (b ^ 2 * t + u) ≤ l₂)
    (d1 : -n₁ ≤ m) (d2 : m ≤ l₁) (d3 : -n₂ ≤ m * (1 + b ^ 2) - z) (d4 : m * (1 + b ^ 2) - z ≤ l₂) (f1 : -n₁ ≤ -a / (1 + b ^ 2)) (f2 : -a / (1 + b ^ 2) ≤ l₁) (f3 : -n₂ ≤ -a) (f4 : -a ≤ l₂)
    (c11 : n₁ * l₁ * (1 + b ^ 2) < 1) (c22 : n₂ * l₂ < 1 + b ^ 2 + b ^ 2 * z ^ 2) (c12 : n₁ * l₂ * (1 + b ^ 2) < 1 + b ^ 2 + b ^ 2 * z ^ 2) (c21 : n₂ * l₁ * (1 + b ^ 2) < 1 + b ^ 2 + b ^ 2 * z ^ 2) : False := by
  obtain ⟨hb, a0, ⟨-, m0, z0, -⟩, ht, hm, hz, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, ⟨κ, κ0, fB⟩, -⟩ := h
  have H0 : 0 < 1 + b ^ 2 := by positivity
  refine drop_bounds k (m := 1) (n := 4) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[-b, 1, 0]) (w₁ := !₂[0, 0, 1]) (w₂ := !₂[b * z, b ^ 2 * z, 1 + b ^ 2])
    (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inr H0.ne')))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y4, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y4, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_right c22 H0; linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c12 H0; linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_right c21 H0; linarith)
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (q 0)); rw [y0]
      refine slope 0 (-z) ?_ ?_ ?_ (by linarith) hl₁ a1 a2 <;> rw [ip3]
      · intro e; apply hb.ne'; linarith
      · rw [ip3]; ring
      · rw [ip3]; ring
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 2)); rw [y2]
      refine slope _ _ ?_ ?_ ?_ c1 c2 c3 c4 <;> rw [ip3]
      · intro e; apply J0; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; field_simp; ring
    · change Bd _ _ _ _ _ _ _ (y (q 3)); rw [y3]
      refine slope m (m * (1 + b ^ 2) - z) ?_ ?_ ?_ d1 d2 d3 d4 <;> rw [ip3]
      · intro e; apply hb.ne'; linarith
      · rw [ip3]; ring
      · rw [ip3]; ring
    · exact (p1 rfl).elim
  · rw [Set.mem_singleton_iff.1 hj, fB, smv]
    refine slope (-a / (1 + b ^ 2)) (-a) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · have := mul_ne_zero κ0 H0.ne'; intro e; apply this; linarith
    · rw [ip3]; field_simp; ring
    · rw [ip3]; ring

/-- **Drop A, D** and prescribe the axis of `A`. -/
theorem Nin.ad (h : Nin b u a t m z M) (u0 : u ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (b1 : -n₂ ≤ m) (b2 : m ≤ l₂) (c1 : -n₁ ≤ 1 / u) (c2 : 1 / u ≤ l₁) (c3 : -n₂ ≤ (1 - b ^ 2 * m * t) / u) (c4 : (1 - b ^ 2 * m * t) / u ≤ l₂) (e1 : -n₁ ≤ -z) (e2 : -z ≤ l₁) (e3 : -n₂ ≤ m - z) (e4 : m - z ≤ l₂)
    (f1 : -n₁ ≤ 1 / a) (f2 : 1 / a ≤ l₁) (f3 : -n₂ ≤ 1 / a) (f4 : 1 / a ≤ l₂)
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + b ^ 2 * m ^ 2) (c12 : n₁ * l₂ < 1 + b ^ 2 * m ^ 2) (c21 : n₂ * l₁ < 1 + b ^ 2 * m ^ 2) : False := by
  obtain ⟨hb, a0, ⟨-, m0, z0, -⟩, ht, hm, hz, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, -, -⟩ := h
  refine drop_bounds k (m := 0) (n := 3) (by decide) (G := {0}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨0, rfl⟩) (N := !₂[0, 1, 0]) (w₁ := !₂[0, 0, 1]) (w₂ := !₂[b * m, 0, 1])
    (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero)))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [ip3]; linarith) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith)
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 1)); rw [y1]
      refine slope 0 m ?_ ?_ ?_ (by linarith) hl₁ b1 b2 <;> rw [ip3]
      · intro e; apply hb.ne'; linarith
      · rw [ip3]; ring
      · rw [ip3]; ring
    · change Bd _ _ _ _ _ _ _ (y (q 2)); rw [y2]
      refine slope (1 / u) ((1 - b ^ 2 * m * t) / u) ?_ ?_ ?_ c1 c2 c3 c4 <;> rw [ip3]
      · intro e; apply u0; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; field_simp; ring
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 4)); rw [y4]
      refine slope (-z) (m - z) ?_ ?_ ?_ e1 e2 e3 e4 <;> rw [ip3]
      · intro e; apply hb.ne'; linarith
      · rw [ip3]; ring
      · rw [ip3]; ring
  · rw [Set.mem_singleton_iff.1 hj, fA, smv]
    refine slope (1 / a) (1 / a) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · have := mul_ne_zero κ0 a0; intro e; apply this; linarith
    · rw [ip3]; field_simp; ring
    · rw [ip3]; field_simp; ring

/-- **Drop C, E** and prescribe the axis of `C`; `f = (1+ua)/(u-a)`, `h = L/t-u = b²M-u`, `U = E·E`. -/
theorem Nin.ce (h : Nin b u a t m z M) (U f g : ℝ) (hU : U = 1 + b ^ 2 + b ^ 2 * z ^ 2) (hg : g = b ^ 2 * M - u) (hf : f * (u - a) = 1 + u * a) (t0 : 0 < t) (M0 : 0 < M) (m2 : M - m ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₂ ≤ -((1 + u * z) / M)) (a2 : -((1 + u * z) / M) ≤ l₂) (b1 : -n₁ ≤ 1 / z) (b2 : 1 / z ≤ l₁) (b3 : -n₂ ≤ g) (b4 : g ≤ l₂)
    (d1 : -n₁ ≤ u * m / (M - m)) (d2 : u * m / (M - m) ≤ l₁) (d3 : -n₂ ≤ -((1 + u * z + m * g) / (M - m))) (d4 : -((1 + u * z + m * g) / (M - m)) ≤ l₂)
    (f1 : -n₁ ≤ f * t / (M + t)) (f2 : f * t / (M + t) ≤ l₁) (f3 : -n₂ ≤ f) (f4 : f ≤ l₂)
    (c11 : n₁ * l₁ * (M + t) < t) (c22 : n₂ * l₂ < U) (c12 : n₁ * l₂ * (M + t) < t * U) (c21 : n₂ * l₁ * (M + t) < t * U) : False := by
  obtain ⟨hb, a0, ⟨-, m0, z0, -⟩, ht, hm, hz, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, -, ⟨κ, κ0, fC⟩⟩ := h
  have U0 : 0 < U := by rw [hU]; positivity
  have L0 : 0 < 1 + u ^ 2 := by positivity
  have mt : 0 < M + t := by positivity
  have a2' : 0 < 1 + a ^ 2 := by positivity
  obtain ⟨S, hS⟩ : ∃ S, S = b ^ 2 * M ^ 2 + (1 + u ^ 2) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have St : S * t = (1 + u ^ 2) * (M + t) := by rw [hS]; linear_combination M * hm
  have NN : -(b * M) * -(b * M) + -u * -u + -1 * -1 = S := by rw [hS]; ring
  have w11 : (0 : ℝ) * 0 + -1 * -1 + u * u = 1 + u ^ 2 := by ring
  have w12 : 0 * (b * (1 + u * z)) + -1 * -(1 + b ^ 2 * M * z) + u * -g = S := by rw [hS, hg, hz]; ring
  have w22 : b * (1 + u * z) * (b * (1 + u * z)) + -(1 + b ^ 2 * M * z) * -(1 + b ^ 2 * M * z) + -g * -g = U * S := by rw [hS, hg, hU, hz]; ring
  have up : ∀ p R : ℝ, p * (M + t) < t * R → p * S < (1 + u ^ 2) * R := fun p R i => by
    refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
    have := mul_lt_mul_of_pos_left i L0
    have e : p * S * t = (1 + u ^ 2) * (p * (M + t)) := by linear_combination p * St
    rw [e]; linarith
  refine drop_bounds k (m := 2) (n := 4) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[-(b * M), -u, -1]) (w₁ := !₂[0, -1, u]) (w₂ := !₂[b * (1 + u * z), -(1 + b ^ 2 * M * z), -g])
    (nz (Or.inr (Or.inr (by norm_num)))) (nz (Or.inr (Or.inl (by norm_num)))) ?_
    (by rw [ip3]; ring) (by rw [ip3, hg, hz]; ring) (by rw [y2, ip3]; linear_combination hm) (by rw [y4, ip3, hz]; ring) (by rw [y2, ip3]; ring) (by rw [y4, ip3, hg]; ring) (by rw [ip3, w12]; exact S0.le) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3, NN, w11]; have := up (n₁ * l₁) 1 (by linarith); linarith) (by rw [ip3, ip3, NN, w22]; exact mul_lt_mul_of_pos_right c22 S0) (by rw [ip3, ip3, ip3, ip3, NN, w11, w12, w22]; have := mul_lt_mul_of_pos_right (up _ _ c12) S0; linarith) (by rw [ip3, ip3, ip3, ip3, NN, w11, w12, w22]; have := mul_lt_mul_of_pos_right (up _ _ c21) S0; linarith)
  · intro e; have := w22; rw [← ip3, e, inner_zero_left] at this; exact (mul_pos U0 S0).ne this
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (q 0)); rw [y0]
      refine slope 0 _ ?_ ?_ ?_ (by linarith) hl₁ a1 a2 <;> rw [ip3]
      · have := mul_pos hb M0; intro e; linarith
      · rw [ip3]; ring
      · rw [ip3]; field_simp; ring
    · change Bd _ _ _ _ _ _ _ (y (q 1)); rw [y1]
      have e : 1 * -(b * M) + b * -u + 0 * -1 = -(b * z) := by rw [hz]; ring
      refine slope _ _ ?_ ?_ ?_ b1 b2 b3 b4 <;> rw [ip3]
      · rw [e]; exact neg_ne_zero.2 (mul_ne_zero hb.ne' z0)
      · rw [ip3, e]; field_simp; ring
      · rw [ip3, e, hg, hz]; ring
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 3)); rw [y3]
      have e : 1 * -(b * M) + 0 * -u + -(b * m) * -1 = -(b * (M - m)) := by ring
      refine slope _ _ ?_ ?_ ?_ d1 d2 d3 d4 <;> rw [ip3]
      · rw [e]; exact neg_ne_zero.2 (mul_ne_zero hb.ne' m2)
      · rw [ip3, e]; field_simp; ring
      · rw [ip3, e]; field_simp; ring
    · exact (p1 rfl).elim
  · rw [Set.mem_singleton_iff.1 hj, fC, smv]
    have e0 : κ * (1 + a ^ 2) * -(b * M) + κ * b * -u + κ * -(a * b) * -1 = -(κ * b * (1 + a ^ 2) * (M + t)) := by linear_combination κ * b * ht
    have ft : f * t * (1 + a ^ 2) = 1 + u * a := by rw [mul_assoc, ht]; exact hf
    refine slope (f * t / (M + t)) f ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · rw [e0]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero κ0 hb.ne') a2'.ne') mt.ne')
    · rw [ip3, e0]; field_simp; linear_combination b * ft
    · rw [ip3, e0, hg, hz]
      refine mul_left_cancel₀ t0.ne' ?_
      linear_combination κ * b * (M + t) * ft + κ * b * (1 + u * (u + M)) * ht + κ * b * (a - (u + M)) * hm

end SecondReturn
