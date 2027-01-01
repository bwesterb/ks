import ReturnTypes.Front

/-! # Type 8 (064zl): the tests on two stars -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ReturnTypes

theorem nz {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : (!₂[a, b, c] : E) ≠ 0 := fun e => by
  have e0 := congrArg (fun v : E => v 0) e; have e1 := congrArg (fun v : E => v 1) e; have e2 := congrArg (fun v : E => v 2) e; simp at e0 e1 e2
  rcases h with h | h | h; exacts [h e0, h e1, h e2]

/-- A ray with slopes `α`, `β`. -/
theorem slope {N w₁ w₂ v : E} {l₁ n₁ l₂ n₂ : ℝ} (α β : ℝ) (h0 : ⟪v, N⟫_ℝ ≠ 0) (g1 : ⟪v, w₁⟫_ℝ = α * ⟪v, N⟫_ℝ) (g2 : ⟪v, w₂⟫_ℝ = β * ⟪v, N⟫_ℝ) (i1 : -n₁ ≤ α) (i2 : α ≤ l₁) (i3 : -n₂ ≤ β) (i4 : β ≤ l₂) :
    Bd N w₁ w₂ l₁ n₁ l₂ n₂ v := by
  have M : 0 ≤ ⟪v, N⟫_ℝ ^ 2 := sq_nonneg _
  have j1 := mul_le_mul_of_nonneg_right i1 M; have j2 := mul_le_mul_of_nonneg_right i2 M; have j3 := mul_le_mul_of_nonneg_right i3 M; have j4 := mul_le_mul_of_nonneg_right i4 M
  unfold Bd; rw [g1, g2]; refine ⟨h0, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The coordinates of 064zl, section 1: `C = (-bt,u,1)`, `D = (1,0,-bm)`, `E = (1,b,-bz)`. -/
def Ret (b u a t m z : ℝ) : Prop := 0 < b ∧ a ≠ 0 ∧ t * (1 + a ^ 2) = u - a ∧ b ^ 2 * (m * t) = 1 + u ^ 2 ∧ ∃ (Y : Type) (y : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (z' : Fin 5 → Y) (ax : Fin 3 → Y), Five y F t₀ single z' ax ∧
  y (z' 0) = !₂[1, 0, 0] ∧ y (z' 1) = !₂[1, b, 0] ∧ y (z' 2) = !₂[-(b * t), u, 1] ∧ y (z' 3) = !₂[1, 0, -(b * m)] ∧ y (z' 4) = !₂[1, b, -(b * z)] ∧
  (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[0, a, 1]) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[b, -1, a]) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[1 + a ^ 2, b, -(a * b)]

variable {b u a t m z : ℝ}

/-- No coordinate vanishes. -/
theorem Ret.ne (h : Ret b u a t m z) : t ≠ 0 ∧ m ≠ 0 ∧ z ≠ 0 ∧ u ≠ t := by
  obtain ⟨hb, a0, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -⟩ := h
  have L0 : 0 < 1 + u ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; rw [mul_zero, mul_zero] at hm; linarith
  · rintro rfl; rw [zero_mul, mul_zero] at hm; linarith
  · rintro rfl; exact k.sys.rays.not_parallel (q 1) (q 4) (k.inj _ _ (by decide)) 1 (by rw [y1, y4, one_smul]; exact v3 rfl rfl (by ring))
  · rintro rfl; have := k.non 1 2 (by decide); rw [y1, y2, ip3] at this; exact this (by ring)

/-- **Drop A, B.** -/
theorem Ret.ab (h : Ret b u a t m z) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (c1 : -n₁ ≤ u) (c2 : u ≤ l₁) (c3 : -n₂ ≤ b ^ 2 * t + u) (c4 : b ^ 2 * t + u ≤ l₂) (d1 : -n₂ ≤ 1 / m) (d2 : 1 / m ≤ l₂) (e1 : -n₁ ≤ -1 / z) (e2 : -1 / z ≤ l₁)
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + b ^ 2) (c12 : n₁ * l₂ < 1 + b ^ 2) (c21 : n₂ * l₁ < 1 + b ^ 2) : False := by
  obtain ⟨-, m0, z0, -⟩ := h.ne
  obtain ⟨hb, a0, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -⟩ := h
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
theorem Ret.be (h : Ret b u a t m z) (J0 : b ^ 2 * t + u ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₂ ≤ -z) (a2 : -z ≤ l₂) (c1 : -n₁ ≤ 1 / (b ^ 2 * t + u)) (c2 : 1 / (b ^ 2 * t + u) ≤ l₁) (c3 : -n₂ ≤ (1 + b ^ 2 + b ^ 2 * z * (u - t)) / (b ^ 2 * t + u)) (c4 : (1 + b ^ 2 + b ^ 2 * z * (u - t)) / (b ^ 2 * t + u) ≤ l₂)
    (d1 : -n₁ ≤ m) (d2 : m ≤ l₁) (d3 : -n₂ ≤ m * (1 + b ^ 2) - z) (d4 : m * (1 + b ^ 2) - z ≤ l₂) (f1 : -n₁ ≤ -a / (1 + b ^ 2)) (f2 : -a / (1 + b ^ 2) ≤ l₁) (f3 : -n₂ ≤ -a) (f4 : -a ≤ l₂)
    (c11 : n₁ * l₁ * (1 + b ^ 2) < 1) (c22 : n₂ * l₂ < 1 + b ^ 2 + b ^ 2 * z ^ 2) (c12 : n₁ * l₂ * (1 + b ^ 2) < 1 + b ^ 2 + b ^ 2 * z ^ 2) (c21 : n₂ * l₁ * (1 + b ^ 2) < 1 + b ^ 2 + b ^ 2 * z ^ 2) : False := by
  obtain ⟨-, m0, z0, -⟩ := h.ne
  obtain ⟨hb, a0, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, ⟨κ, κ0, fB⟩, -⟩ := h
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
theorem Ret.ad (h : Ret b u a t m z) (u0 : u ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (b1 : -n₂ ≤ m) (b2 : m ≤ l₂) (c1 : -n₁ ≤ 1 / u) (c2 : 1 / u ≤ l₁) (c3 : -n₂ ≤ -u) (c4 : -u ≤ l₂) (e1 : -n₁ ≤ -z) (e2 : -z ≤ l₁) (e3 : -n₂ ≤ m - z) (e4 : m - z ≤ l₂)
    (f1 : -n₁ ≤ 1 / a) (f2 : 1 / a ≤ l₁) (f3 : -n₂ ≤ 1 / a) (f4 : 1 / a ≤ l₂)
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + b ^ 2 * m ^ 2) (c12 : n₁ * l₂ < 1 + b ^ 2 * m ^ 2) (c21 : n₂ * l₁ < 1 + b ^ 2 * m ^ 2) : False := by
  obtain ⟨-, m0, z0, -⟩ := h.ne
  obtain ⟨hb, a0, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, -, -⟩ := h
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
      refine slope (1 / u) (-u) ?_ ?_ ?_ c1 c2 c3 c4 <;> rw [ip3]
      · intro e; apply u0; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; linear_combination (-1 : ℝ) * hm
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

/-- **Drop C, D** and prescribe the axis of `C`; `f = (1+ua)/(u-a)`. -/
theorem Ret.cd (h : Ret b u a t m z) (U f : ℝ) (hU : U = 1 + b ^ 2 * m ^ 2) (hf : f * (u - a) = 1 + u * a) (mt : m + t ≠ 0) (m1 : m + u ≠ 0) (m2 : m + u - z ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₂ ≤ -u) (a2 : -u ≤ l₂) (b1 : -n₁ ≤ 1 / (m + u)) (b2 : 1 / (m + u) ≤ l₁) (b3 : -n₂ ≤ (U - m * u) / (m + u)) (b4 : (U - m * u) / (m + u) ≤ l₂)
    (e1 : -n₁ ≤ (1 + u * z) / (m + u - z)) (e2 : (1 + u * z) / (m + u - z) ≤ l₁) (e3 : -n₂ ≤ (U - m * u + z * u) / (m + u - z)) (e4 : (U - m * u + z * u) / (m + u - z) ≤ l₂)
    (f1 : -n₁ ≤ f * t / (m + t)) (f2 : f * t / (m + t) ≤ l₁) (f3 : -n₂ ≤ f) (f4 : f ≤ l₂)
    (c11 : n₁ * l₁ * (U + u ^ 2) < 1 + u ^ 2) (c22 : n₂ * l₂ < U) (c12 : n₁ * l₂ * (U + u ^ 2) < (1 + u ^ 2) * U) (c21 : n₂ * l₁ * (U + u ^ 2) < (1 + u ^ 2) * U) : False := by
  obtain ⟨t0, m0, z0, -⟩ := h.ne
  obtain ⟨hb, a0, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, -, ⟨κ, κ0, fC⟩⟩ := h
  have U0 : 0 < U := by rw [hU]; positivity
  have V0 : 0 < U + u ^ 2 := by positivity
  have a2' : 0 < 1 + a ^ 2 := by positivity
  have hU' : U * t = t + (1 + u ^ 2) * m := by rw [hU]; linear_combination m * hm
  have NN : -(b * m) * -(b * m) + -u * -u + -1 * -1 = U + u ^ 2 := by rw [hU]; ring
  have w11 : (0 : ℝ) * 0 + -1 * -1 + u * u = 1 + u ^ 2 := by ring
  have w12 : 0 * (b * m * u) + -1 * -U + u * u = U + u ^ 2 := by ring
  have w22 : b * m * u * (b * m * u) + -U * -U + u * u = U * (U + u ^ 2) := by rw [hU]; ring
  refine drop_bounds k (m := 2) (n := 3) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[-(b * m), -u, -1]) (w₁ := !₂[0, -1, u]) (w₂ := !₂[b * m * u, -U, u])
    (nz (Or.inr (Or.inr (by norm_num)))) (nz (Or.inr (Or.inl (by norm_num)))) (nz (Or.inr (Or.inl (neg_ne_zero.2 U0.ne'))))
    (by rw [ip3]; ring) (by rw [ip3, hU]; ring) (by rw [y2, ip3]; linear_combination hm) (by rw [y3, ip3]; ring) (by rw [y2, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [ip3, w12]; exact V0.le) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3, NN, w11]; exact c11) (by rw [ip3, ip3, NN, w22]; exact mul_lt_mul_of_pos_right c22 V0) (by rw [ip3, ip3, ip3, ip3, NN, w11, w12, w22]; have := mul_lt_mul_of_pos_right c12 V0; linarith) (by rw [ip3, ip3, ip3, ip3, NN, w11, w12, w22]; have := mul_lt_mul_of_pos_right c21 V0; linarith)
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (q 0)); rw [y0]
      refine slope 0 (-u) ?_ ?_ ?_ (by linarith) hl₁ a1 a2 <;> rw [ip3]
      · have := mul_ne_zero hb.ne' m0; intro e; apply this; linarith
      · rw [ip3]; ring
      · rw [ip3]; ring
    · change Bd _ _ _ _ _ _ _ (y (q 1)); rw [y1]
      refine slope _ _ ?_ ?_ ?_ b1 b2 b3 b4 <;> rw [ip3]
      · have := mul_ne_zero hb.ne' m1; intro e; apply this; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; field_simp; ring
    · exact (p0 rfl).elim
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 4)); rw [y4]
      refine slope _ _ ?_ ?_ ?_ e1 e2 e3 e4 <;> rw [ip3]
      · have := mul_ne_zero hb.ne' m2; intro e; apply this; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; field_simp; ring
  · rw [Set.mem_singleton_iff.1 hj, fC, smv]
    have e0 : κ * (1 + a ^ 2) * -(b * m) + κ * b * -u + κ * -(a * b) * -1 = -(κ * b * (1 + a ^ 2) * (m + t)) := by linear_combination κ * b * ht
    have ft : f * t * (1 + a ^ 2) = 1 + u * a := by rw [mul_assoc, ht]; exact hf
    refine slope (f * t / (m + t)) f ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · rw [e0]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero κ0 hb.ne') a2'.ne') mt)
    · rw [ip3, e0]; field_simp; linear_combination b * ft
    · rw [ip3, e0]
      refine mul_left_cancel₀ t0 ?_
      linear_combination (-(κ * b)) * hU' + κ * b * (m + t) * ft + κ * b * m * u * ht

end ReturnTypes
