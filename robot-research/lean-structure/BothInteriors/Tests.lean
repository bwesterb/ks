import SecondReturn.Like

/-! # Type 10 (064zt, 064zp, 064zr): coordinates and the tests on two stars -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace BothInteriors

/-- The coordinates of 064zp, section 1: `C = (-bt,u,1)`, `D = (1,0,-bm)`, `E = (1,b,-bz)`; the equation is the word `R(C,D,E)`. -/
def Ten (b u a t m z : ℝ) : Prop := 0 < b ∧ a ≠ 0 ∧ (t ≠ 0 ∧ m ≠ 0 ∧ z ≠ 0) ∧ t * (1 + a ^ 2) = u - a ∧
  1 + u ^ 2 + b ^ 2 * (t * u) + b ^ 2 * (m * z * (u ^ 2 + b ^ 2 * t ^ 2)) = b ^ 2 * (t * z + m * (t - u)) ∧
  ∃ (Y : Type) (y : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (z' : Fin 5 → Y) (ax : Fin 3 → Y), Five y F t₀ single z' ax ∧
  y (z' 0) = !₂[1, 0, 0] ∧ y (z' 1) = !₂[1, b, 0] ∧ y (z' 2) = !₂[-(b * t), u, 1] ∧ y (z' 3) = !₂[1, 0, -(b * m)] ∧ y (z' 4) = !₂[1, b, -(b * z)] ∧
  (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[0, a, 1]) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[b, -1, a]) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[1 + a ^ 2, b, -(a * b)]

variable {b u a t m z : ℝ}

theorem Ten.ut (h : Ten b u a t m z) : u ≠ t := by
  obtain ⟨hb, a0, -, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -⟩ := h
  rintro rfl; have := k.non 1 2 (by decide); rw [y1, y2, ip3] at this; exact this (by ring)

theorem Ten.mt (h : Ten b u a t m z) : m + t ≠ 0 := by
  obtain ⟨hb, a0, -, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -⟩ := h
  intro e; have := k.non 2 3 (by decide); rw [y2, y3, ip3] at this; exact this (by linear_combination (-b) * e)

theorem Ten.zg (h : Ten b u a t m z) : z ≠ u - t := by
  obtain ⟨hb, a0, -, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -⟩ := h
  intro e; have := k.non 2 4 (by decide); rw [y2, y4, ip3] at this; exact this (by rw [e]; ring)

/-- Reflection in the plane of `A, B`. -/
theorem Ten.mirror (h : Ten b u a t m z) : Ten b (-u) (-a) (-t) (-m) (-z) := by
  obtain ⟨hb, a0, ⟨n1, n2, n3⟩, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, ⟨κ', κ0', fB⟩, κ'', κ0'', fC⟩ := h
  let y' : Y → E := fun v => !₂[y v 0, y v 1, -y v 2]
  have s : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [y']⟩
  obtain ⟨w, k', w5, w3⟩ := FirstTypes.rescale (k.same s) (fun n => if n = 2 then -1 else 1) (fun n => by split_ifs <;> norm_num)
  refine ⟨hb, neg_ne_zero.2 a0, ⟨neg_ne_zero.2 n1, neg_ne_zero.2 n2, neg_ne_zero.2 n3⟩, by linear_combination (-1 : ℝ) * ht, by linear_combination hm, Y, w, F, t₀, q, ax, k', ?_, ?_, ?_, ?_, ?_, ⟨-κ, neg_ne_zero.2 κ0, ?_⟩, ⟨κ', κ0', ?_⟩, ⟨κ'', κ0'', ?_⟩⟩
  · rw [w5]; simp [y', y0]
  · rw [w5]; simp [y', y1]
  · rw [w5]; simp only [ite_true, y', y2, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w5]; simp [y', y3]
  · rw [w5]; simp [y', y4]
  · rw [w3]; simp only [y', fA, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w3]; simp only [y', fB, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w3]; simp only [y', fC, smv]; exact v3 (by simp) (by simp) (by simp)

/-- Exchange of `A, B` and `D, E` (064zp, section 1), `p² (1 + b²) = 1`. -/
theorem Ten.swap {p : ℝ} (h : Ten b u a t m z) (p0 : 0 < p) (hp : p ^ 2 * (1 + b ^ 2) = 1) : Ten b (p * (b ^ 2 * t + u)) (-(1 / (p * a))) (p * (u - t)) (-(p * z)) (-(m / p)) := by
  have ut := h.ut
  obtain ⟨hb, a0, ⟨n1, n2, n3⟩, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, ⟨κ', κ0', fB⟩, κ'', κ0'', fC⟩ := h
  have pn := p0.ne'
  have hp' : 1 / p = p * (1 + b ^ 2) := by field_simp; linarith
  let y' : Y → E := fun v => !₂[p * (y v 0 + b * y v 1), p * (b * y v 0 - y v 1), -y v 2]
  have s : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by
    rw [inner_eq, inner_eq]; simp only [y']; simp; linear_combination (y v 0 * y w 0 + y v 1 * y w 1) * hp⟩
  have k1 := (k.same s).perm (pat' := single) (σ := ![1, 0, 2, 4, 3]) (τ := ![1, 0, 2]) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨w, k', w5, w3⟩ := FirstTypes.rescale k1 ![p, 1 / p, -1, p, 1 / p] (fun n => by fin_cases n; exacts [pn, one_div_ne_zero pn, by norm_num, pn, one_div_ne_zero pn])
  have i : ∀ r s t : ℝ, (!₂[r, s, t] : E) 0 = r ∧ (!₂[r, s, t] : E) 1 = s ∧ (!₂[r, s, t] : E) 2 = t := fun r s t => ⟨rfl, rfl, rfl⟩
  refine ⟨hb, neg_ne_zero.2 (one_div_ne_zero (mul_ne_zero pn a0)), ⟨mul_ne_zero pn (sub_ne_zero.2 ut), neg_ne_zero.2 (mul_ne_zero pn n3), neg_ne_zero.2 (div_ne_zero n2 pn)⟩, ?_, ?_, Y, w, F, t₀, _, _, k', ?_, ?_, ?_, ?_, ?_, ⟨-(κ' * a), neg_ne_zero.2 (mul_ne_zero κ0' a0), ?_⟩, ⟨κ * (p * a), mul_ne_zero κ0 (mul_ne_zero pn a0), ?_⟩, ⟨κ'' * (p * a ^ 2), mul_ne_zero κ0'' (mul_ne_zero pn (pow_ne_zero 2 a0)), ?_⟩⟩
  · field_simp; linear_combination (-(a ^ 2 * t)) * hp - ht
  · obtain ⟨r, hr⟩ : ∃ r, r = m / p := ⟨_, rfl⟩
    have rp : r * p = m := by rw [hr]; field_simp
    rw [← hr]
    linear_combination hm + (u * (b ^ 2 * t + u) + b ^ 2 * (m * z * (u ^ 2 + b ^ 2 * t ^ 2)) - b ^ 2 * (z * t)) * hp + (b ^ 2 * z * ((p * (b ^ 2 * t + u)) ^ 2 + b ^ 2 * (p * (u - t)) ^ 2) + b ^ 2 * (u - t)) * rp
  · rw [w5]; change p • y' (q 1) = _; simp only [y', y1, i, smv]; exact v3 (by linear_combination hp) (by ring) (by ring)
  · rw [w5]; change (1 / p) • y' (q 0) = _; simp only [y', y0, i, smv]; exact v3 (by field_simp; ring) (by field_simp; ring) (by ring)
  · rw [w5]; change (-1 : ℝ) • y' (q 2) = _; simp only [y', y2, i, smv]; exact v3 (by ring) (by ring) (by ring)
  · rw [w5]; change p • y' (q 4) = _; simp only [y', y4, i, smv]; exact v3 (by linear_combination hp) (by ring) (by ring)
  · rw [w5]; change (1 / p) • y' (q 3) = _; simp only [y', y3, i, smv]; exact v3 (by field_simp; ring) (by field_simp; ring) (by field_simp)
  · rw [w3]; change y' (ax 1) = _; simp only [y', fB, smv, i]; exact v3 (by ring) (by field_simp; linear_combination hp) (by ring)
  · rw [w3]; change y' (ax 0) = _; simp only [y', fA, smv, i]; exact v3 (by ring) (by ring) (by field_simp)
  · rw [w3]; change y' (ax 2) = _; simp only [y', fC, smv, i]; exact v3 (by field_simp; linear_combination hp) (by ring) (by field_simp)

/-- **Drop A, B.** -/
theorem Ten.ab (h : Ten b u a t m z) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (c1 : -n₁ ≤ u) (c2 : u ≤ l₁) (c3 : -n₂ ≤ b ^ 2 * t + u) (c4 : b ^ 2 * t + u ≤ l₂) (d1 : -n₂ ≤ 1 / m) (d2 : 1 / m ≤ l₂) (e1 : -n₁ ≤ -1 / z) (e2 : -1 / z ≤ l₁)
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + b ^ 2) (c12 : n₁ * l₂ < 1 + b ^ 2) (c21 : n₂ * l₁ < 1 + b ^ 2) : False := by
  obtain ⟨hb, a0, ⟨-, m0, z0⟩, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -⟩ := h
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
theorem Ten.be (h : Ten b u a t m z) (J0 : b ^ 2 * t + u ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₂ ≤ -z) (a2 : -z ≤ l₂) (c1 : -n₁ ≤ 1 / (b ^ 2 * t + u)) (c2 : 1 / (b ^ 2 * t + u) ≤ l₁) (c3 : -n₂ ≤ (1 + b ^ 2 + b ^ 2 * z * (u - t)) / (b ^ 2 * t + u)) (c4 : (1 + b ^ 2 + b ^ 2 * z * (u - t)) / (b ^ 2 * t + u) ≤ l₂)
    (d1 : -n₁ ≤ m) (d2 : m ≤ l₁) (d3 : -n₂ ≤ m * (1 + b ^ 2) - z) (d4 : m * (1 + b ^ 2) - z ≤ l₂) (f1 : -n₁ ≤ -a / (1 + b ^ 2)) (f2 : -a / (1 + b ^ 2) ≤ l₁) (f3 : -n₂ ≤ -a) (f4 : -a ≤ l₂)
    (c11 : n₁ * l₁ * (1 + b ^ 2) < 1) (c22 : n₂ * l₂ < 1 + b ^ 2 + b ^ 2 * z ^ 2) (c12 : n₁ * l₂ * (1 + b ^ 2) < 1 + b ^ 2 + b ^ 2 * z ^ 2) (c21 : n₂ * l₁ * (1 + b ^ 2) < 1 + b ^ 2 + b ^ 2 * z ^ 2) : False := by
  obtain ⟨hb, a0, ⟨-, m0, z0⟩, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, ⟨κ, κ0, fB⟩, -⟩ := h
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
theorem Ten.ad (h : Ten b u a t m z) (u0 : u ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (b1 : -n₂ ≤ m) (b2 : m ≤ l₂) (c1 : -n₁ ≤ 1 / u) (c2 : 1 / u ≤ l₁) (c3 : -n₂ ≤ (1 - b ^ 2 * m * t) / u) (c4 : (1 - b ^ 2 * m * t) / u ≤ l₂) (e1 : -n₁ ≤ -z) (e2 : -z ≤ l₁) (e3 : -n₂ ≤ m - z) (e4 : m - z ≤ l₂)
    (f1 : -n₁ ≤ 1 / a) (f2 : 1 / a ≤ l₁) (f3 : -n₂ ≤ 1 / a) (f4 : 1 / a ≤ l₂)
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + b ^ 2 * m ^ 2) (c12 : n₁ * l₂ < 1 + b ^ 2 * m ^ 2) (c21 : n₂ * l₁ < 1 + b ^ 2 * m ^ 2) : False := by
  obtain ⟨hb, a0, ⟨-, m0, z0⟩, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, -, -⟩ := h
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

/-- **Drop C, D** and prescribe the axis of `C` (064zp, section 4; 064zr, section 2): `n = -m`. -/
theorem Ten.cd {n Q F Z V : ℝ} (h : Ten b u a t (-n) z) (u0 : u ≠ 0) (hQ : u * Q = 1 + b ^ 2 * (n * t)) (hZ : Z = 1 + u ^ 2 + b ^ 2 * t ^ 2) (hV : V = 1 + b ^ 2 * n ^ 2) (e1 : n + Q ≠ 0) (e2 : n + Q + z ≠ 0) (e3 : n * (1 + a ^ 2) + Q + a ≠ 0) (hF : F = Q - (V + Q ^ 2) / (n * (1 + a ^ 2) + Q + a))
    (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (a1 : -n₁ ≤ (Q + u) * (n - t) / (Z * n)) (a2 : (Q + u) * (n - t) / (Z * n) ≤ l₁) (a3 : -n₂ ≤ Q) (a4 : Q ≤ l₂)
    (b1 : -n₁ ≤ (Q + u - b ^ 2 * (n - t)) * (n - t) / (Z * (n + Q))) (b2 : (Q + u - b ^ 2 * (n - t)) * (n - t) / (Z * (n + Q)) ≤ l₁) (b3 : -n₂ ≤ Q - (V + Q ^ 2) / (n + Q)) (b4 : Q - (V + Q ^ 2) / (n + Q) ≤ l₂)
    (d3 : -n₂ ≤ Q - (V + Q ^ 2) / (n + Q + z)) (d4 : Q - (V + Q ^ 2) / (n + Q + z) ≤ l₂) (f1 : -n₁ ≤ F) (f2 : F ≤ l₁) (f3 : -n₂ ≤ F) (f4 : F ≤ l₂)
    (c11 : n₁ * l₁ * Z < b ^ 2 * (n - t) ^ 2) (c22 : n₂ * l₂ < V) (c12 : n₁ * l₂ < V) (c21 : n₂ * l₁ < V) : False := by
  have mt := h.mt
  obtain ⟨hb, a0, ⟨-, m0, z0⟩, ht, hm, Y, y, F', t₀, q, ax, k, y0, y1, y2, y3, y4, -, -, ⟨κ, κ0, fC⟩⟩ := h
  have n0 : n ≠ 0 := fun e => m0 (by rw [e, neg_zero])
  have nt : n - t ≠ 0 := fun e => mt (by linarith)
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have V0 : 0 < V := by rw [hV]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = V + Q ^ 2 := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = b ^ 2 * (n - t) ^ 2 / Z := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; have := pow_pos (abs_pos.2 nt) 2; rw [sq_abs] at this; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = b * (n - t) / Z := ⟨_, rfl⟩
  have rZ : r * Z = b * (n - t) := by rw [hr]; field_simp
  have ρr : ρ = r * (b * (n - t)) := by rw [hρ, hr]; field_simp
  have c11' : n₁ * l₁ < ρ := by rw [hρ, lt_div_iff₀ Z0]; exact c11
  have NN : b * n * (b * n) + Q * Q + -1 * -1 = S := by rw [hS, hV]; ring
  have w11 : r * (Q + u) * (r * (Q + u)) + -(r * (b * (n - t))) * -(r * (b * (n - t))) + r * (b * (n * u + Q * t)) * (r * (b * (n * u + Q * t))) = ρ * S := by
    have e : (Q + u) ^ 2 + (b * (n - t)) ^ 2 + (b * (n * u + Q * t)) ^ 2 = Z * S := by rw [hS, hV, hZ]; linear_combination (1 + b ^ 2 * (n * t) - u * Q) * hQ
    rw [ρr]; linear_combination r ^ 2 * e + r * S * rZ
  have w12 : r * (Q + u) * (b * n * Q) + -(r * (b * (n - t))) * -V + r * (b * (n * u + Q * t)) * -Q = ρ * S := by rw [ρr, hS]; ring
  have w22 : b * n * Q * (b * n * Q) + -V * -V + -Q * -Q = V * S := by rw [hS, hV]; ring
  refine drop_bounds k (m := 2) (n := 3) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[b * n, Q, -1]) (w₁ := !₂[r * (Q + u), -(r * (b * (n - t))), r * (b * (n * u + Q * t))]) (w₂ := !₂[b * n * Q, -V, -Q])
    (nz (Or.inr (Or.inr (by norm_num)))) ?_ (nz (Or.inr (Or.inl (neg_ne_zero.2 V0.ne')))) (by rw [ip3]; ring) (by rw [ip3, hV]; ring) (by rw [y2, ip3]; linear_combination hQ) (by rw [y3, ip3]; ring) (by rw [y2, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [ip3, w12]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3, NN, w11]; exact mul_lt_mul_of_pos_right c11' S0) (by rw [ip3, ip3, NN, w22]; exact mul_lt_mul_of_pos_right c22 S0) (by rw [ip3, ip3, ip3, ip3, NN, w11, w12, w22]; have := mul_lt_mul_of_pos_right c12 (mul_pos (mul_pos S0 ρ0) S0); linarith) (by rw [ip3, ip3, ip3, ip3, NN, w11, w12, w22]; have := mul_lt_mul_of_pos_right c21 (mul_pos (mul_pos S0 ρ0) S0); linarith)
  · intro e; have := w11; rw [← ip3, e, inner_zero_left] at this; exact (mul_pos ρ0 S0).ne this
  rw [← hS] at b3 b4 d3 d4 hF
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (q 0)); rw [y0]
      refine slope _ _ ?_ ?_ ?_ a1 a2 a3 a4 <;> rw [ip3]
      · have := mul_ne_zero hb.ne' n0; intro e; apply this; linarith
      · rw [ip3, hr]; field_simp; ring
      · rw [ip3]; ring
    · change Bd _ _ _ _ _ _ _ (y (q 1)); rw [y1]
      have e : 1 * (b * n) + b * Q + 0 * -1 = b * (n + Q) := by ring
      refine slope _ _ ?_ ?_ ?_ b1 b2 b3 b4 <;> rw [ip3]
      · rw [e]; exact mul_ne_zero hb.ne' e1
      · rw [ip3, e, hr]; field_simp; ring
      · rw [ip3, e, hS]; field_simp; ring
    · exact (p0 rfl).elim
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 4)); rw [y4]
      have e : 1 * (b * n) + b * Q + -(b * z) * -1 = b * (n + Q + z) := by ring
      refine slope 0 _ ?_ ?_ ?_ (by linarith) hl₁ d3 d4 <;> rw [ip3]
      · rw [e]; exact mul_ne_zero hb.ne' e2
      · rw [ip3]
        have i1 : Q + u - b ^ 2 * (n - t) - b ^ 2 * (z * (n * u + Q * t)) = 0 := by
          refine (mul_eq_zero.1 (?_ : u * _ = 0)).resolve_left u0
          linear_combination (1 - b ^ 2 * (z * t)) * hQ + hm
        linear_combination r * i1
      · rw [ip3, e, hS]; field_simp; ring
  · rw [Set.mem_singleton_iff.1 hj, fC, smv]
    have e : κ * (1 + a ^ 2) * (b * n) + κ * b * Q + κ * -(a * b) * -1 = κ * b * (n * (1 + a ^ 2) + Q + a) := by ring
    have Fe : F * (n * (1 + a ^ 2) + Q + a) = Q * (n * (1 + a ^ 2) + a) - V := by rw [hF, sub_mul, div_mul_cancel₀ _ e3, hS]; ring
    refine slope F F ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · rw [e]; exact mul_ne_zero (mul_ne_zero κ0 hb.ne') e3
    · have A1 : b * n * Q - r * (Q + u) = b * t * (Q + r * (b * (n * u + Q * t))) := by rw [hZ] at rZ; linear_combination (-Q) * rZ + r * u * hQ
      have A2 : -V + r * (b * (n - t)) = -(u * (Q + r * (b * (n * u + Q * t)))) := by rw [hZ] at rZ; rw [hV]; linear_combination (b * n) * rZ + (r * b * t + 1) * hQ
      rw [ip3, e]; linear_combination (-κ * (1 + a ^ 2)) * A1 - κ * b * A2 - κ * b * (Q + r * (b * (n * u + Q * t))) * ht - κ * b * Fe
    · rw [ip3, e]; linear_combination (-κ * b) * Fe

end BothInteriors
