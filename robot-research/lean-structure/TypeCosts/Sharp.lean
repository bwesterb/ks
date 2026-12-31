import TypeCosts.Family

/-!
# Section 4 of 057: counts, overlaps, and the whole intervals
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace TypeCosts

variable {a b k a' b' k' t : ℝ}

/-! ### Counts -/

theorem counts : ∀ e1 e2 e3 e4 : Bool,
    (rays (tri 17 L2) 1 4).card = 8 ∧ (rays (tri 17 L3) 1 3).card = 10 ∧ (rays (tri 17 L6) 1 3).card = 17 ∧
    (extra (G17 e1 e2 e3 e4) (tri 17 L2) 1 4).card = 5 ∧ (extra (G17 e1 e2 e3 e4) (tri 17 L3) 1 3).card = 6 ∧
    (extra (G17 e1 e2 e3 e4) (tri 17 L6) 1 3).card = 10 + (2 * e1.toNat + 2 * e2.toNat + 2 * e3.toNat + 2 * e4.toNat) := by
  intro e1 e2 e3 e4
  rw [extra_eq, extra_eq, extra_eq, rays_eq, rays_eq, rays_eq]
  revert e1 e2 e3 e4
  decide +kernel

/-- One triple of numbers as a set of points. -/
def trip (s : ℕ × ℕ × ℕ) : Finset (Fin 17) := {Fin.ofNat 17 s.1, Fin.ofNat 17 s.2.1, Fin.ofNat 17 s.2.2}

theorem mem_tri {L : List (ℕ × ℕ × ℕ)} {t : Finset (Fin 17)} : t ∈ tri 17 L ↔ ∃ s ∈ L, trip s = t := by
  unfold tri; rw [List.mem_toFinset, List.mem_map]; rfl

theorem full_dec2 : ∀ s ∈ L6, s ∈ L2 ∨ ∃ w ∈ trip s, w ∉ insert 1 (insert 4 ((tri 17 L2).biUnion id)) := by decide +kernel
theorem full_dec3 : ∀ s ∈ L6, s ∈ L3 ∨ ∃ w ∈ trip s, w ∉ insert 1 (insert 3 ((tri 17 L3).biUnion id)) := by decide +kernel
theorem card_dec : (tri 17 L2).card = 2 ∧ (tri 17 L3).card = 3 ∧ (tri 17 L6).card = 6 := by decide +kernel
theorem base_dec : ∀ e1 e2 e3 e4 : Bool, ∀ s ∈ L6, (G17 e1 e2 e3 e4).Adj (Fin.ofNat 17 s.1) (Fin.ofNat 17 s.2.1) ∧
    (G17 e1 e2 e3 e4).Adj (Fin.ofNat 17 s.1) (Fin.ofNat 17 s.2.2) ∧ (G17 e1 e2 e3 e4).Adj (Fin.ofNat 17 s.2.1) (Fin.ofNat 17 s.2.2) := by
  decide +kernel

theorem L2_sub : ∀ s ∈ L2, s ∈ L6 := by decide
theorem L3_sub : ∀ s ∈ L3, s ∈ L6 := by decide

theorem nonadj_dec : ∀ e1 e2 e3 e4 : Bool, ¬(G17 e1 e2 e3 e4).Adj 1 4 ∧ ¬(G17 e1 e2 e3 e4).Adj 1 3 := by decide +kernel

/-- **The three nested examples**, for two parameters with the same `t`. -/
theorem examples_two (h : Par a b k t) (h' : Par a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a')
    (h3 : e3 = true ↔ k = a' + t * b') (h4 : e4 = true ↔ k' = a + t * b) :
    IsExample (ray a b k a' b' k' t) (tri 17 L2) 1 4 {(false, false), (false, true), (true, false)} 2 8 5 ∧
    IsExample (ray a b k a' b' k' t) (tri 17 L3) 1 3 {(false, false), (false, true), (true, true)} 3 10 6 ∧
    IsExample (ray a b k a' b' k' t) (tri 17 L6) 1 3 {(false, false), (true, true)} 6 17
      (10 + (2 * e1.toNat + 2 * e2.toNat + 2 * e3.toNat + 2 * e4.toNat)) := by
  obtain ⟨hx, hG⟩ := family_graph h h' e1 e2 e3 e4 h1 h2 h3 h4
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := counts e1 e2 e3 e4
  obtain ⟨m2, m3, m6⟩ := card_dec
  have s2 : ∀ t ∈ tri 17 L2, t ∈ tri 17 L6 := fun t ht => by
    obtain ⟨s, hs, e⟩ := mem_tri.1 ht; exact mem_tri.2 ⟨s, L2_sub s hs, e⟩
  have s3 : ∀ t ∈ tri 17 L3, t ∈ tri 17 L6 := fun t ht => by
    obtain ⟨s, hs, e⟩ := mem_tri.1 ht; exact mem_tri.2 ⟨s, L3_sub s hs, e⟩
  obtain ⟨n4, n3⟩ := nonadj_dec e1 e2 e3 e4
  have B : ∀ t ∈ tri 17 L6, IsBase (ray a b k a' b' k' _) t := fun t ht => by
    unfold IsBase; rw [hG]
    obtain ⟨s, hs, rfl⟩ := mem_tri.1 ht
    obtain ⟨k1, k2, k3⟩ := base_dec e1 e2 e3 e4 s hs
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, k1, k2, k3, rfl⟩
  have tr : ∀ t, IsBase (ray a b k a' b' k' _) t → ∃ i j l, t = {i, j, l} ∧ ({i, j, l} : Finset (Fin 17)) ∈ tri 17 L6 := fun t ht => by
    unfold IsBase at ht; rw [hG] at ht
    obtain ⟨i, j, l, k1, k2, k3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    exact ⟨i, j, l, rfl, triangles e1 e2 e3 e4 i j l k1 k2 k3⟩
  refine ⟨⟨hx, fun t ht => B t (s2 t ht), fun t ht hs => ?_, by decide, inner_ne (by decide) (by rw [hG]; exact n4), hG ▸ type2 _ _ _ _, m2, c1, by rw [hG]; exact c4⟩,
    ⟨hx, fun t ht => B t (s3 t ht), fun t ht hs => ?_, by decide, inner_ne (by decide) (by rw [hG]; exact n3), hG ▸ type3 _ _ _ _, m3, c2, by rw [hG]; exact c5⟩,
    ⟨hx, B, fun t ht _ => ?_, by decide, inner_ne (by decide) (by rw [hG]; exact n3), hG ▸ type6 _ _ _ _, m6, c3, by rw [hG]; exact c6⟩⟩
  · obtain ⟨i, j, l, rfl, k⟩ := tr t ht
    obtain ⟨s, h6, e⟩ := mem_tri.1 k
    rcases full_dec2 s h6 with h' | ⟨w, w1, w2⟩
    · exact mem_tri.2 ⟨s, h', e⟩
    · rw [rays_eq] at hs; exact absurd (hs (e ▸ w1)) w2
  · obtain ⟨i, j, l, rfl, k⟩ := tr t ht
    obtain ⟨s, h6, e⟩ := mem_tri.1 k
    rcases full_dec3 s h6 with h' | ⟨w, w1, w2⟩
    · exact mem_tri.2 ⟨s, h', e⟩
    · rw [rays_eq] at hs; exact absurd (hs (e ▸ w1)) w2
  · obtain ⟨i, j, l, rfl, k⟩ := tr t ht
    exact k

/-! ### Overlaps -/

theorem toE_norm (v : ℝ × ℝ × ℝ) : ‖toE v‖ = √(dot v v) := by
  rw [← toE_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem overlap_BE (ht : 0 < t) : overlap (ray a b k a' b' k' t 1) (ray a b k a' b' k' t 4) = t / √(1 + t ^ 2) := by
  unfold overlap ray
  rw [toE_inner, toE_norm, toE_norm]
  simp only [vec, dot, Matrix.cons_val]
  rw [show (1 : ℝ) * -t + 0 * 1 + 0 * 0 = -t by ring, abs_neg, abs_of_pos ht, show (1 : ℝ) * 1 + 0 * 0 + 0 * 0 = 1 by ring, Real.sqrt_one, one_mul]
  congr 2; ring

theorem overlap_BD : overlap (ray a b k a' b' k' t 1) (ray a b k a' b' k' t 3) = 1 / √(1 + t ^ 2) := by
  unfold overlap ray
  rw [toE_inner, toE_norm, toE_norm]
  simp only [vec, dot, Matrix.cons_val]
  rw [show (1 : ℝ) * 1 + 0 * t + 0 * 0 = 1 by ring, abs_one, show (1 : ℝ) * 1 + 0 * 0 + 0 * 0 = 1 by ring, Real.sqrt_one, one_mul]
  congr 2; ring

/-! ### The family of the text -/

/-- `b = √(1 - a²)`. -/
noncomputable def bb (a : ℝ) : ℝ := √(1 - a ^ 2)
/-- `k = b / (1 + a²)`. -/
noncomputable def kk (a : ℝ) : ℝ := bb a / (1 + a ^ 2)

/-- The 17 vectors of the text for the parameter `a`. -/
noncomputable def fam (a : ℝ) : Fin 17 → E := ray a (bb a) (kk a) a (bb a) (kk a) (a * kk a)

theorem par_of (h0 : 0 < a) (h1 : a < 1) : Par a (bb a) (kk a) (a * kk a) := by
  have : 0 < 1 - a ^ 2 := by nlinarith
  refine ⟨h0, Real.sqrt_pos.2 this, ?_, ?_, rfl⟩
  · unfold bb; rw [Real.sq_sqrt this.le]; ring
  · unfold kk; field_simp

/-- `4 a² = b²` iff `k = a + t b`: the special parameter `a = 1/√5`. -/
theorem special_iff (h : Par a b k t) : k = a + t * b ↔ 5 * a ^ 2 = 1 := by
  have h0 := h.a0; have h1 := h.b0; have c := h.c; have e := h.e; have r := h.r
  have key : (1 + a ^ 2) * (k - a - t * b) = b - 2 * a := by
    rw [r]; linear_combination (1 - a * b) * e - a * c
  constructor
  · intro hk
    have : b = 2 * a := by rw [show k - a - t * b = 0 by linarith] at key; linarith
    rw [this] at c; linarith
  · intro ha
    have : b = 2 * a := by
      have : (b - 2 * a) * (b + 2 * a) = 0 := by linear_combination c - ha
      rcases mul_eq_zero.1 this with k | k
      · linarith
      · linarith
    rw [this, sub_self] at key
    rcases mul_eq_zero.1 key with k' | k'
    · nlinarith
    · rw [this]; linarith

/-- **Section 4 of 057**: for `0 < a ≤ 1/√3` the three nested examples have exactly the types of the table, 2, 3, 6 bases, which are all
the bases on their 8, 10, 17 rays, and 5, 6, 10 other pairs; in the last example there are 14 if `a = 1/√5`.  The overlaps are
`t/√(1+t²)` on `B, E` and `1/√(1+t²)` on `B, D`, where `t = a k`. -/
theorem family (h0 : 0 < a) (h3 : 3 * a ^ 2 ≤ 1) :
    IsExample (fam a) (tri 17 L2) 1 4 {(false, false), (false, true), (true, false)} 2 8 5 ∧
    IsExample (fam a) (tri 17 L3) 1 3 {(false, false), (false, true), (true, true)} 3 10 6 ∧
    IsExample (fam a) (tri 17 L6) 1 3 {(false, false), (true, true)} 6 17 (if 5 * a ^ 2 = 1 then 14 else 10) ∧
    overlap (fam a 1) (fam a 4) = a * kk a / √(1 + (a * kk a) ^ 2) ∧ overlap (fam a 1) (fam a 3) = 1 / √(1 + (a * kk a) ^ 2) := by
  have P := par_of h0 (show a < 1 by nlinarith)
  have nb : ¬bb a = a := fun e => by have := P.c; rw [e] at this; linarith
  have sp := special_iff P
  by_cases h5 : 5 * a ^ 2 = 1
  · obtain ⟨p1, p2, p3⟩ := examples_two P P false false true true (by simp [nb]) (by simp [nb]) (by simp [sp, h5]) (by simp [sp, h5])
    refine ⟨p1, p2, ?_, overlap_BE P.pos.2.1, overlap_BD⟩
    rw [ite_eq_left h5]; exact p3
  · obtain ⟨p1, p2, p3⟩ := examples_two P P false false false false (by simp [nb]) (by simp [nb]) (by simp [sp, h5]) (by simp [sp, h5])
    refine ⟨p1, p2, ?_, overlap_BE P.pos.2.1, overlap_BD⟩
    rw [ite_eq_right h5]; exact p3

/-! ### All overlaps occur -/

/-- `t² = a²(1-a²)/(1+a²)² ≤ 1/8`, with equality only at `a = 1/√3`. -/
theorem t_le (h0 : 0 < a) (h1 : a < 1) : 8 * (a * kk a) ^ 2 ≤ 1 ∧ (8 * (a * kk a) ^ 2 = 1 ↔ 3 * a ^ 2 = 1) := by
  have P := par_of h0 h1
  have e := P.e; have c := P.c
  set k := kk a
  have key : (1 + a ^ 2) ^ 2 * (1 - 8 * (a * k) ^ 2) = (3 * a ^ 2 - 1) ^ 2 := by
    linear_combination (-8 * a ^ 2 * (k * (1 + a ^ 2) + bb a)) * e - 8 * a ^ 2 * c
  have p : 0 < (1 + a ^ 2) ^ 2 := by positivity
  constructor
  · by_contra h
    push Not at h
    nlinarith [sq_nonneg (3 * a ^ 2 - 1)]
  · constructor
    · intro h; rw [h, sub_self, mul_zero] at key
      have := pow_eq_zero_iff (two_ne_zero) |>.1 key.symm; linarith
    · intro h; rw [h, sub_self] at key
      have := (mul_eq_zero.1 (key.trans (by ring : (0:ℝ) ^ 2 = 0))).resolve_left p.ne'; linarith

/-- Every `t` in `(0, 1/√8]` occurs. -/
theorem exists_a (h0 : 0 < t) (h8 : 8 * t ^ 2 ≤ 1) : ∃ a, 0 < a ∧ 3 * a ^ 2 ≤ 1 ∧ a * kk a = t := by
  have hc : ContinuousOn (fun u : ℝ => u * (1 - u) / (1 + u) ^ 2) (Set.Icc 0 (1 / 3)) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_
    have := hu.1; positivity
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) hc (show t ^ 2 ∈ _ from ⟨by norm_num; positivity, by norm_num; linarith⟩)
  simp only at hfu
  have u0 : 0 < u := by
    refine lt_of_le_of_ne hu.1 ?_
    rintro rfl
    norm_num at hfu
    exact absurd hfu.symm (by positivity)
  have hs : √u ^ 2 = u := Real.sq_sqrt u0.le
  have P := par_of (Real.sqrt_pos.2 u0) (by rw [Real.sqrt_lt' one_pos]; linarith [hu.2])
  refine ⟨√u, P.a0, by rw [hs]; linarith [hu.2], ?_⟩
  refine (sq_eq_sq₀ P.pos.2.1.le h0.le).1 ?_
  have h1u : (1 + u) ≠ 0 := by positivity
  rw [← hfu, mul_pow, kk, div_pow, hs, bb, hs, Real.sq_sqrt (by linarith [hu.2])]
  field_simp

theorem overlap_t {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < p / √(1 - p ^ 2) ∧ p / √(1 - p ^ 2) / √(1 + (p / √(1 - p ^ 2)) ^ 2) = p ∧
    (p / √(1 - p ^ 2)) ^ 2 = p ^ 2 / (1 - p ^ 2) := by
  have h2 : 0 < 1 - p ^ 2 := by nlinarith
  have e : (p / √(1 - p ^ 2)) ^ 2 = p ^ 2 / (1 - p ^ 2) := by rw [div_pow, Real.sq_sqrt h2.le]
  refine ⟨by positivity, ?_, e⟩
  rw [e, show 1 + p ^ 2 / (1 - p ^ 2) = (1 - p ^ 2)⁻¹ by field_simp; ring, Real.sqrt_inv]
  have := (Real.sqrt_pos.2 h2).ne'
  field_simp

theorem overlap_t' {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < √(1 - p ^ 2) / p ∧ 1 / √(1 + (√(1 - p ^ 2) / p) ^ 2) = p ∧
    (√(1 - p ^ 2) / p) ^ 2 = (1 - p ^ 2) / p ^ 2 := by
  have h2 : 0 < 1 - p ^ 2 := by nlinarith
  have e : (√(1 - p ^ 2) / p) ^ 2 = (1 - p ^ 2) / p ^ 2 := by rw [div_pow, Real.sq_sqrt h2.le]
  refine ⟨div_pos (Real.sqrt_pos.2 h2) h0, ?_, e⟩
  rw [e, show 1 + (1 - p ^ 2) / p ^ 2 = (p ^ 2)⁻¹ by field_simp; ring, Real.sqrt_inv, Real.sqrt_sq h0.le]
  simp

/-- **First row, sharp**: every overlap in `(0, 1/3]` occurs with 2 bases, 8 rays, 5 other pairs. -/
theorem sharp_one {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 3) : ∃ (x : Fin 17 → E) (F : Finset (Finset (Fin 17))) (u v : Fin 17),
    IsExample x F u v {(false, false), (false, true), (true, false)} 2 8 5 ∧ overlap (x u) (x v) = p := by
  obtain ⟨t0, e, sq⟩ := overlap_t h0 (by linarith)
  obtain ⟨a, a0, a3, ha⟩ := exists_a t0 (by rw [sq, ← mul_div_assoc, div_le_one (by nlinarith)]; nlinarith)
  obtain ⟨p1, -, -, o, -⟩ := family a0 a3
  exact ⟨_, _, _, _, p1, by rw [o, ha, e]⟩

theorem range_two {p : ℝ} (h0 : √8 / 3 ≤ p) (h1 : p < 1) : 0 < p ∧ 8 * (√(1 - p ^ 2) / p) ^ 2 ≤ 1 := by
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) h0
  refine ⟨p0, ?_⟩
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have : 8 / 9 ≤ p ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h0 2
    rw [div_pow, h8] at this; norm_num at this ⊢; exact this
  rw [(overlap_t' p0 h1).2.2, ← mul_div_assoc, div_le_one (by positivity)]
  linarith

/-- **Second row, sharp**: every overlap in `[√8/3, 1)` occurs with 3 bases, 10 rays, 6 other pairs. -/
theorem sharp_two {p : ℝ} (h0 : √8 / 3 ≤ p) (h1 : p < 1) : ∃ (x : Fin 17 → E) (F : Finset (Finset (Fin 17))) (u v : Fin 17),
    IsExample x F u v {(false, false), (false, true), (true, true)} 3 10 6 ∧ overlap (x u) (x v) = p := by
  obtain ⟨p0, r⟩ := range_two h0 h1
  obtain ⟨t0, e, -⟩ := overlap_t' p0 h1
  obtain ⟨a, a0, a3, ha⟩ := exists_a t0 r
  obtain ⟨-, p2, -, -, o⟩ := family a0 a3
  exact ⟨_, _, _, _, p2, by rw [o, ha, e]⟩

/-- **Third row, sharp**: every overlap in `[√8/3, 1)` occurs with 6 bases, 17 rays and *exactly 10* other pairs.  At the overlap
`3/√10` the family of the text has 14; there the second gadget is taken with the other parameter `1/√2` for the same `t = 1/3`. -/
theorem sharp_three {p : ℝ} (h0 : √8 / 3 ≤ p) (h1 : p < 1) : ∃ (x : Fin 17 → E) (F : Finset (Finset (Fin 17))) (u v : Fin 17),
    IsExample x F u v {(false, false), (true, true)} 6 17 10 ∧ overlap (x u) (x v) = p := by
  obtain ⟨p0, r⟩ := range_two h0 h1
  obtain ⟨t0, e, -⟩ := overlap_t' p0 h1
  obtain ⟨a, a0, a3, ha⟩ := exists_a t0 r
  by_cases h5 : 5 * a ^ 2 = 1
  swap
  · obtain ⟨-, -, p3, -, o⟩ := family a0 a3
    rw [ite_eq_right h5] at p3
    exact ⟨_, _, _, _, p3, by rw [o, ha, e]⟩
  have P := par_of a0 (show a < 1 by nlinarith)
  -- `c = 1/√2`, `k = 2c/3`
  set c : ℝ := √(1 / 2) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have c2 : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have b2 : bb a = 2 * a := by
    have k := P.c
    have : (bb a - 2 * a) * (bb a + 2 * a) = 0 := by linear_combination k - h5
    rcases mul_eq_zero.1 this with k | k
    · linarith
    · have := P.b0; linarith
  have k2 : kk a = 5 / 3 * a := by
    have k := P.e
    rw [b2, show a ^ 2 = 1 / 5 by linarith] at k; linarith
  have t3 : a * kk a = 1 / 3 := by rw [k2]; linear_combination h5 / 3
  have P' : Par c c (2 / 3 * c) (a * kk a) := ⟨c0, c0, by linarith, by rw [c2]; ring, by rw [t3]; linear_combination (-2 / 3) * c2⟩
  have q1 : ¬c = a := fun k => by rw [k] at c2; linarith
  have q2 : ¬bb a = c := fun k => by rw [← k, b2] at c2; linarith
  have q3 : ¬kk a = c + a * kk a * c := fun k => by
    rw [t3, k2] at k
    have : 25 * a ^ 2 = 16 * c ^ 2 := by linear_combination (3 * (5 * a + 4 * c)) * k
    linarith
  have q4 : ¬2 / 3 * c = a + a * kk a * bb a := fun k => by
    rw [t3, b2] at k
    have : 4 * c ^ 2 = 25 * a ^ 2 := by linear_combination (3 * (2 * c + 5 * a)) * k
    linarith
  obtain ⟨-, -, p3⟩ := examples_two P P' false false false false (by simp [q1]) (by simp [q2]) (by simp [q3]) (by simp [q4])
  exact ⟨_, _, _, _, p3, by rw [overlap_BD, ha, e]⟩

end TypeCosts
