import NineTriples.Two

/-! # The two patterns in the horizontal chart, and the bound 1/3 (056ao3, section 2) -/

open scoped InnerProductSpace
open TriangleRules

namespace NineTriples

/-- **The bound from the two outer triples.**  `f₀ f₁ f₂` and `g₀ g₁ g₂` are orthogonal triples with `f₂ ⟂ g₂`; `b ⟂ f₀, g₀` and `d ⟂ f₁, g₁`.  Then
`|b·d| ≤ |b| |d| / 3`.  (No two rays need to be different.) -/
theorem third_bound {f0 f1 f2 g0 g1 g2 b d : E} (nf0 : f0 ≠ 0) (nf1 : f1 ≠ 0) (nf2 : f2 ≠ 0) (ng0 : g0 ≠ 0) (ng1 : g1 ≠ 0) (ng2 : g2 ≠ 0)
    (f01 : ⟪f0, f1⟫_ℝ = 0) (f02 : ⟪f0, f2⟫_ℝ = 0) (f12 : ⟪f1, f2⟫_ℝ = 0) (g01 : ⟪g0, g1⟫_ℝ = 0) (g02 : ⟪g0, g2⟫_ℝ = 0) (g12 : ⟪g1, g2⟫_ℝ = 0)
    (fg : ⟪f2, g2⟫_ℝ = 0) (bf : ⟪f0, b⟫_ℝ = 0) (bg : ⟪g0, b⟫_ℝ = 0) (df : ⟪f1, d⟫_ℝ = 0) (dg : ⟪g1, d⟫_ℝ = 0) :
    9 * ⟪b, d⟫_ℝ ^ 2 ≤ ⟪b, b⟫_ℝ * ⟪d, d⟫_ℝ := by
  obtain ⟨G, x0, x1, y0, y2⟩ := exists_frame nf2 ng2 fg
  have tr : ∀ u v, ⟪u, v⟫_ℝ = G u 0 * G v 0 + G u 1 * G v 1 + G u 2 * G v 2 := fun u v => by rw [← G.inner_map_map, ip_coord]
  have nz : ∀ u, u ≠ 0 → ¬(G u 0 = 0 ∧ G u 1 = 0 ∧ G u 2 = 0) := fun u hu h => hu (by
    have : G u = 0 := ext3 h.1 h.2.1 h.2.2
    simpa using this)
  have x2 : G f2 2 ≠ 0 := fun h => nz _ nf2 ⟨x0, x1, h⟩
  have y1 : G g2 1 ≠ 0 := fun h => nz _ ng2 ⟨y0, h, y2⟩
  have zf : ∀ u, ⟪u, f2⟫_ℝ = 0 → G u 2 = 0 := fun u h => by rw [tr, x0, x1] at h; simpa [x2] using h
  have zg : ∀ u, ⟪u, g2⟫_ℝ = 0 → G u 1 = 0 := fun u h => by rw [tr, y0, y2] at h; simpa [y1] using h
  have a := nz _ nf0; have a' := nz _ nf1; have c := nz _ ng0; have c' := nz _ ng1
  rw [zf _ f02] at a; rw [zf _ f12] at a'; rw [zg _ g02] at c; rw [zg _ g12] at c'
  simp only [and_true, true_and] at a a' c c'
  rw [tr, zf _ f02] at f01 bf; rw [tr, zf _ f12] at df; rw [tr, zg _ g02] at g01 bg; rw [tr, zg _ g12] at dg
  simp only [zero_mul, add_zero] at f01 bf df g01 bg dg
  simp only [tr]
  -- in the plane: `d ⟂ f₁` and `f₁ ⟂ f₀`
  have turn : ∀ p q p' q' u w : ℝ, ¬(p' = 0 ∧ q' = 0) → p * p' + q * q' = 0 → p' * u + q' * w = 0 → p * w = q * u := by
    intro p q p' q' u w h h1 h2
    by_cases hp : p' = 0
    · have hq : q' ≠ 0 := fun h' => h ⟨hp, h'⟩
      rw [hp] at h1 h2
      have e1 : q = 0 := by simpa [hq] using h1
      have e2 : w = 0 := by simpa [hq] using h2
      rw [e1, e2]; ring
    · exact mul_left_cancel₀ hp (by linear_combination w * h1 - q * h2)
  have t1 := turn _ _ _ _ _ _ a' f01 df
  have t2 := turn _ _ _ _ _ _ c' g01 dg
  -- products of coordinates
  have prod : ∀ p q u w b0 b1 : ℝ, ¬(p = 0 ∧ q = 0) → p * w = q * u → p * b0 + q * b1 = 0 → b0 * u + b1 * w = 0 ∨ (b0 * u = 0 ∧ b1 = 0) ∨ (b0 * u = 0 ∧ w = 0) := by
    intro p q u w b0 b1 h h1 h2
    by_cases hp : p = 0
    · have hq : q ≠ 0 := fun h' => h ⟨hp, h'⟩
      rw [hp] at h1 h2
      have e1 : u = 0 := by simpa [hq] using h1.symm
      have e2 : b1 = 0 := by simpa [hq] using h2
      exact Or.inl (by rw [e1, e2]; ring)
    · by_cases hq : q = 0
      · rw [hq] at h1 h2
        have e1 : w = 0 := by simpa [hp] using h1
        have e2 : b0 = 0 := by simpa [hp] using h2
        exact Or.inl (by rw [e1, e2]; ring)
      · exact Or.inl (mul_left_cancel₀ (mul_ne_zero hp hq) (by linear_combination q * u * h2 + q * b1 * h1))
  have r1 : G b 0 * G d 0 + G b 1 * G d 1 = 0 := by
    rcases prod _ _ _ _ _ _ a t1 bf with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h
    · rw [h, h']; ring
    · rw [h, h']; ring
  have r2 : G b 0 * G d 0 + G b 2 * G d 2 = 0 := by
    rcases prod _ _ _ _ _ _ c t2 bg with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h
    · rw [h, h']; ring
    · rw [h, h']; ring
  generalize G b 0 = b0 at *; generalize G b 1 = b1 at *; generalize G b 2 = b2 at *
  generalize G d 0 = d0 at *; generalize G d 1 = d1 at *; generalize G d 2 = d2 at *
  have e1 : b1 * d1 = -(b0 * d0) := by linarith
  have e2 : b2 * d2 = -(b0 * d0) := by linarith
  have s : b0 * d0 + b1 * d1 + b2 * d2 = -(b0 * d0) := by linarith
  rw [s]
  have k1 := sq_nonneg (b0 * d1 + b1 * d0); have k2 := sq_nonneg (b0 * d2 + b2 * d0); have k3 := sq_nonneg (b1 * d2 - b2 * d1)
  have m1 : (b0 * d1) * (b1 * d0) = -(b0 * d0) ^ 2 := by linear_combination b0 * d0 * e1
  have m2 : (b0 * d2) * (b2 * d0) = -(b0 * d0) ^ 2 := by linear_combination b0 * d0 * e2
  have m3 : (b1 * d2) * (b2 * d1) = (b0 * d0) ^ 2 := by linear_combination b2 * d2 * e1 - b0 * d0 * e2
  have m4 : (b1 * d1) ^ 2 = (b0 * d0) ^ 2 := by rw [e1]; ring
  have m5 : (b2 * d2) ^ 2 = (b0 * d0) ^ 2 := by rw [e2]; ring
  nlinarith

/-! ### The horizontal chart -/

/-- **The chart**: `x i ~ (a i, b i, 1)` for the active positions `i < 21`. -/
structure Flat (x : Fin 28 → E) (a b : Fin 28 → ℝ) : Prop where
  ip : ∃ s : Fin 28 → ℝ, (∀ i, i < 21 → s i ≠ 0) ∧ ∀ i j, i < 21 → j < 21 → ⟪x i, x j⟫_ℝ = s i * s j * (a i * a j + b i * b j + 1)
  polar : ∀ i j, i < 21 → 21 ≤ j → j < 27 → ⟪x i, x j⟫_ℝ = 0 → ∃ p q : ℝ, ¬(p = 0 ∧ q = 0) ∧ p * a i + q * b i = 0 ∧
    ∀ k, k < 21 → (⟪x k, x j⟫_ℝ = 0 ↔ p * a k + q * b k = 0)
  height : ∀ i, i < 21 → cosSq (x 27) (x i) * (1 + a i ^ 2 + b i ^ 2) = 1
  same : ∀ i j, i < 21 → j < 21 → a i = a j → b i = b j → Par (x i) (x j)

theorem Pattern.flat {x : Fin 28 → E} (H : Pattern x) : ∃ a b, Flat x a b := by
  obtain ⟨g, x0, x1, -, -⟩ := exists_frame (H.ne_zero 27) (H.ne_zero 21) (ip_zero_comm (H.contact (21, 27) (by decide)))
  have x2 : g (x 27) 2 ≠ 0 := fun h => H.ne_zero 27 (by
    have : g (x 27) = 0 := ext3 x0 x1 h
    simpa using this)
  have tr : ∀ u v, ⟪u, v⟫_ℝ = g u 0 * g v 0 + g u 1 * g v 1 + g u 2 * g v 2 := fun u v => by rw [← g.inner_map_map, ip_coord]
  have n2 : ∀ i : Fin 28, i < 21 → g (x i) 2 ≠ 0 := fun i hi h => H.active i hi (by rw [tr, x0, x1, h]; ring)
  refine ⟨fun i => g (x i) 0 / g (x i) 2, fun i => g (x i) 1 / g (x i) 2, ⟨fun i => g (x i) 2, n2, fun i j hi hj => ?_⟩, fun i j hi hj hj' h => ?_,
    fun i hi => ?_, fun i j hi hj h h' => ?_⟩
  · have := n2 i hi; have := n2 j hj
    rw [tr]; field_simp
  · have z : g (x j) 2 = 0 := by
      have k : ∀ j : Fin 28, 21 ≤ j → j < 27 → (j, (27 : Fin 28)) ∈ contacts ++ polar := by decide
      have := H.contact _ (k j hj hj')
      rw [tr, x0, x1] at this
      simpa [x2] using this
    have t : ∀ k : Fin 28, k < 21 → (⟪x k, x j⟫_ℝ = 0 ↔ g (x j) 0 * (g (x k) 0 / g (x k) 2) + g (x j) 1 * (g (x k) 1 / g (x k) 2) = 0) := by
      intro k hk
      have := n2 k hk
      rw [tr, z]
      constructor
      · intro e; field_simp; linarith
      · intro e; field_simp at e; linarith
    exact ⟨g (x j) 0, g (x j) 1, fun e => H.ne_zero j (by
      have : g (x j) = 0 := ext3 e.1 e.2 z
      simpa using this), (t i hi).1 h, t⟩
  · have k := n2 i hi
    have p : g (x i) 0 * g (x i) 0 + g (x i) 1 * g (x i) 1 + g (x i) 2 * g (x i) 2 ≠ 0 := by
      have k1 := mul_self_pos.2 k; have k2 := mul_self_nonneg (g (x i) 0); have k3 := mul_self_nonneg (g (x i) 1)
      exact (by linarith : (0 : ℝ) < _).ne'
    simp only [cosSq, tr, x0, x1]
    field_simp
    ring
  · have ki := n2 i hi; have kj := n2 j hj
    refine ⟨g (x i) 2 / g (x j) 2, div_ne_zero ki kj, ?_⟩
    apply g.injective
    rw [map_smul]
    exact ext3 (by simp only [PiLp.smul_apply, smul_eq_mul]; field_simp at h ⊢; linarith)
      (by simp only [PiLp.smul_apply, smul_eq_mul]; field_simp at h' ⊢; linarith) (by simp only [PiLp.smul_apply, smul_eq_mul]; field_simp)

/-! ### The numbers `U, V, w` -/

/-- The scalar form of a pattern: `e = E`, `k = F`, and the four rays `A, B, C, D` in the plane. -/
structure Numbers (a b : Fin 28 → ℝ) : Prop where
  low : ∀ i : Fin 28, 9 ≤ i → i < 15 → 1 ≤ a i ^ 2 + b i ^ 2
  orth : ∀ i j : Fin 28, i < 21 → j < 21 → ((i, j) ∈ contacts ∨ ∃ t ∈ triples, i = t.1 ∧ j = t.2.1) → a i * a j + b i * b j = -1
  mate : ∀ u : Fin 28, 9 ≤ u → u < 15 → (a u ^ 2 + b u ^ 2) * a (u + 6) = -a u ∧ (a u ^ 2 + b u ^ 2) * b (u + 6) = -b u
  differ : ¬(a 13 = a 14 ∧ b 13 = b 14)

theorem Pattern.numbers {x : Fin 28 → E} (H : Pattern x) {a b : Fin 28 → ℝ} (F : Flat x a b) : Numbers a b := by
  obtain ⟨s, s0, ip⟩ := F.ip
  have orth : ∀ i j : Fin 28, i < 21 → j < 21 → ((i, j) ∈ contacts ∨ ∃ t ∈ triples, i = t.1 ∧ j = t.2.1) → a i * a j + b i * b j = -1 := by
    intro i j hi hj h
    have z : ⟪x i, x j⟫_ℝ = 0 := by
      rcases h with h | ⟨t, ht, rfl, rfl⟩
      · exact H.contact _ (List.mem_append_left _ h)
      · exact (H.triple t ht).1
    rw [ip i j hi hj] at z
    have := (mul_eq_zero.1 z).resolve_left (mul_ne_zero (s0 i hi) (s0 j hj))
    linarith
  have mem : ∀ u : Fin 28, 9 ≤ u → u < 15 → (u, u + 6, u + 12) ∈ triples ∧ u < 21 ∧ u + 6 < 21 ∧ 21 ≤ u + 12 ∧ u + 12 < 27 := by decide
  have mate : ∀ u : Fin 28, 9 ≤ u → u < 15 → (a u ^ 2 + b u ^ 2) * a (u + 6) = -a u ∧ (a u ^ 2 + b u ^ 2) * b (u + 6) = -b u := by
    intro u h1 h2
    obtain ⟨ht, i1, i2, i3, i4⟩ := mem u h1 h2
    have T := H.triple _ ht
    have o := orth u (u + 6) i1 i2 (Or.inr ⟨_, ht, rfl, rfl⟩)
    obtain ⟨p, q, n, e, k⟩ := F.polar u (u + 12) i1 i3 i4 T.2.1
    have e' := (k (u + 6) i2).1 T.2.2
    have c : a u * b (u + 6) = b u * a (u + 6) := by
      by_cases hp : p = 0
      · have hq : q ≠ 0 := fun h => n ⟨hp, h⟩
        rw [hp] at e e'
        have e1 : b u = 0 := by simpa [hq] using e
        have e2 : b (u + 6) = 0 := by simpa [hq] using e'
        rw [e1, e2]; ring
      · exact mul_left_cancel₀ hp (by linear_combination b (u + 6) * e - b u * e')
    exact ⟨by linear_combination a u * o - b u * c, by linear_combination b u * o + a u * c⟩
  have low : ∀ i : Fin 28, 9 ≤ i → i < 15 → 1 ≤ a i ^ 2 + b i ^ 2 := by
    intro i h1 h2
    have h := F.height i (h2.trans (by decide))
    have l := H.low i h1 h2
    have : 0 < 1 + a i ^ 2 + b i ^ 2 := by positivity
    nlinarith
  refine ⟨low, orth, mate, fun h => ?_⟩
  have m1 := mate 13 (by decide) (by decide); have m2 := mate 14 (by decide) (by decide)
  have l1 := low 13 (by decide) (by decide)
  rw [← h.1, ← h.2] at m2
  have N : a 13 ^ 2 + b 13 ^ 2 ≠ 0 := by linarith
  have p1 := F.same 13 14 (by decide) (by decide) h.1 h.2
  refine H.differ ⟨p1, F.same 19 20 (by decide) (by decide) (mul_left_cancel₀ N (m1.1.trans m2.1.symm)) (mul_left_cancel₀ N (m1.2.trans m2.2.symm)), ?_⟩
  -- the normals
  have rX : Par (x 27) (x 27) := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have oE := H.triple (13, 19, 25) (by decide); have oF := H.triple (14, 20, 26) (by decide)
  have xE := ip_zero_comm (H.contact (25, 27) (by decide)); have xF := ip_zero_comm (H.contact (26, 27) (by decide))
  have c0 : cr (x 27) (x 13) ≠ 0 := by
    intro e
    have k : ⟪cr (x 27) (x 13), cr (x 27) (x 13)⟫_ℝ = ⟪x 27, x 27⟫_ℝ * ⟪x 13, x 13⟫_ℝ - ⟪x 27, x 13⟫_ℝ ^ 2 := by
      simp only [ip_coord]; simp [cr]; ring
    rw [e, inner_zero_left] at k
    have l := H.low 13 (by decide) (by decide)
    have p := mul_pos (real_inner_self_pos.2 (H.ne_zero 27)) (real_inner_self_pos.2 (H.ne_zero 13))
    rw [cosSq, div_le_iff₀ p] at l
    linarith
  have a1 := par_cr xE oE.2.1 (H.ne_zero 25) c0
  have a2 := par_cr xF (((p1.orth ⟨1, one_ne_zero, (one_smul _ _).symm⟩).2 oF.2.1)) (H.ne_zero 26) c0
  exact a1.trans a2.symm

namespace Numbers

variable {a b : Fin 28 → ℝ}

/-- The table of section 2, and `Δ > 0`. -/
lemma table (N : Numbers a b) : let U := a 13 ^ 2 + b 13 ^ 2; let V := a 14 ^ 2 + b 14 ^ 2; let w := a 13 * a 14 + b 13 * b 14
    (a 9 * a 13 + b 9 * b 13 = U ∧ a 9 * a 14 + b 9 * b 14 = -1) ∧ (a 10 * a 13 + b 10 * b 13 = U ∧ a 10 * a 14 + b 10 * b 14 = V) ∧
    (a 11 * a 13 + b 11 * b 13 = -1 ∧ a 11 * a 14 + b 11 * b 14 = V) ∧ (a 12 * a 13 + b 12 * b 13 = -1 ∧ a 12 * a 14 + b 12 * b 14 = -1) ∧
    0 < U * V - w ^ 2 ∧ 1 ≤ U ∧ 1 ≤ V := by
  intro U V w
  have o := N.orth
  have e1 := N.mate 13 (by decide) (by decide); have e2 := N.mate 14 (by decide) (by decide)
  have g : ∀ i, a i * a 19 + b i * b 19 = -1 → a i * a 13 + b i * b 13 = U := fun i h => by
    have e : (13 : Fin 28) + 6 = 19 := rfl
    rw [e] at e1; linear_combination a i * e1.1 + b i * e1.2 - U * h
  have g' : ∀ i, a i * a 20 + b i * b 20 = -1 → a i * a 14 + b i * b 14 = V := fun i h => by
    have e : (14 : Fin 28) + 6 = 20 := rfl
    rw [e] at e2; linear_combination a i * e2.1 + b i * e2.2 - V * h
  have d1 := o 12 13 (by decide) (by decide) (Or.inl (by decide)); have d2 := o 12 14 (by decide) (by decide) (Or.inl (by decide))
  refine ⟨⟨g 9 (o 9 19 (by decide) (by decide) (Or.inl (by decide))), o 9 14 (by decide) (by decide) (Or.inl (by decide))⟩,
    ⟨g 10 (o 10 19 (by decide) (by decide) (Or.inl (by decide))), g' 10 (o 10 20 (by decide) (by decide) (Or.inl (by decide)))⟩,
    ⟨o 11 13 (by decide) (by decide) (Or.inl (by decide)), g' 11 (o 11 20 (by decide) (by decide) (Or.inl (by decide)))⟩, ⟨d1, d2⟩, ?_,
    N.low 13 (by decide) (by decide), N.low 14 (by decide) (by decide)⟩
  have e : U * V - w ^ 2 = (a 13 * b 14 - b 13 * a 14) ^ 2 := by simp only [U, V, w]; ring
  rw [e]
  have : a 13 * b 14 - b 13 * a 14 ≠ 0 := fun z => N.differ
    ⟨by linear_combination a 13 * d2 - a 14 * d1 - b 12 * z, by linear_combination b 13 * d2 - b 14 * d1 + a 12 * z⟩
  positivity

/-- Inner products from the table: `Δ (y·z)`. -/
lemma gram (y1 y2 z1 z2 : ℝ) : let U := a 13 ^ 2 + b 13 ^ 2; let V := a 14 ^ 2 + b 14 ^ 2; let w := a 13 * a 14 + b 13 * b 14
    (U * V - w ^ 2) * (y1 * z1 + y2 * z2) = V * (y1 * a 13 + y2 * b 13) * (z1 * a 13 + z2 * b 13) -
      w * ((y1 * a 13 + y2 * b 13) * (z1 * a 14 + z2 * b 14) + (y1 * a 14 + y2 * b 14) * (z1 * a 13 + z2 * b 13)) +
      U * (y1 * a 14 + y2 * b 14) * (z1 * a 14 + z2 * b 14) := by
  intro U V w; simp only [U, V, w]; ring

end Numbers

end NineTriples
