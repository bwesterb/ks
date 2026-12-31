import OneFullTriple.Eight

/-! From rays to slopes, in any real inner product space. -/

open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace OneFullTriple

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e v y z : H} {t : Finset H}

/-- **The slope** of `y`, seen from the unit vector `e`: `slope + e` is the point of the line of `y` at height one. -/
noncomputable def slope (e y : H) : H := (⟪e, y⟫_ℝ)⁻¹ • y - e

theorem slope_inner (he : ‖e‖ = 1) (hy : ⟪e, y⟫_ℝ ≠ 0) (hz : ⟪e, z⟫_ℝ ≠ 0) :
    ⟪slope e y, slope e z⟫_ℝ = ⟪y, z⟫_ℝ / (⟪e, y⟫_ℝ * ⟪e, z⟫_ℝ) - 1 := by
  have h1 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  unfold slope
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    h1, real_inner_comm e y]
  field_simp; ring

theorem slope_conflict (he : ‖e‖ = 1) (hy : ⟪e, y⟫_ℝ ≠ 0) (hz : ⟪e, z⟫_ℝ ≠ 0) : Conflict (slope e y) (slope e z) ↔ ⟪y, z⟫_ℝ = 0 := by
  unfold Conflict
  rw [slope_inner he hy hz]
  constructor
  · intro h
    have : ⟪y, z⟫_ℝ / (⟪e, y⟫_ℝ * ⟪e, z⟫_ℝ) = 0 := by linarith
    exact (div_eq_zero_iff.1 this).resolve_right (mul_ne_zero hy hz)
  · intro h; rw [h, zero_div]; norm_num

theorem slope_smul {r : ℝ} (hr : r ≠ 0) : slope e (r • y) = slope e y := by
  unfold slope
  rw [real_inner_smul_right, smul_smul, mul_inv, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr, mul_one]

/-- The squared overlap is the squared cosine. -/
theorem overlap_slope (he : ‖e‖ = 1) (hy : ⟪e, y⟫_ℝ ≠ 0) : overlap (slope e y) = ⟪e, y⟫_ℝ ^ 2 / ‖y‖ ^ 2 := by
  have := slope_inner he hy hy
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  rw [overlap, this, ← sq, add_sub_cancel, inv_div]

/-- The squared cosines of `e` with a base that spans it add up to one. -/
theorem sum_overlap (he : ‖e‖ = 1) (h : Spans e t) : ∑ y ∈ active e t, overlap (slope e y) = 1 := by
  classical
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 h.span
  have key : ∀ y ∈ t, f y * ⟪e, y⟫_ℝ = ⟪e, y⟫_ℝ ^ 2 / ‖y‖ ^ 2 := by
    intro y hy
    have y0 := pow_pos (norm_pos_iff.2 (h.ne_zero y hy)) 2
    have : ⟪e, y⟫_ℝ = f y * ‖y‖ ^ 2 := by
      conv_lhs => rw [← hf]
      rw [sum_inner, Finset.sum_eq_single_of_mem y hy, real_inner_smul_left, real_inner_self_eq_norm_sq]
      intro z hz hne
      rw [real_inner_smul_left, h.orth z hz y hy hne, mul_zero]
    rw [this]; field_simp
  have one : ∑ y ∈ t, f y * ⟪e, y⟫_ℝ = 1 := by
    have h1 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    conv_rhs => rw [← h1]
    conv_rhs => arg 2; rw [← hf]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun y _ => by rw [real_inner_smul_left, real_inner_comm]
  rw [← one, active, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases h0 : ⟪e, y⟫_ℝ = 0
  · simp [h0]
  · rw [ite_eq_left h0, overlap_slope he h0, key y hy]

/-- Two slopes in conflict whose squared overlaps add up to one are opposite. -/
theorem eq_opp_of_sum {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {a b : P} (h : Conflict a b) (hs : overlap a + overlap b = 1) :
    b = opp a := by
  refine h.eq_opp (le_of_sq_le_sq ?_ zero_le_one)
  have a0 := overlap_pos a
  have b0 := overlap_pos b
  rw [mul_pow, sq_eq, sq_eq, one_pow]
  have : ((overlap a)⁻¹ - 1) * ((overlap b)⁻¹ - 1) = 1 := by field_simp; linear_combination -hs
  exact this.le

theorem not_blocks_iff {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {A : Finset P} {r : P} (h : ¬Blocks A r) :
    ∃ c : Set P, Free c ∧ r ∈ c ∧ ∀ T ∈ A, T ∈ c ∨ opp T ∈ c := by
  unfold Blocks at h
  push Not at h
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, h2, fun T hT => or_iff_not_imp_left.2 (h3 T hT)⟩

theorem zero_free {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {c : Set P} (h : Free c) : Free (insert 0 c) := by
  rintro u (rfl | hu) w (rfl | hw) hc
  all_goals unfold Conflict at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · exact h u hu w hw hc

/-- The members of `F` with exactly two rays not orthogonal to `e`: the binary pairs. -/
noncomputable def pairSets (e : H) (F : Finset (Finset H)) : Finset (Finset H) := F.filter fun t => (active e t).card = 2

/-- **From rays to slopes.**  The bases with two active rays give a list `A` of binary pairs; a set `c` of slopes without conflict that meets
all these pairs, and all bases with more active rays, gives a selection of rays with `e`. -/
theorem lift (he : ‖e‖ = 1) (F : Finset (Finset H)) (hF : ∀ t ∈ F, Spans e t) :
    ∃ A : Finset H, A.card ≤ (pairSets e F).card ∧ (0 : H) ∉ A ∧ ∀ c : Set H, Free c → (∀ T ∈ A, T ∈ c ∨ opp T ∈ c) →
      (∀ t ∈ F, 3 ≤ (active e t).card → ∃ y ∈ active e t, slope e y ∈ c) →
      ∃ c' : H → Prop, IsSelection c' ∧ c' e ∧ (∀ y, ⟪e, y⟫_ℝ ≠ 0 → slope e y ∈ c → c' y) ∧ ∀ t ∈ F, ∃! y, y ∈ t ∧ c' y := by
  classical
  have ee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have act : ∀ t y, y ∈ active e t ↔ y ∈ t ∧ ⟪e, y⟫_ℝ ≠ 0 := fun t y => Finset.mem_filter
  -- every base with two active rays gives a binary pair
  have pair : ∀ t ∈ pairSets e F, ∃ T : H, T ≠ 0 ∧ ∀ c : Set H, (T ∈ c ∨ opp T ∈ c) → ∃ y ∈ active e t, slope e y ∈ c := by
    intro t ht
    obtain ⟨ht, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨y, z, ne, hyz⟩ := Finset.card_eq_two.1 h2
    have s := sum_overlap he (hF t ht)
    have my := (act t y).1 (by rw [hyz]; simp)
    have mz := (act t z).1 (by rw [hyz]; simp)
    rw [hyz, Finset.sum_pair ne] at s
    have c := (slope_conflict he my.2 mz.2).2 ((hF t ht).orth y my.1 z mz.1 ne)
    have o := eq_opp_of_sum c s
    refine ⟨slope e y, ?_, fun c h => ?_⟩
    · intro h0
      rw [h0] at c
      simp [Conflict] at c
    · rcases h with h | h
      · exact ⟨y, by rw [hyz]; simp, h⟩
      · exact ⟨z, by rw [hyz]; simp, by rwa [o]⟩
  choose! T T0 hT using pair
  refine ⟨(pairSets e F).image T, Finset.card_image_le, fun h => ?_, fun c hc hA h3 => ?_⟩
  · obtain ⟨t, ht, h⟩ := Finset.mem_image.1 h
    exact T0 t ht h
  have hc := zero_free hc
  have sel : IsSelection fun y => ⟪e, y⟫_ℝ ≠ 0 ∧ slope e y ∈ insert 0 c := by
    refine ⟨fun r y hr => ?_, fun y z _ _ hyz h => ?_⟩
    · simp only [slope_smul hr, real_inner_smul_right, mul_ne_zero_iff]
      tauto
    · exact hc _ h.1.2 _ h.2.2 ((slope_conflict he h.1.1 h.2.1).2 hyz)
  refine ⟨_, sel, ⟨by rw [ee]; exact one_ne_zero, Or.inl (by unfold slope; rw [ee]; simp)⟩, fun y h h' => ⟨h, Or.inr h'⟩, fun t ht => ?_⟩
  have s := sum_overlap he (hF t ht)
  have no0 : (active e t).card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero.1 h] at s
    simp at s
  have ex : ∃ y ∈ active e t, slope e y ∈ insert 0 c := by
    by_cases h : (active e t).card = 1
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h
      rw [hy, Finset.sum_singleton] at s
      refine ⟨y, by rw [hy]; exact Finset.mem_singleton_self y, Or.inl ?_⟩
      have h0 : ‖slope e y‖ ^ 2 = 0 := by rw [sq_eq, s]; norm_num
      rwa [sq_eq_zero_iff, norm_eq_zero] at h0
    · obtain ⟨y, h1, h2⟩ : ∃ y ∈ active e t, slope e y ∈ c := by
        by_cases h2 : (active e t).card = 2
        · have m : t ∈ pairSets e F := Finset.mem_filter.2 ⟨ht, h2⟩
          exact hT t m c (hA _ (Finset.mem_image_of_mem T m))
        · exact h3 t ht (by omega)
      exact ⟨y, h1, Or.inr h2⟩
  obtain ⟨y, h1, h2⟩ := ex
  have h1 := (act t y).1 h1
  refine ⟨y, ⟨h1.1, h1.2, h2⟩, fun z hz => ?_⟩
  by_contra hne
  exact sel.orth z y ((hF t ht).ne_zero z hz.1) ((hF t ht).ne_zero y h1.1) ((hF t ht).orth z hz.1 y h1.1 hne) ⟨hz.2, h1.2, h2⟩

/-- **The general theorem, for a unit vector.** -/
theorem select_unit (he : ‖e‖ = 1) (F : Finset (Finset H)) (hF : ∀ t ∈ F, Spans e t) (h3 : ∀ t ∈ F, (active e t).card ≤ 3)
    (h1 : ∀ s ∈ F, ∀ t ∈ F, (active e s).card = 3 → (active e t).card = 3 → s = t)
    (h9 : (∃ t ∈ F, (active e t).card = 3) → (pairSets e F).card ≤ 8) :
    ∃ c : H → Prop, IsSelection c ∧ c e ∧ ∀ t ∈ F, ∃! y, y ∈ t ∧ c y := by
  classical
  have act : ∀ t y, y ∈ active e t ↔ y ∈ t ∧ ⟪e, y⟫_ℝ ≠ 0 := fun t y => Finset.mem_filter
  obtain ⟨A, cA, A0, hl⟩ := lift he F hF
  suffices ∃ c : Set H, Free c ∧ (∀ T ∈ A, T ∈ c ∨ opp T ∈ c) ∧ ∀ t ∈ F, 3 ≤ (active e t).card → ∃ y ∈ active e t, slope e y ∈ c by
    obtain ⟨c, c1, c2, c3⟩ := this
    obtain ⟨c', h1, h2, -, h4⟩ := hl c c1 c2 c3
    exact ⟨c', h1, h2, h4⟩
  by_cases full : ∃ t ∈ F, (active e t).card = 3
  · obtain ⟨t, ht, t3⟩ := full
    have cA := cA.trans (h9 ⟨t, ht, t3⟩)
    obtain ⟨y1, y2, y3, n12, n13, n23, hy⟩ := Finset.card_eq_three.1 t3
    have s := sum_overlap he (hF t ht)
    have m1 := (act t y1).1 (by rw [hy]; simp)
    have m2 := (act t y2).1 (by rw [hy]; simp)
    have m3 := (act t y3).1 (by rw [hy]; simp)
    rw [hy, Finset.sum_insert (by simp [n12, n13]), Finset.sum_pair n23, ← add_assoc] at s
    have O := (hF t ht).orth
    have tr : Triple (slope e y1) (slope e y2) (slope e y3) :=
      ⟨(slope_conflict he m1.2 m2.2).2 (O _ m1.1 _ m2.1 n12), (slope_conflict he m1.2 m3.2).2 (O _ m1.1 _ m3.1 n13),
        (slope_conflict he m2.2 m3.2).2 (O _ m2.1 _ m3.1 n23), s⟩
    have : ∃ y ∈ active e t, ¬Blocks A (slope e y) := by
      rcases exists_root A0 cA tr with h | h | h
      exacts [⟨y1, by rw [hy]; simp, h⟩, ⟨y2, by rw [hy]; simp, h⟩, ⟨y3, by rw [hy]; simp, h⟩]
    obtain ⟨y, my, hb⟩ := this
    obtain ⟨c, c1, c2, c3⟩ := not_blocks_iff hb
    refine ⟨c, c1, c3, fun s hs ns => ?_⟩
    rw [h1 s hs t ht (le_antisymm (h3 s hs) ns) t3]
    exact ⟨y, my, c2⟩
  · obtain ⟨c, c1, -, c3⟩ := not_blocks_iff fun h : Blocks A 0 => h.ne_zero A0 rfl
    exact ⟨c, c1, c3, fun s hs ns => absurd ⟨s, hs, le_antisymm (h3 s hs) ns⟩ full⟩

/-- **Section 1 for rays, unit vector.** -/
theorem overlap_unit (he : ‖e‖ = 1) (F : Finset (Finset H)) (hF : ∀ t ∈ F, Spans e t) (h2 : ∀ t ∈ F, (active e t).card ≤ 2)
    {r : H} (hr : ⟪e, r⟫_ℝ ≠ 0) (h : ¬∃ c : H → Prop, IsSelection c ∧ c e ∧ c r ∧ ∀ t ∈ F, ∃! y, y ∈ t ∧ c y) :
    2 ≤ F.card ∧ ⟪e, r⟫_ℝ ^ 2 / ‖r‖ ^ 2 ≤ bound F.card := by
  obtain ⟨A, cA, A0, hl⟩ := lift he F hF
  have cA := cA.trans (Finset.card_filter_le _ _)
  have B : Blocks A (slope e r) := by
    by_contra hb
    obtain ⟨c, c1, c2, c3⟩ := not_blocks_iff hb
    obtain ⟨c', h1, h2, h3, h4⟩ := hl c c1 c3 fun t ht h => absurd (h2 t ht) (by omega)
    exact h ⟨c', h1, h2, h3 r hr c2, h4⟩
  exact ⟨(two_le_card A0 B).trans cA, by rw [← overlap_slope he hr]; exact overlap_le A0 B cA⟩

end OneFullTriple
