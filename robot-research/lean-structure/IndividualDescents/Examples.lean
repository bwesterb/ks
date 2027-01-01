import IndividualDescents.External

/-!
# Controls
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares NineRequired

namespace IndividualDescents

/-- The strict ratios of the text. -/
theorem ratios : let L : ℚ := 86784169238787; let B : ℚ := 86210633706120; let P : ℚ := 100000000000012; let H : ℚ := 85066184569716
    P - B = 13789366293892 ∧ 6 * L - 5 * P = 20705015432662 ∧ 1.501 < (6 * L - 5 * P) / (P - B) ∧ 0.24339 < (6 * L - 5 * P) / H ∧
      0.08129 < (6 * L - 5 * P - (P - B)) / H ∧ 0.543 < (7 * L - 6 * P) / (P - B) := by
  norm_num

/-- The conditions on the table can be satisfied (by a table that is much too weak): one row, `w c = c / 4`. -/
theorem weak_table : Flanks (ι := Unit) (fun _ => 1) (fun _ c => max 0 (min c 1) / 4) (fun _ => 0) (1 / 4) (1 / 4) 1 (1 / 4) where
  p_pos _ := one_pos
  w_nonneg _ c := by have := le_max_left 0 (min c 1); positivity
  w_le _ c := by have := max_le zero_le_one (min_le_right c 1); linarith
  mono _ c d h := by
    have : max 0 (min c 1) ≤ max 0 (min d 1) := max_le_max le_rfl (min_le_min h le_rfl)
    change max 0 (min c 1) / 4 ≤ max 0 (min d 1) / 4
    linarith
  e_nonneg _ := le_rfl
  e_half _ := by norm_num
  zero _ c h h' := absurd h (not_lt.2 h')
  pos _ c h := by
    have : 0 < max 0 (min c 1) := lt_max_of_lt_right (lt_min h one_pos)
    change 0 < max 0 (min c 1) / 4
    linarith
  apart _ c d _ _ _ _ _ := by
    have h1 := max_le zero_le_one (min_le_right c 1)
    have h2 := max_le zero_le_one (min_le_right d 1)
    have h3 := D_ge_half c d
    linarith
  triple c d f hc hd hf hs := by
    simp only [U, Finset.univ_unique, Finset.sum_singleton]
    rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right hc.le, max_eq_right hd.le,
      max_eq_right hf.le]
    linarith
  pair c d hc hd hs := by
    simp only [U, Finset.univ_unique, Finset.sum_singleton]
    rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right hc.le, max_eq_right hd.le]
    linarith
  total := by simp
  slope c d h0 hcd h1 := by
    simp only [U, Finset.univ_unique, Finset.sum_singleton]
    rw [min_eq_left h1, min_eq_left (by linarith), max_eq_right h0, max_eq_right (by linarith)]
    linarith

/-- If `v` cannot receive zero there is an untouched triple (from inequality (1) and the weak table). -/
theorem sides_only {V : Type} {x : V → E} {v : V} {T : Finset (Finset V)} (F : Family x v T) : (untouched x v T).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have S := sumBound x v T F _ _ _ _ _ _ _ weak_table
  have e : descending x v T = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
    obtain ⟨-, u, -, -, y, hy⟩ := mem_descending.1 ht
    classical
    obtain ⟨t, ht, -⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hy).1
    rw [h] at ht; exact Finset.notMem_empty _ ht
  rw [h, e] at S
  norm_num at S

end IndividualDescents
