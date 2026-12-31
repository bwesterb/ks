import WindingNumber.Graph

/-! Section 1 for the winding number (Gallai's theorem), and section 2 for any cyclic order. -/

open Classical TriangleRules
set_option linter.unusedSectionVars false

namespace WindingNumber

variable {V : Type} {G : SimpleGraph V} {r : V → ℕ} {L : List (List V)} {q : V → V → ℤ} {h s : V → ℤ} {α : V → ℝ}
  {K : Type} [LinearOrder K] {o : V → K}

/-! ### Turns and crossings -/

theorem crossing_nonneg (o : V → K) (u w : V) : 0 ≤ crossing o u w := by unfold crossing; split_ifs <;> norm_num

theorem crossing_two {u w : V} (n : o u ≠ o w) : crossing o u w + crossing o w u = 1 := by
  unfold crossing
  rcases lt_or_gt_of_ne n with c | c
  · simp [c, c.not_gt]
  · simp [c, c.not_gt]

/-- A turn is a difference of places, plus one if the cut at 0 is crossed. -/
theorem turnFrac_eq (α : V → ℝ) (u w : V) :
    turnFrac α u w = crossing (fun u => Int.fract (α u)) u w + (Int.fract (α w) - Int.fract (α u)) := by
  unfold turnFrac crossing
  have a0 := Int.fract_nonneg (α u); have a1 := Int.fract_lt_one (α u)
  have b0 := Int.fract_nonneg (α w); have b1 := Int.fract_lt_one (α w)
  have ha := Int.floor_add_fract (α u); have hb := Int.floor_add_fract (α w)
  rw [Int.fract_eq_iff]
  split_ifs with c
  · exact ⟨by push_cast; linarith, by push_cast; linarith, ⌊α w⌋ - ⌊α u⌋ - 1, by push_cast; linarith⟩
  · push Not at c
    exact ⟨by push_cast; linarith, by push_cast; linarith, ⌊α w⌋ - ⌊α u⌋, by push_cast; linarith⟩

/-- **The winding number is the number of crossings of a cut**, a whole number. -/
theorem winding_eq (α : V → ℝ) (C : List V) : winding α C = (along (crossing fun u => Int.fract (α u)) C : ℤ) := by
  unfold winding
  rw [along_cast, ← add_zero (along (fun u w => ((crossing (fun u => Int.fract (α u)) u w : ℤ) : ℝ)) C),
    ← along_diff (fun u => Int.fract (α u)) C, ← along_add]
  congr 1; funext u w; exact turnFrac_eq α u w

theorem total_winding (α : V → ℝ) (L : List (List V)) :
    total (turnFrac α) L = (total (crossing fun u => Int.fract (α u)) L : ℤ) := by
  rw [total_cast]; unfold total
  exact congrArg _ (List.map_congr_left fun C _ => by rw [← along_cast]; exact winding_eq α C)

/-- **The place of the cut does not matter**: move all vertices before `c` to the end. -/
theorem along_cut (o : V → K) (c : K) (C : List V) :
    along (crossing fun u => toLex (decide (o u < c), o u)) C = along (crossing o) C := by
  rw [← add_zero (along (crossing o) C), ← along_diff (fun u => if o u < c then (-1 : ℤ) else 0) C, ← along_add]
  congr 1; funext u w
  unfold crossing
  simp only [Prod.Lex.toLex_lt_toLex]
  by_cases a : o u < c <;> by_cases b : o w < c
  · simp [a, b]
  · have : ¬o w < o u := fun h => b (h.trans a)
    simp [a, b, this]
  · have : o w < o u := lt_of_lt_of_le b (not_lt.1 a)
    simp [a, b, this]
  · simp [a, b]

theorem turn_ne {u w : V} (n : turnFrac α u w ≠ 0) : Int.fract (α u) ≠ Int.fract (α w) := by
  intro e
  apply n
  rw [turnFrac_eq, e, sub_self, add_zero]
  simp [crossing, e]

/-! ### The dual gives independent sets -/

/-- If the two directions of every edge cost at most one together, the vertices with `s > 0` are independent, and `s ≤ 1` at a vertex
with a neighbour. -/
theorem IsPotential.indep (hp : IsPotential G q h s) (h2 : ∀ u w, G.Adj u w → q u w + q w u ≤ 1) :
    G.IsIndepSet {u | 0 < s u} ∧ ∀ u w, G.Adj u w → s u ≤ 1 := by
  have key : ∀ u w, G.Adj u w → s u + s w ≤ 1 := fun u w a => by
    have := hp.step_le u w a; have := hp.step_le w u a.symm; have := h2 u w a; linarith
  refine ⟨fun u hu w hw _ a => ?_, fun u w a => by have := key u w a; have := hp.nonneg w; linarith⟩
  have := key u w a
  have hu : 0 < s u := hu; have hw : 0 < s w := hw; omega

variable [Fintype V]

/-- The value of a dual is the weight of its independent set. -/
theorem IsPotential.value (hp : IsPotential G q h s) (h2 : ∀ u w, G.Adj u w → q u w + q w u ≤ 1) (hr : ∀ u, r u ≠ 0 → ∃ w, G.Adj u w) :
    ∑ u, (r u : ℤ) * s u = (∑ u with 0 < s u, r u : ℕ) := by
  rw [Finset.sum_filter]; push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases z : r u = 0
  · simp [z]
  · obtain ⟨w, a⟩ := hr u z
    have := (hp.indep h2).2 u w a
    have := hp.nonneg u
    split_ifs with c
    · rw [show s u = 1 by omega, mul_one]
    · rw [show s u = 0 by omega, mul_zero]

/-- **Section 1**, for costs `q ≥ 0` with `q u w + q w u ≤ 1` on every edge: a cover by simple rings and integers `h`, `s`, such that the cost
of the cover is the weight of the independent set `{s > 0}`. -/
theorem gallai_dual (hq : ∀ u w, G.Adj u w → 0 ≤ q u w) (h2 : ∀ u w, G.Adj u w → q u w + q w u ≤ 1) (hr : ∀ u, r u ≠ 0 → ∃ w, G.Adj u w) :
    ∃ (L : List (List V)) (h s : V → ℤ), RingCover G r L ∧ IsPotential G q h s ∧ G.IsIndepSet {u | 0 < s u} ∧
      total q L = (∑ u with 0 < s u, r u : ℕ) := by
  obtain ⟨L, h, s, h1, hp, h3⟩ := strong_rings hq hr
  exact ⟨L, h, s, h1, hp, (hp.indep h2).1, h3.trans (hp.value h2 hr)⟩

/-- **Minimum equals maximum.** -/
theorem least_eq_greatest (hq : ∀ u w, G.Adj u w → 0 ≤ q u w) (hr : ∀ u, r u ≠ 0 → ∃ w, G.Adj u w) :
    ∃ M, IsLeast {z | ∃ L, RingCover G r L ∧ total q L = z} M ∧
      IsGreatest {z | ∃ h s, IsPotential G q h s ∧ ∑ u, (r u : ℤ) * s u = z} M := by
  obtain ⟨L, h, s, h1, hp, h3⟩ := strong_rings hq hr
  refine ⟨_, ⟨⟨L, h1, rfl⟩, ?_⟩, ⟨⟨h, s, hp, h3.symm⟩, ?_⟩⟩
  · rintro z ⟨L', k, rfl⟩; rw [h3]; exact weak_rings hp k
  · rintro z ⟨h', s', k, rfl⟩; exact weak_rings k h1

/-! ### Lists of cliques -/

variable {T : Finset (Finset V)} {m : Finset V → ℕ}

theorem weighted_sum (S : Finset V) : ∑ u ∈ S, weighted T m u = ∑ t ∈ T, m t * {u ∈ t | u ∈ S}.card := by
  unfold weighted
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 2; ext u; simp [and_comm]

theorem weighted_univ : ∑ u, weighted T m u = ∑ t ∈ T, m t * t.card := by rw [weighted_sum]; simp

theorem weighted_neighbour (hT : ∀ t ∈ T, G.IsClique t ∧ 2 ≤ t.card) (u : V) (hu : weighted T m u ≠ 0) : ∃ w, G.Adj u w := by
  obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨ht, hut⟩ := Finset.mem_filter.1 ht
  obtain ⟨w, hw, n⟩ := Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two (hT t ht).2) u
  exact ⟨w, (hT t ht).1 hut hw n.symm⟩

/-- An independent set that misses a member of positive weight weighs at most `W - 1`. -/
theorem indep_weight (hT : ∀ t ∈ T, G.IsClique t) {S : Finset V} (hS : G.IsIndepSet S) :
    ∑ u ∈ S, weighted T m u ≤ ∑ t ∈ T, m t ∧ ((∃ t ∈ T, m t ≠ 0 ∧ ∀ u ∈ t, u ∉ S) → ∑ u ∈ S, weighted T m u + 1 ≤ ∑ t ∈ T, m t) := by
  have one : ∀ t ∈ T, {u ∈ t | u ∈ S}.card ≤ 1 := fun t ht => Finset.card_le_one.2 fun u hu w hw => by
    simp only [Finset.mem_filter] at hu hw
    by_contra n; exact hS hu.2 hw.2 n (hT t ht hu.1 hw.1 n)
  have le : ∀ t ∈ T, m t * {u ∈ t | u ∈ S}.card ≤ m t := fun t ht => by simpa using Nat.mul_le_mul_left (m t) (one t ht)
  rw [weighted_sum]
  refine ⟨Finset.sum_le_sum le, fun ⟨t, ht, n, e⟩ => ?_⟩
  refine Nat.succ_le_of_lt (Finset.sum_lt_sum le ⟨t, ht, ?_⟩)
  rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 e), mul_zero]; exact Nat.pos_of_ne_zero n

/-- **The exact dual**: if a dual has a value above `W - 1`, its independent set meets every member of positive weight. -/
theorem dual_colours (hT : ∀ t ∈ T, G.IsClique t ∧ 2 ≤ t.card) (h2 : ∀ u w, G.Adj u w → q u w + q w u ≤ 1)
    (hp : IsPotential G q h s) (big : ((∑ t ∈ T, m t : ℕ) : ℤ) - 1 < ∑ u, (weighted T m u : ℤ) * s u) :
    G.IsIndepSet {u | 0 < s u} ∧ ∀ t ∈ T, m t ≠ 0 → ∃ u ∈ t, 0 < s u := by
  refine ⟨(hp.indep h2).1, fun t ht n => ?_⟩
  by_contra! hc
  rw [hp.value h2 (weighted_neighbour hT)] at big
  have := (indep_weight (m := m) (fun t ht => (hT t ht).1) (S := Finset.univ.filter fun u => 0 < s u)
    (by simpa using (hp.indep h2).1)).2 ⟨t, ht, n, fun u hu h => absurd (Finset.mem_filter.1 h).2 (hc u hu).not_gt⟩
  omega

theorem list_bound (hT : ∀ t ∈ T, G.IsClique t ∧ 2 ≤ t.card) (hq : ∀ u w, G.Adj u w → 0 ≤ q u w)
    (h2 : ∀ u w, G.Adj u w → q u w + q w u ≤ 1) :
    ∃ (L : List (List V)) (h s : V → ℤ), RingCover G (weighted T m) L ∧ IsPotential G q h s ∧
      total q L = ∑ u, (weighted T m u : ℤ) * s u ∧
      (GraphUncolourable G {t ∈ T | m t ≠ 0} → total q L ≤ ((∑ t ∈ T, m t : ℕ) : ℤ) - 1) := by
  obtain ⟨L, h, s, h1, hp, h3⟩ := strong_rings hq (weighted_neighbour (m := m) hT)
  refine ⟨L, h, s, h1, hp, h3, fun hU => ?_⟩
  by_contra! big
  rw [h3] at big
  obtain ⟨i, c⟩ := dual_colours hT h2 hp big
  obtain ⟨t, ht, n⟩ := hU {u | 0 < s u} fun u hu w hw a => i hu hw a.ne a
  obtain ⟨ht, hm⟩ := Finset.mem_filter.1 ht
  obtain ⟨u, hu, hs⟩ := c t ht hm
  exact n u hu hs

/-! ### Real angles -/

theorem fract_cost (hα : ∀ u w, G.Adj u w → turnFrac α u w ≠ 0) (u w : V) (a : G.Adj u w) :
    crossing (fun u => Int.fract (α u)) u w + crossing (fun u => Int.fract (α u)) w u ≤ 1 :=
  (crossing_two (turn_ne (hα u w a))).le

end WindingNumber
