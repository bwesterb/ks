import LayersOfWeight.Layers

/-!
# Weight twenty-seven and weight thirty (math-model 107zh, sections 2 and 3): READ THIS
-/

open scoped InnerProductSpace
open TriangleRules Finset
open WeightedCircle (len)
open FifteenOff (Indep)
open Classical

namespace LayersOfWeight

/-! ### Right angles on few rays -/

/-- **At most 68 right angles on 28 rays.** -/
theorem sixty_eight (V : Type) [Fintype V] (x : V → E) (h : SeventyTwo.Rays x) (hc : Fintype.card V = 28) : SeventyTwo.angles x ≤ 68 := by
  by_contra big
  have le : SeventyTwo.angles x ≤ 69 := SeventyFive.table.2.2.1 V x h hc
  have e : SeventyTwo.angles x = 69 := by omega
  by_cases h3 : ∀ v, 3 ≤ SeventyTwo.deg x v
  · haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have hw := SeventyFive.weightedBound V x h h3
    rw [hc, e] at hw
    have sd := SeventyTwo.sum_deg (x := x)
    obtain ⟨v, hv⟩ : ∃ v, SeventyTwo.deg x v ≤ 4 := by
      by_contra none
      push Not at none
      have := card_nsmul_le_sum univ (fun v => SeventyTwo.deg x v) 5 fun v _ => none v
      rw [card_univ, hc, sd, e] at this; norm_num at this
    have w1 : 12 ≤ SeventyFive.wt (SeventyTwo.deg x v) := by
      have := h3 v
      rcases (by omega : SeventyTwo.deg x v = 3 ∨ SeventyTwo.deg x v = 4) with k | k <;> rw [k] <;> norm_num [SeventyFive.wt]
    have w2 := single_le_sum (f := fun v => SeventyFive.wt (SeventyTwo.deg x v)) (fun v _ => SeventyFive.wt_nonneg _) (mem_univ v)
    norm_num at hw; linarith
  · push Not at h3
    obtain ⟨v, hv⟩ := h3
    have d := SeventyTwo.drop (x := x) v
    have := SeventyFive.table.2.1 ({v}ᶜ : Set V) (fun w => x w) ⟨fun w => h.ne_zero w, fun a b hab => h.not_parallel a b fun e => hab (Subtype.ext e)⟩
      (by rw [Fintype.card_compl_set, hc]; simp)
    omega

variable {V : Type} [Fintype V] {x : V → E} {w : V → ℕ}

omit [Fintype V] in
theorem sub_rays (hx : BowTies.IsRays x) (P : Finset V) : SeventyTwo.Rays fun v : P => x v :=
  ⟨fun v => hx.1 v, fun v w n => hx.2 v w fun e => n (Subtype.ext e)⟩

omit [Fintype V] in
/-- 104d. -/
theorem edges_le (hx : BowTies.IsRays x) (P : Finset V) (h : 1 ≤ #P) : 336 * (edges x P : ℤ) ≤ 11 * (#P : ℤ) ^ 2 + 529 * #P - 250 := by
  have := SeventyFive.bound_pos P _ (sub_rays hx P) (by rw [Fintype.card_coe]; exact h)
  rw [Fintype.card_coe] at this; exact this

omit [Fintype V] in
theorem edges_pairs (x : V → E) (P : Finset V) : 2 * edges x P ≤ #P * (#P - 1) := by
  have := (orthGraph fun v : P => x v).card_edgeFinset_le_card_choose_two
  rw [Fintype.card_coe, Nat.choose_two_right] at this
  have h2 : 2 * edges x P ≤ 2 * (#P * (#P - 1) / 2) := Nat.mul_le_mul_left 2 this
  omega

/-! ### Weight twenty-seven -/

/-- **Section 2**: on a support of at most 44 rays (the text: 31) some independent set has weight at least `W p 6`. -/
theorem six (hx : BowTies.IsRays x) (w : V → ℕ) (hs : #{v | 0 < w v} ≤ 44) :
    ∃ S, Indep x S ∧ ((∑ v, w v : ℕ) : ℝ) * pp 6 ≤ ∑ v ∈ S, (w v : ℝ) := by
  rcases Nat.eq_zero_or_pos (∑ v, w v) with z | hW
  · exact ⟨∅, fun a ha => absurd ha (notMem_empty _), by rw [z]; simp⟩
  have hN : ∀ v, w v ≤ ∑ v, w v := fun v => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
  obtain ⟨S, iS, hS⟩ := layer_bound hx.1 w hW hN
  refine ⟨S, iS, le_trans ?_ hS⟩
  have W0 : (0:ℝ) < (∑ v, w v : ℕ) := Nat.cast_pos.2 hW
  refine mul_le_mul_of_nonneg_left (pp_anti (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by norm_num)) ?_) W0.le
  rw [div_le_iff₀ W0]
  have le : 2 * ∑ j ∈ range (∑ v, w v), edges x (layer w j) ≤ 6 * ∑ v, w v := by
    have t := layers_total hN
    nth_rw 2 [← t]
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have c : #(layer w j) ≤ 44 := (card_le_card fun v hv => by
      have := (mem_filter.1 hv).2
      exact mem_filter.2 ⟨mem_univ _, by omega⟩).trans hs
    rcases Nat.eq_zero_or_pos #(layer w j) with k | k
    · have := edges_pairs x (layer w j); rw [k] at this ⊢; omega
    · have := edges_le hx _ k
      have c' : (#(layer w j) : ℤ) ≤ 44 := by exact_mod_cast c
      have k' : (1 : ℤ) ≤ #(layer w j) := by exact_mod_cast k
      have : 2 * (edges x (layer w j) : ℤ) ≤ 6 * #(layer w j) := by nlinarith
      exact_mod_cast this
  exact_mod_cast le

/-- **Weight 27 gives nine.** -/
theorem weight27 (hx : BowTies.IsRays x) (w : V → ℕ) (hW : ∑ v, w v = 27) : ∃ S, Indep x S ∧ 9 ≤ ∑ v ∈ S, w v := by
  have hs : #{v | 0 < w v} ≤ 44 := by
    have : #{v | 0 < w v} ≤ ∑ v, w v := by
      rw [card_filter]; exact sum_le_sum fun v _ => by split_ifs <;> omega
    omega
  obtain ⟨S, iS, hS⟩ := six hx w hs
  refine ⟨S, iS, ?_⟩
  rw [hW] at hS
  have t := table.1
  have : (8 : ℝ) < ((∑ v ∈ S, w v : ℕ) : ℝ) := by push_cast at hS ⊢; linarith
  exact_mod_cast this

/-! ### Weight thirty -/

/-- The sizes of the layers: squares. -/
theorem sq_sum (s : Finset ℕ) (f : ℕ → ℕ) : ∑ j ∈ s, f j ^ 2 ≤ (∑ j ∈ s, f j) ^ 2 := by
  rw [pow_two, sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [pow_two]; exact Nat.mul_le_mul_left _ (single_le_sum (fun _ _ => Nat.zero_le _) hj)

theorem conv {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1) : pp (s * a + t * b) ≤ s * pp a + t * pp b := by
  have := pp_convex.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) hs ht st
  simpa only [smul_eq_mul] using this

theorem decr {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) : pp b ≤ pp a := pp_anti (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans ab)) ab

/-- The chord of `p` through 4 and 5 is below `p` outside the interval. -/
theorem chord {y : ℝ} (y0 : 0 ≤ y) (h : y ≤ 4 ∨ 5 ≤ y) : pp 4 + (y - 4) * (pp 5 - pp 4) ≤ pp y := by
  rcases h with k | k
  · have c := conv (a := y) (b := 5) y0 (by norm_num) (s := 1 / (5 - y)) (t := (4 - y) / (5 - y))
      (by apply div_nonneg <;> linarith) (by apply div_nonneg <;> linarith) (by rw [← add_div]; exact (div_eq_one_iff_eq (by linarith)).2 (by ring))
    have h5 : (5:ℝ) - y ≠ 0 := by linarith
    rw [show 1 / (5 - y) * y + (4 - y) / (5 - y) * 5 = 4 by field_simp; ring,
      show 1 / (5 - y) * pp y + (4 - y) / (5 - y) * pp 5 = (pp y + (4 - y) * pp 5) / (5 - y) by ring, le_div_iff₀ (by linarith)] at c
    linarith
  · have c := conv (a := 4) (b := y) (by norm_num) (by linarith) (s := (y - 5) / (y - 4)) (t := 1 / (y - 4))
      (by apply div_nonneg <;> linarith) (by apply div_nonneg <;> linarith) (by rw [← add_div]; exact (div_eq_one_iff_eq (by linarith)).2 (by ring))
    have h5 : y - 4 ≠ 0 := by linarith
    rw [show (y - 5) / (y - 4) * 4 + 1 / (y - 4) * y = 5 by field_simp; ring,
      show (y - 5) / (y - 4) * pp 4 + 1 / (y - 4) * pp y = (pp y + (y - 5) * pp 4) / (y - 4) by ring, le_div_iff₀ (by linarith)] at c
    linarith

set_option maxHeartbeats 1000000 in
/-- **Weight 30 on at most 28 rays gives ten.** -/
theorem weight30 (hx : BowTies.IsRays x) (w : V → ℕ) (hW : ∑ v, w v = 30) (hs : #{v | 0 < w v} ≤ 28) : ∃ S, Indep x S ∧ 10 ≤ ∑ v ∈ S, w v := by
  have hN : ∀ v, w v ≤ 30 := fun v => by rw [← hW]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
  have tot := layers_total hN
  rw [hW] at tot
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ j ∈ range 30, edges x (layer w j) := ⟨_, rfl⟩
  -- enough: at most 68 pairs
  have enough : m ≤ 68 → ∃ S, Indep x S ∧ 10 ≤ ∑ v ∈ S, w v := by
    intro le
    obtain ⟨S, iS, hS⟩ := layer_bound hx.1 w (by omega) hN
    refine ⟨S, iS, ?_⟩
    rw [hW, ← hm] at hS
    have q : (((2 * m : ℕ) : ℝ) / ((30 : ℕ) : ℝ)) ≤ 68 / 15 := by
      have : (m : ℝ) ≤ 68 := by exact_mod_cast le
      push_cast; linarith
    have q0 : 0 ≤ (((2 * m : ℕ) : ℝ) / ((30 : ℕ) : ℝ)) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    generalize (((2 * m : ℕ) : ℝ) / ((30 : ℕ) : ℝ)) = y at hS q q0
    have a := decr q0 q
    have t := table.2.1
    have : (9 : ℝ) < ((∑ v ∈ S, w v : ℕ) : ℝ) := by push_cast at hS ⊢; linarith
    exact_mod_cast this
  have l0 : layer w 0 = ({v | 0 < w v} : Finset V) := rfl
  rw [← l0] at hs
  have anti : ∀ i j, i ≤ j → #(layer w j) ≤ #(layer w i) := fun i j h => card_le_card fun v hv => by
    have := (mem_filter.1 hv).2
    exact mem_filter.2 ⟨mem_univ _, by omega⟩
  -- the first layer and the rest
  have r30 : range 30 = insert 0 (Ico 1 30) := by ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
  have n0 : 0 ∉ Ico 1 30 := by simp
  have tot' := tot
  rw [r30, sum_insert n0] at tot'
  have hm' := hm
  rw [r30, sum_insert n0] at hm'
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ j ∈ Ico 1 30, #(layer w j) := ⟨_, rfl⟩
  rw [← hR] at tot'
  have sqR := sq_sum (Ico 1 30) fun j => #(layer w j)
  rw [← hR] at sqR
  have restE : 2 * ∑ j ∈ Ico 1 30, edges x (layer w j) + R ≤ ∑ j ∈ Ico 1 30, #(layer w j) ^ 2 := by
    rw [mul_sum, hR, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := edges_pairs x (layer w j)
    rcases Nat.eq_zero_or_pos #(layer w j) with k | k
    · rw [k] at this ⊢; omega
    · obtain ⟨c, hc⟩ : ∃ c, #(layer w j) = c + 1 := ⟨#(layer w j) - 1, by omega⟩
      rw [hc] at this ⊢; rw [Nat.add_sub_cancel] at this; nlinarith
  have e0 := fun h => edges_le hx (layer w 0) h
  have small : #(layer w 0) ≤ 26 → m ≤ 68 := by
    intro h26
    have one : 1 ≤ #(layer w 1) := by
      by_contra z
      have : R = 0 := hR.trans <| sum_eq_zero fun j hj => by have := anti 1 j (mem_Ico.1 hj).1; omega
      omega
    have zero : 1 ≤ #(layer w 0) := by have := anti 0 1 (by omega); omega
    -- squares
    have sq : ∑ j ∈ range 30, (#(layer w j) : ℤ) ^ 2 ≤ 692 := by
      rcases le_or_gt 4 #(layer w 0) with h4 | h4
      · rw [r30, sum_insert n0]
        have a : ∑ j ∈ Ico 1 30, (#(layer w j) : ℤ) ^ 2 ≤ (R : ℤ) ^ 2 := by exact_mod_cast sqR
        have b : (R : ℤ) = 30 - #(layer w 0) := by omega
        have c1 : (4 : ℤ) ≤ #(layer w 0) := by exact_mod_cast h4
        have c2 : (#(layer w 0) : ℤ) ≤ 26 := by exact_mod_cast h26
        rw [b] at a
        nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 c2)]
      · have : ∑ j ∈ range 30, (#(layer w j) : ℤ) ^ 2 ≤ ∑ j ∈ range 30, 3 * (#(layer w j) : ℤ) := sum_le_sum fun j _ => by
          have := anti 0 j (by omega)
          have : (#(layer w j) : ℤ) ≤ 3 := by omega
          nlinarith
        rw [← mul_sum] at this
        have t : ∑ j ∈ range 30, (#(layer w j) : ℤ) = 30 := by exact_mod_cast tot
        rw [t] at this; linarith
    have each : ∀ j ∈ range 30, 336 * (edges x (layer w j) : ℤ) ≤ 11 * (#(layer w j) : ℤ) ^ 2 + 529 * #(layer w j) - 250 * (if j < 2 then 1 else 0) := by
      intro j _
      split_ifs with h
      · have : 1 ≤ #(layer w j) := by
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption
        have := edges_le hx _ this; linarith
      · rcases Nat.eq_zero_or_pos #(layer w j) with k | k
        · have := edges_pairs x (layer w j); rw [k] at this ⊢
          have : edges x (layer w j) = 0 := by omega
          rw [this]; norm_num
        · have := edges_le hx _ k; linarith
    have s := sum_le_sum each
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at s
    have t : ∑ j ∈ range 30, (#(layer w j) : ℤ) = 30 := by exact_mod_cast tot
    have i2 : ∑ j ∈ range 30, (if j < 2 then (1:ℤ) else 0) = 2 := by decide
    have hz : (m : ℤ) = ∑ j ∈ range 30, (edges x (layer w j) : ℤ) := by rw [hm]; push_cast; rfl
    rw [t, i2, ← hz] at s
    have : (m : ℤ) ≤ 68 := by omega
    exact_mod_cast this
  rcases (by omega : #(layer w 0) ≤ 26 ∨ #(layer w 0) = 27 ∨ #(layer w 0) = 28) with h | h | h
  · exact enough (small h)
  · have := e0 (by omega)
    rw [h] at this tot'
    have r : R = 3 := by omega
    rw [r] at sqR restE
    exact enough (by omega)
  have a68 : edges x (layer w 0) ≤ 68 := sixty_eight _ _ (sub_rays hx _) (by rw [Fintype.card_coe]; exact h)
  have r : R = 2 := by omega
  rw [r] at sqR restE
  by_cases m68 : m ≤ 68
  · exact enough m68
  have m69 : m = 69 := by omega
  -- the second layer has two rays, the third none
  have s1 : Ico 1 30 = insert 1 (Ico 2 30) := by ext j; simp only [mem_insert, mem_Ico]; omega
  have n1 : 1 ∉ Ico 2 30 := by simp
  have l1 : #(layer w 1) = 2 := by
    by_contra ne
    have le1 : #(layer w 1) ≤ 1 := by
      have := single_le_sum (f := fun j => #(layer w j)) (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 30 by simp)
      omega
    have : ∑ j ∈ Ico 1 30, edges x (layer w j) = 0 := sum_eq_zero fun j hj => by
      have a := anti 1 j (mem_Ico.1 hj).1
      have b := edges_pairs x (layer w j)
      rcases (by omega : #(layer w j) = 0 ∨ #(layer w j) = 1) with k | k <;> rw [k] at b <;> omega
    omega
  have l2 : #(layer w 2) = 0 := by
    have hR' := hR
    rw [s1, sum_insert n1, l1, r] at hR'
    have := single_le_sum (f := fun j => #(layer w j)) (fun _ _ => Nat.zero_le _) (show 2 ∈ Ico 2 30 by simp)
    omega
  have w2 : ∀ v, w v ≤ 2 := by
    intro v
    by_contra k
    have : v ∈ layer w 2 := mem_filter.2 ⟨mem_univ _, by omega⟩
    rw [card_eq_zero.1 l2] at this; exact absurd this (notMem_empty _)
  -- the chord through 4 and 5
  obtain ⟨-, -, t4, t5, t9, u4, u5⟩ := table
  set P := pp 4 with hP
  set Q := pp 5 with hQ
  have half : ∀ n : ℕ, P + ((n:ℝ) / 2 - 4) * (Q - P) - 0.00065 ≤ pp (n / 2) := by
    intro n
    by_cases h9 : n = 9
    · rw [h9, show ((9 : ℕ) : ℝ) / 2 = 9 / 2 by norm_num]; linarith
    · have := chord (y := (n:ℝ) / 2) (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (by
        rcases (by omega : n ≤ 8 ∨ 10 ≤ n) with h | h
        · left; have : (n:ℝ) ≤ 8 := by exact_mod_cast h
          linarith
        · right; have : (10:ℝ) ≤ n := by exact_mod_cast h
          linarith)
      linarith
  obtain ⟨S, iS, hS⟩ := first hx.1 w
  refine ⟨S, iS, ?_⟩
  have each : ∀ v, (w v : ℝ) * (5 * P - 4 * Q) + (len x w v : ℝ) * (Q - P) - (if 1 < w v then 0.0013 else 0) ≤ (w v : ℝ) * pp (len x w v / w v) := by
    intro v
    rcases (by have := w2 v; omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with k | k | k
    · have : len x w v = 0 := by unfold len; rw [k]; simp
      rw [this, k]; simp
    · have := chord (y := (len x w v : ℝ)) (Nat.cast_nonneg _) (by
        rcases (by omega : len x w v ≤ 4 ∨ 5 ≤ len x w v) with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h)
      rw [k]; simp only [lt_irrefl, ite_false, Nat.cast_one, div_one]; linarith
    · have := half (len x w v)
      rw [k]; norm_num; linarith
  have s := (sum_le_sum fun v (_ : v ∈ univ) => each v).trans hS
  have f1 : ∑ v, (w v : ℝ) = 30 := by exact_mod_cast hW
  have f2 : ∑ v, (len x w v : ℝ) = 138 := by
    have := layers_pairs hx.1 hN
    rw [← hm, m69] at this; exact_mod_cast this
  have f3 : ∑ v, (if 1 < w v then (0.0013:ℝ) else 0) = 2 * 0.0013 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : #(univ.filter fun v => 1 < w v) = 2 := l1
    rw [this]; norm_num
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, f1, f2, f3] at s
  have : (9 : ℝ) < ((∑ v ∈ S, w v : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- The open cap: weight at least `W (1 - 1/√2)`. -/
theorem weight31 (h0 : ∀ v, x v ≠ 0) (w : V → ℕ) (hW : 31 ≤ ∑ v, w v) : ∃ S, Indep x S ∧ 10 ≤ ∑ v ∈ S, w v := by
  obtain ⟨S, iS, hS⟩ := first h0 w
  refine ⟨S, iS, ?_⟩
  have r := root.2
  have each : ∀ v, (w v : ℝ) * (1 - 1 / √2) ≤ (w v : ℝ) * pp (len x w v / w v) := fun v =>
    mul_le_mul_of_nonneg_left (pp_cap (by positivity)) (Nat.cast_nonneg _)
  have s := (sum_le_sum fun v (_ : v ∈ univ) => each v).trans hS
  rw [← sum_mul] at s
  have f1 : (31:ℝ) ≤ ∑ v, (w v : ℝ) := by exact_mod_cast hW
  have : (9 : ℝ) < ((∑ v ∈ S, w v : ℕ) : ℝ) := by push_cast; nlinarith
  exact_mod_cast this

end LayersOfWeight
