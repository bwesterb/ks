import PrescribedCuts.Weights
import PrescribedCuts.Blocks

/-! Section 1: the theorem on penalties, for one group, for antichains, and for cycles of switches. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches WindingNumber
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E} {P₀ P₁ : Set V} {u w z h : V} {s : Set V → ZMod 4} {g : Set V}

theorem mark_le (g : Set V) (i : ZMod 4) : mark x p a b P₀ P₁ g i ≤ 1 := by unfold mark; split_ifs <;> norm_num

theorem mark_outside (h : g ∉ blocks x p) (i : ZMod 4) : mark x p a b P₀ P₁ g i = 0 := by
  unfold mark
  rw [ite_eq_right]
  rintro ⟨u, hu, rfl, -⟩; exact h (mem_blocks hu)

theorem occurs_outside (hx : IsRays x) (hT : Bases x T) (h : g ∉ blocks x p) (i : ZMod 4) : occurs x T p a b g i = 0 := by
  refine Finset.sum_eq_zero fun u hu => ?_
  by_contra n
  exact h ((Finset.mem_filter.1 hu).2.1 ▸ mem_blocks (mult_active hx hT n).2)

/-- **For the group of an active ray `uᵢ(G)` is the weight of 051l.** -/
theorem occurs_active (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hu : Active x p u) (i : ZMod 4) :
    occurs x T p a b (block x p u) i = weight x T p a b u i := by
  unfold occurs weight
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h0 : mult x T p w = 0
  · simp [h0]
  · have hw := mult_active hx hT h0
    have : (block x p w = block x p u ∧ colour x p a b w = i) ↔ (SameGroup x p u w ∧ quadrant p a b (x w) = i) := by
      rw [block_eq hx hp, together_active hw hu]
      exact and_congr ⟨SameGroup.symm, SameGroup.symm⟩ Iff.rfl
    rw [if_congr this rfl rfl]

/-- The untouched bases met by the active rays in the chosen slots. -/
noncomputable def met (x : V → E) (T : Finset (Finset V)) (p a b : E) (s : Set V → ZMod 4) : Finset (Finset V) :=
  {t ∈ untouched x T p | ∃ u ∈ t, colour x p a b u = s (block x p u)}

theorem sum_occurs (hx : IsRays x) (hT : Bases x T) (hs : Independent x p a b s) : ∑ g, occurs x T p a b g (s g) = (met x T p a b s).card := by
  have : ∑ g, occurs x T p a b g (s g) = ∑ u with colour x p a b u = s (block x p u), mult x T p u := by
    unfold occurs
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (block x p u) (fun g _ hg => by simp [hg.symm]) (by simp)]
    simp
  rw [this, sum_mult_of_le_one]
  · unfold met; congr 1; ext t; simp
  · intro t ht u hu w hw c d
    by_contra n
    exact hs u w ⟨active_of_untouched hx hT ht hu, active_of_untouched hx hT ht hw, base_orth (hT t (mem_untouched.1 ht).1) hu hw n⟩
      ⟨(Finset.mem_filter.1 c).2, (Finset.mem_filter.1 d).2⟩

theorem met_le (s : Set V → ZMod 4) : (met x T p a b s).card ≤ (untouched x T p).card := Finset.card_filter_le _ _

/-- What the assignment of the slots `s` misses: only untouched bases. -/
theorem pick_misses (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (X : Axes p a b) (hs : Independent x p a b s) {t : Finset V} (ht : t ∈ T) :
    (∀ u ∈ t, u ∉ pick x p a b s) ↔ t ∈ untouched x T p ∧ t ∉ met x T p a b s := by
  constructor
  · intro n
    have hu : t ∈ untouched x T p := by
      refine mem_untouched.2 ⟨ht, fun u hu h0 => ?_⟩
      obtain ⟨w, hw, hc⟩ := (pick_ok hx hp X hs).2.2 t (hT t ht) ⟨u, hu, h0⟩
      exact n w hw hc
    refine ⟨hu, fun m => ?_⟩
    obtain ⟨u, h1, h2⟩ := (Finset.mem_filter.1 m).2
    exact n u h1 ((mem_pick_active (active_of_untouched hx hT hu h1)).2 h2)
  · rintro ⟨hu, n⟩ u h1 h2
    exact n (Finset.mem_filter.2 ⟨hu, u, h1, (mem_pick_active (active_of_untouched hx hT hu h1)).1 h2⟩)

/-- **"At each selection the sum of the chosen `w` is at most `t − 1`."** -/
theorem net_le (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocked x T p P₀ P₁) (h1 : ∀ u ∈ P₁, Off x p u) (X : Axes p a b)
    (hs : Independent x p a b s) : ∑ g, net x T p a b P₀ P₁ g (s g) ≤ (untouched x T p).card - 1 := by
  unfold net
  rw [Finset.sum_sub_distrib]
  have e : ∑ g, (occurs x T p a b g (s g) : ℤ) = (met x T p a b s).card := by exact_mod_cast sum_occurs hx hT hs
  have le : ((met x T p a b s).card : ℤ) ≤ (untouched x T p).card := by exact_mod_cast met_le s
  have p0 : 0 ≤ ∑ g, (mark x p a b P₀ P₁ g (s g) : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
  rw [e]
  by_cases c : ∃ g, Marked x p a b P₀ P₁ g (s g)
  · obtain ⟨g, hg⟩ := c
    have := Finset.single_le_sum (f := fun g => (mark x p a b P₀ P₁ g (s g) : ℤ)) (fun _ _ => by positivity) (Finset.mem_univ g)
    have k : mark x p a b P₀ P₁ g (s g) = 1 := by unfold mark; rw [ite_eq_left hg]
    simp only [k] at this; push_cast at this; linarith
  · push Not at c
    obtain ⟨k1, k2, -⟩ := pick_ok hx hp X hs
    obtain ⟨t, ht, n⟩ := hB _ k1 k2 (pick_obeys h1 hx hp c)
    obtain ⟨hu, hm⟩ := (pick_misses hx hT hp X hs ht).1 n
    have : (met x T p a b s).card < (untouched x T p).card := Finset.card_lt_card ⟨Finset.filter_subset _ _, fun q => hm (q hu)⟩
    have : ((met x T p a b s).card : ℤ) < (untouched x T p).card := by exact_mod_cast this
    linarith

theorem sum_mark : ∑ g, ∑ i, mark x p a b P₀ P₁ g i = marks x p a b P₀ P₁ := by
  unfold marks
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun g _ hg => Finset.sum_eq_zero fun i _ => mark_outside hg i

theorem sum_occurs_all (hT : Bases x T) : ∑ g, ∑ i, occurs x T p a b g i = 3 * (untouched x T p).card := by
  have : ∑ g, ∑ i, occurs x T p a b g i = ∑ u, mult x T p u := by
    unfold occurs
    simp only [Finset.sum_filter]
    rw [Finset.sum_congr rfl fun g _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (block x p u) (fun g _ hg => Finset.sum_eq_zero fun i _ => by simp [hg.symm]) (by simp)]
    simp
  rw [this, sum_mult, Finset.sum_congr rfl fun t ht => by rw [Finset.filter_true_of_mem fun u _ => Finset.mem_univ u, (hT t (mem_untouched.1 ht).1).2],
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- **"Over all four quadrants the sum is `3t − Z`."** -/
theorem sum_net (hT : Bases x T) : ∑ g, ∑ i, net x T p a b P₀ P₁ g i = 3 * (untouched x T p).card - marks x p a b P₀ P₁ := by
  unfold net
  simp only [Finset.sum_sub_distrib]
  rw [← sum_mark]; push_cast
  congr 1
  exact_mod_cast sum_occurs_all hT

section bounds
variable (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocked x T p P₀ P₁) (h1 : ∀ u ∈ P₁, Off x p u) (X : Axes p a b)
include hx hT hp hB h1 X

theorem net_free : ∀ s, Free (block x p) (ActiveOrth x p) (colour x p a b) s → ∑ g, net x T p a b P₀ P₁ g (s g) ≤ (untouched x T p).card - 1 :=
  fun _ hs => net_le hx hT hp hB h1 X hs

theorem budget_eq : ((4 : ℕ) : ℤ) * ((untouched x T p).card - 1) - ∑ g, ∑ i, net x T p a b P₀ P₁ g i = budgetK x T p a b P₀ P₁ := by
  rw [sum_net hT]; unfold budgetK; push_cast; ring

/-- **`K ≥ 0`.** -/
theorem budget_nonneg : 0 ≤ budgetK x T p a b P₀ P₁ := by
  have := weights_antichain (fun _ _ => active_symm) (groups_proper hp X) (net_free hx hT hp hB h1 X) ∅ (by simp)
  rwa [Finset.sum_empty, budget_eq hx hT hp hB h1 X] at this

/-- **The antichain version**: for an antichain of groups in the order of 051m the sum of `c(G)` is at most `K`. -/
theorem antichain_bound (A : Finset (Set V)) (hA : ∀ g ∈ A, ∀ g' ∈ A, ¬ZeroReach (block x p) (ActiveOrth x p) (colour x p a b) g g') :
    ∑ g ∈ A, rise (net x T p a b P₀ P₁ g) ≤ budgetK x T p a b P₀ P₁ := by
  rw [← budget_eq hx hT hp hB h1 X]
  exact weights_antichain (fun _ _ => active_symm) (groups_proper hp X) (net_free hx hT hp hB h1 X) A hA

omit hT hB h1 in
/-- Every arrow between two groups has a positive price, so the order has no cycle. -/
theorem arrow_pos (e : Arrow (block x p) (ActiveOrth x p)) :
    0 < (stepCost (colour x p a b) e : ℝ) + (blockPhase x p a b (to' e) - blockPhase x p a b (from' e)) := by
  obtain ⟨⟨u, w⟩, ⟨hu, hw, o⟩, n⟩ := e
  have k := edgePrice_eq hp X hu.1 hw.1 o
  simp only [from', to']
  rw [blockPhase_eq hx hp X hu.2, blockPhase_eq hx hp X hw.2]
  have := k.2.1
  rw [k.1] at this
  unfold stepCost step colour; push_cast; linarith

omit hT hB h1 in
theorem not_self (g : Set V) : ¬ZeroReach (block x p) (ActiveOrth x p) (colour x p a b) g g := no_return (arrow_pos hx hp X) g

/-- **`c(G) ≤ K` for every group.** -/
theorem group_bound (g : Set V) : rise (net x T p a b P₀ P₁ g) ≤ budgetK x T p a b P₀ P₁ := by
  have := antichain_bound hx hT hp hB h1 X {g} (by simpa using not_self hx hp X g)
  rwa [Finset.sum_singleton] at this

/-- **Cycles of switches with prescriptions** (051m, section 3): simple cycles of groups that visit every group `G` at least `c(G)` times, of total cost at most `K`. -/
theorem switch_cycles : ∃ L : List (List (Arrow (block x p) (ActiveOrth x p) ⊕ Set V)),
    IsCover (src from') (tgt to') (fun g => (rise (net x T p a b P₀ P₁ g)).toNat) L ∧ totalCost (price (stepCost (colour x p a b))) L ≤ budgetK x T p a b P₀ P₁ := by
  rw [← budget_eq hx hT hp hB h1 X]
  exact weights_cycles (fun _ _ => active_symm) (groups_proper hp X) (net_free hx hT hp hB h1 X)

end bounds

/-! ### Prices -/

/-- The slots marked by one request on `u`. -/
theorem price_zero (hu : Off x p u) (hx : IsRays x) (hp : p ≠ 0) : {i | Bit x p a b u i}.toFinset.card = requestPrice x p 1 u := by
  have z : ∀ c : ZMod 4, (Finset.univ.filter fun i => c = i).card = 1 ∧ (Finset.univ.filter fun i => c = i ∨ c = i + 2).card = 2 := by decide
  unfold requestPrice
  rcases (off_iff hx hp).1 hu with h | h
  · rw [ite_eq_right (fun q => q.1 h), ite_eq_left h, ← (z (colour x p a b u)).2]
    congr 1; ext i; simp [bit_hor h]
  · rw [ite_eq_left h]
    refine Eq.trans ?_ (z (colour x p a b u)).1
    congr 1; ext i; simp only [Set.mem_toFinset, Set.mem_ofPred_eq, bit_active h, Finset.mem_filter, Finset.mem_univ, true_and]

theorem price_one (hu : Off x p u) (hx : IsRays x) (hp : p ≠ 0) : {i | ¬Bit x p a b u i}.toFinset.card = requestPrice x p 3 u := by
  have z : ∀ c : ZMod 4, (Finset.univ.filter fun i => ¬c = i).card = 3 ∧ (Finset.univ.filter fun i => ¬(c = i ∨ c = i + 2)).card = 2 := by decide
  unfold requestPrice
  rcases (off_iff hx hp).1 hu with h | h
  · rw [ite_eq_right (fun q => q.1 h), ite_eq_left h, ← (z (colour x p a b u)).2]
    congr 1; ext i; simp [bit_hor h]
  · rw [ite_eq_left h]
    refine Eq.trans ?_ (z (colour x p a b u)).1
    congr 1; ext i; simp only [Set.mem_toFinset, Set.mem_ofPred_eq, bit_active h, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The prices**: an active zero costs at most one unit, an active one three, either bit on a horizontal two; together the prescriptions cost at most the sum. -/
theorem marks_le (hx : IsRays x) (hp : p ≠ 0) :
    marks x p a b P₀ P₁ ≤ ∑ u with u ∈ P₀, requestPrice x p 1 u + ∑ u with u ∈ P₁, requestPrice x p 3 u := by
  have one : ∀ u, ∑ g, ∑ i, (if Off x p u ∧ block x p u = g ∧ Bit x p a b u i then 1 else 0) ≤ requestPrice x p 1 u := by
    intro u
    rw [Finset.sum_eq_single (block x p u) (fun g _ hg => Finset.sum_eq_zero fun i _ => by simp [hg.symm]) (by simp)]
    by_cases hu : Off x p u
    · rw [← price_zero (a := a) (b := b) hu hx hp, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      simp [hu]
    · simp [hu]
  have three : ∀ u, ∑ g, ∑ i, (if Off x p u ∧ block x p u = g ∧ ¬Bit x p a b u i then 1 else 0) ≤ requestPrice x p 3 u := by
    intro u
    rw [Finset.sum_eq_single (block x p u) (fun g _ hg => Finset.sum_eq_zero fun i _ => by simp [hg.symm]) (by simp)]
    by_cases hu : Off x p u
    · rw [← price_one (a := a) (b := b) hu hx hp, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      simp [hu]
    · simp [hu]
  have le : ∀ g i, mark x p a b P₀ P₁ g i ≤ ∑ u with u ∈ P₀, (if Off x p u ∧ block x p u = g ∧ Bit x p a b u i then 1 else 0) +
      ∑ u with u ∈ P₁, if Off x p u ∧ block x p u = g ∧ ¬Bit x p a b u i then 1 else 0 := by
    intro g i
    unfold mark
    split_ifs with c
    · obtain ⟨u, h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := c
      · have := Finset.single_le_sum (f := fun u => if Off x p u ∧ block x p u = g ∧ Bit x p a b u i then 1 else 0) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ u, h3⟩)
        rw [ite_eq_left ⟨h1, h2, h4⟩] at this
        exact le_trans (le_trans this (le_of_eq (Finset.sum_congr (by ext; simp) fun _ _ => rfl))) (Nat.le_add_right _ _)
      · have := Finset.single_le_sum (f := fun u => if Off x p u ∧ block x p u = g ∧ ¬Bit x p a b u i then 1 else 0) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ u, h3⟩)
        rw [ite_eq_left ⟨h1, h2, h4⟩] at this
        exact le_trans (le_trans this (le_of_eq (Finset.sum_congr (by ext; simp) fun _ _ => rfl))) (Nat.le_add_left _ _)
    · exact Nat.zero_le _
  rw [← sum_mark]
  refine (Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ => le g i).trans ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_congr rfl fun g _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_le_sum fun u _ => one u
  · rw [Finset.sum_congr rfl fun g _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_le_sum fun u _ => three u

/-- **Several active zeros in one directed slot together cost one**: if all prescriptions are zeros of active rays in one slot of one group, then `Z ≤ 1`. -/
theorem marks_same_slot (g : Set V) (i : ZMod 4) (h0 : ∀ u ∈ P₀, Active x p u ∧ block x p u = g ∧ colour x p a b u = i) : marks x p a b P₀ ∅ ≤ 1 := by
  have : ∀ g' i', mark x p a b P₀ ∅ g' i' ≤ if g' = g ∧ i' = i then 1 else 0 := by
    intro g' i'
    unfold mark
    split_ifs with c d
    · exact le_rfl
    · obtain ⟨u, -, h2, ⟨h3, h4⟩ | ⟨h3, -⟩⟩ := c
      · obtain ⟨k1, k2, k3⟩ := h0 u h3
        exact absurd ⟨h2.symm.trans k2, ((bit_active k1).1 h4).symm.trans k3⟩ d
      · exact absurd h3 (Set.notMem_empty u)
    all_goals exact Nat.zero_le _
  rw [← sum_mark]
  refine (Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ => this g i).trans ?_
  rw [Finset.sum_eq_single g (fun g' _ hg => Finset.sum_eq_zero fun i' _ => by simp [hg]) (by simp)]
  simp

theorem marks_empty : marks x p a b (∅ : Set V) ∅ = 0 := by
  have : ∀ g i, mark x p a b (∅ : Set V) ∅ g i = 0 := fun g i => by
    unfold mark; rw [ite_eq_right]; rintro ⟨u, -, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> exact h
  unfold marks; simp [this]

theorem blocked_empty : Blocked x T p ∅ ∅ ↔ Blocks x T p :=
  ⟨fun h c h1 h2 => h c h1 h2 ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩, fun h c h1 h2 _ => h c h1 h2⟩

/-- **Inequality (2) of 051l is the case without prescriptions.** -/
theorem old_weights (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) (hu : Active x p u) :
    4 + ∑ j, (weight x T p a b u (j + 1) - weight x T p a b u j) ≤ (untouched x T p).card := by
  have h := group_bound hx hT hp (blocked_empty.2 hB) (by simp) X (block x p u)
  have m0 : ∀ g i, mark x p a b (∅ : Set V) ∅ g i = 0 := fun g i => by
    unfold mark; rw [ite_eq_right]; rintro ⟨u, -, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> exact h
  unfold budgetK rise net at h
  rw [marks_empty] at h
  simp only [m0, occurs_active hx hT hp hu] at h
  have : ((∑ j, (weight x T p a b u (j + 1) - weight x T p a b u j) : ℕ) : ℤ) =
      ∑ j, max ((weight x T p a b u (j + 1) : ℤ) - (0 : ℕ) - ((weight x T p a b u j : ℤ) - (0 : ℕ))) 0 := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    omega
  have : (4 : ℤ) + ((∑ j, (weight x T p a b u (j + 1) - weight x T p a b u j) : ℕ) : ℤ) ≤ (untouched x T p).card := by rw [this]; push_cast at h ⊢; linarith
  exact_mod_cast this

end PrescribedCuts
