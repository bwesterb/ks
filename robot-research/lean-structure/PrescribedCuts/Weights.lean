import PrescribedCuts.Statement

/-! Section 1 without geometry: any integer weights on the slots, also negative ones.  Groups with colours in `ZMod m`. -/

open Classical WindingNumber
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {R G : Type} [Fintype R] [Fintype G] {m : ℕ} [NeZero m] {grp : R → G} {adj : R → R → Prop} {k : R → ZMod m} {W : G → ZMod m → ℤ} {B : ℤ}

/-- One slot in every group, and the rays in these slots are pairwise not joined. -/
def Free (grp : R → G) (adj : R → R → Prop) (k : R → ZMod m) (s : G → ZMod m) : Prop := ∀ u w, adj u w → ¬(k u = s (grp u) ∧ k w = s (grp w))

/-- **The selection for the colour `i`**: slot `i` after a shift by `h`, or the next slot in the groups that may switch (`z = 1`) and gain by it. -/
noncomputable def better (W : G → ZMod m → ℤ) (h z : G → ℤ) (i : ZMod m) (g : G) : ZMod m :=
  i + (h g : ZMod m) + if z g = 1 ∧ W g (i + (h g : ZMod m)) < W g (i + (h g : ZMod m) + 1) then 1 else 0

theorem better_free (sym : ∀ u w, adj u w → adj w u) (hk : ProperOn adj k) {h z : G → ℤ} (hd : IsDual (from' (grp := grp) (adj := adj)) to' (stepCost k) h z)
    (i : ZMod m) : Free grp adj k (better W h z i) := by
  intro u w a ⟨e1, e2⟩
  refine dual_proper (grp := grp) sym hk hd (v := fun g => if z g = 1 ∧ W g (i + (h g : ZMod m)) < W g (i + (h g : ZMod m) + 1) then 1 else 0)
    (fun g => by split_ifs <;> norm_num) (fun g => by
      split_ifs with c
      · exact c.1.ge
      · exact hd.zero_le g) u w a ?_
  unfold shifted
  rw [e1, e2]
  unfold better
  push_cast
  ring

theorem rise_nonneg (w : ZMod m → ℤ) : 0 ≤ rise w := Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem sum_shift (w : ZMod m → ℤ) (d : ZMod m) : ∑ i, w (i + d) = ∑ i, w i := Equiv.sum_comp (Equiv.addRight d) w

/-- The weight of all `m` selections together: all weights once, and the improvements. -/
theorem better_sum {h z : G → ℤ} (h0 : ∀ g, z g = 0 ∨ z g = 1) :
    ∑ i, ∑ g, W g (better W h z i g) = ∑ g, ∑ i, W g i + ∑ g, rise (W g) * z g := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e : ∀ i, W g (better W h z i g) = W g (i + (h g : ZMod m)) + max (W g (i + (h g : ZMod m) + 1) - W g (i + (h g : ZMod m))) 0 * z g := by
    intro i
    unfold better
    rcases h0 g with c | c
    · simp [c]
    · rw [c]
      split_ifs with q
      · rw [max_eq_left (by linarith [q.2])]; ring
      · rw [max_eq_right (by by_contra! n; exact q ⟨rfl, by linarith⟩), add_zero]; ring
  simp only [e]
  rw [Finset.sum_add_distrib, sum_shift (W g), ← Finset.sum_mul, sum_shift (fun i => max (W g (i + 1) - W g i) 0)]
  rfl

/-- **The general bound.**  `W` gives integer weights to the slots; every free choice of one slot in every group weighs at most `B`.  Then for every dual `h`, `z` (shifts `h`, and a set
`z = 1` of groups that can switch independently) `∑ z(g)·∑ᵢ(Wᵢ₊₁ − Wᵢ)₊ ≤ m·B − ∑ W`. -/
theorem weights_bound (sym : ∀ u w, adj u w → adj w u) (hk : ProperOn adj k) (hB : ∀ s, Free grp adj k s → ∑ g, W g (s g) ≤ B) {h z : G → ℤ}
    (hd : IsDual (from' (grp := grp) (adj := adj)) to' (stepCost k) h z) : ∑ g, rise (W g) * z g ≤ m * B - ∑ g, ∑ i, W g i := by
  have z01 : ∀ g, z g = 0 ∨ z g = 1 := fun g => by have := hd.zero_le g; have := hd.le_one g; omega
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hB _ (better_free (W := W) sym hk hd i)
  rw [better_sum z01, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at s
  linarith

/-- **Equality in the general bound**: then each of the `m` selections weighs exactly `B`. -/
theorem weights_equal (sym : ∀ u w, adj u w → adj w u) (hk : ProperOn adj k) (hB : ∀ s, Free grp adj k s → ∑ g, W g (s g) ≤ B) {h z : G → ℤ}
    (hd : IsDual (from' (grp := grp) (adj := adj)) to' (stepCost k) h z) (he : ∑ g, rise (W g) * z g = m * B - ∑ g, ∑ i, W g i) (i : ZMod m) :
    Free grp adj k (better W h z i) ∧ ∑ g, W g (better W h z i g) = B := by
  have z01 : ∀ g, z g = 0 ∨ z g = 1 := fun g => by have := hd.zero_le g; have := hd.le_one g; omega
  have f := better_free (W := W) sym hk hd
  refine ⟨f i, ?_⟩
  have s : ∑ i, ∑ g, W g (better W h z i g) = ∑ _i : ZMod m, B := by
    rw [better_sum z01, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; linarith
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => hB _ (f i)).1 s i (Finset.mem_univ i)

/-- The dual that belongs to an antichain `A` of the arrows of cost zero (051m, section 2): first switch all groups before `A`, then any part of `A`. -/
theorem antichain_dual (hk : ProperOn adj k) (A : Finset G) (hA : ∀ g ∈ A, ∀ g' ∈ A, ¬ZeroReach grp adj k g g') :
    IsDual (from' (grp := grp) (adj := adj)) to' (stepCost k) (fun g => if ∃ g' ∈ A, ZeroReach grp adj k g g' then 1 else 0) (fun g => if g ∈ A then 1 else 0) := by
  refine ⟨fun g => by split_ifs <;> norm_num, fun g => by split_ifs <;> norm_num, fun e => ?_⟩
  have n := stepCost_nonneg hk e
  have le : (if ∃ g' ∈ A, ZeroReach grp adj k (to' e) g' then (1 : ℤ) else 0) + (if to' e ∈ A then 1 else 0) ≤ 1 := by
    split_ifs with h1 h2
    · obtain ⟨g', a, b⟩ := h1; exact absurd b (hA _ h2 g' a)
    all_goals norm_num
  have p : (0 : ℤ) ≤ if ∃ g' ∈ A, ZeroReach grp adj k (from' e) g' then (1 : ℤ) else 0 := by split_ifs <;> norm_num
  rcases n.lt_or_eq with h | h
  · linarith
  by_cases q : (∃ g' ∈ A, ZeroReach grp adj k (to' e) g') ∨ to' e ∈ A
  · have : ∃ g' ∈ A, ZeroReach grp adj k (from' e) g' := by
      rcases q with ⟨g', a, b⟩ | a
      · exact ⟨g', a, Relation.TransGen.head ⟨e, h.symm, rfl, rfl⟩ b⟩
      · exact ⟨_, a, Relation.TransGen.single ⟨e, h.symm, rfl, rfl⟩⟩
    rw [ite_eq_left this]; linarith
  · push Not at q
    rw [ite_eq_right (by push Not; exact q.1), ite_eq_right q.2]; linarith

/-- **Antichains, for any weights.** -/
theorem weights_antichain (sym : ∀ u w, adj u w → adj w u) (hk : ProperOn adj k) (hB : ∀ s, Free grp adj k s → ∑ g, W g (s g) ≤ B)
    (A : Finset G) (hA : ∀ g ∈ A, ∀ g' ∈ A, ¬ZeroReach grp adj k g g') : ∑ g ∈ A, rise (W g) ≤ m * B - ∑ g, ∑ i, W g i := by
  have := weights_bound sym hk hB (antichain_dual hk A hA)
  simpa [Finset.sum_ite_mem] using this

/-- **Cycles of switches, for any weights** (051m, section 3): simple cycles of groups that visit every `g` at least `∑ᵢ(Wᵢ₊₁ − Wᵢ)₊` times, of total cost at most `m·B − ∑ W`. -/
theorem weights_cycles (sym : ∀ u w, adj u w → adj w u) (hk : ProperOn adj k) (hB : ∀ s, Free grp adj k s → ∑ g, W g (s g) ≤ B) :
    ∃ L : List (List (Arrow grp adj ⊕ G)), IsCover (src from') (tgt to') (fun g => (rise (W g)).toNat) L ∧
      totalCost (price (stepCost k)) L ≤ m * B - ∑ g, ∑ i, W g i := by
  obtain ⟨L, h, z, h1, h2, h3⟩ := strong (from' (grp := grp) (adj := adj)) to' (stepCost k) (fun g => (rise (W g)).toNat) (stepCost_nonneg hk)
  refine ⟨L, h1, ?_⟩
  rw [h3]
  simpa only [Int.toNat_of_nonneg (rise_nonneg _)] using weights_bound sym hk hB h2

/-- No order without an arrow: one group alone is an antichain, if the arrows of cost zero have no cycle. -/
theorem no_return {φ : G → ℝ} (hφ : ∀ e : Arrow grp adj, 0 < (stepCost k e : ℝ) + (φ (to' e) - φ (from' e))) (g : G) : ¬ZeroReach grp adj k g g := by
  have key : ∀ g g', ZeroReach grp adj k g g' → φ g < φ g' := by
    intro g g' h
    induction h with
    | single h => obtain ⟨e, h0, rfl, rfl⟩ := h; have := hφ e; rw [h0] at this; push_cast at this; linarith
    | tail _ h ih => obtain ⟨e, h0, rfl, rfl⟩ := h; have := hφ e; rw [h0] at this; push_cast at this; linarith
  exact fun h => lt_irrefl _ (key g g h)

end PrescribedCuts
