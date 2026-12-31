import PrescribedCuts.Statement
import WindingNumber.Compare

/-! Section 2 and 3 without geometry: covers of the slots for **any** weights `r`.  Adapted from `WindingNumber/Slots.lean` and `WindingNumber/Contract.lean` (051n), where the weights are
`1 + w` for a list without a colouring; here `r` is any function and the bound `N` on independent sets of slots is the only thing used. -/

open Classical TriangleRules WindingNumber
attribute [-instance] Sum.instBEq instDecidableEqSum instBEqProd instDecidableEqProd Subtype.instDecidableEq
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {R H : Type} [Fintype R] {m : ℕ} [NeZero m] {A : SimpleGraph R} {grp : R → H} {k : R → ZMod m} {T : Finset (Finset R)}
  {Γ : Finset H} {φ : H → ℝ} {L : List (List (Slot Γ m))} {r : Slot Γ m → ℕ} {N : ℕ}

/-- **Section 2 for any weights.**  If every independent set of slots weighs at most `N`, the slots are covered to their weights `r` by simple rings with total winding at most `N`, and price plus
excess visits is at most `m N − ∑ r`. -/
theorem cover_of_bound (hC : Dial A grp k T Γ φ) (hN : ∀ S : Finset (Slot Γ m), (slotGraph A grp k Γ).IsIndepSet S → ∑ a ∈ S, r a ≤ N) :
    ∃ L : List (List (Slot Γ m)), RingCover (slotGraph A grp k Γ) r L ∧ (L.map (winding (slotAngle φ))).sum ≤ N ∧
      total (slotPrice φ) L + ∑ a, ((ringVisits L a : ℝ) - r a) ≤ m * N - ∑ a, (r a : ℝ) := by
  have hα : ∀ a b, (slotGraph A grp k Γ).Adj a b → turnFrac (slotAngle φ) a b ≠ 0 := fun a b h => (slot_step hC h).2.2.2.1
  obtain ⟨L, h, s, h1, -, h2, h3⟩ := gallai_dual (r := r)
    (fun u w _ => crossing_nonneg (fun a => Int.fract (slotAngle φ a)) u w) (fract_cost hα) fun a _ => slot_neighbour hC a
  have h4 := hN (Finset.univ.filter fun a => 0 < s a) (by simpa using h2)
  have w1 : (L.map (winding (slotAngle φ))).sum ≤ N := by
    change total (turnFrac (slotAngle φ)) L ≤ _
    rw [total_winding, h3]; exact_mod_cast h4
  refine ⟨L, h1, w1, ?_⟩
  have e := slot_price_winding φ L
  have := mul_le_mul_of_nonneg_left w1 (Nat.cast_nonneg (α := ℝ) m)
  rw [Finset.sum_sub_distrib]; linarith

/-- **What a group pays by itself**: its excess visits, and the price of the steps inside it. -/
noncomputable def pays (r : Slot Γ m → ℕ) (L : List (List (Slot Γ m))) (g : {g // g ∈ Γ}) : ℤ :=
  ∑ i, ((ringVisits L (g, i) : ℤ) - r (g, i)) + ∑ i, ∑ j, (stepCount L (g, i) (g, j) : ℤ) * step id i j

/-- **The budget**: price plus excess = the cost of the contracted cycles + what the groups pay themselves. -/
theorem budget_split (hC : Dial A grp k T Γ φ) (hL : ∀ C ∈ L, IsRing (slotGraph A grp k Γ) C) {M : List (List (Contact A grp k Γ))}
    (hM : ∀ e, uses M e = stepCount L e.1.1 e.1.2) :
    total (slotPrice φ) L + ∑ a, ((ringVisits L a : ℝ) - r a) =
      ((totalCost (stepCost Prod.snd) M + ∑ g, pays r L g : ℤ) : ℝ) := by
  have h1 : total (slotPrice φ) L = (total (step Prod.snd) L : ℤ) := by
    rw [total_congr hL fun a b h => (slot_step hC h).1, total_add, total_diff (fun a : Slot Γ m => φ a.1), add_zero, total_cast]
  have z : ∀ a b, ¬(slotGraph A grp k Γ).Adj a b → (stepCount L a b : ℤ) = 0 := fun a b h => by
    by_contra n; exact h (step_adj hL (by exact_mod_cast n))
  have h2 : total (step Prod.snd) L = totalCost (stepCost Prod.snd) M + ∑ g, ∑ i, ∑ j, (stepCount L (g, i) (g, j) : ℤ) * step id i j := by
    have e1 : totalCost (stepCost Prod.snd) M = ∑ a, ∑ b with a.1 ≠ b.1, (stepCount L a b : ℤ) * step Prod.snd a b := by
      rw [← sum_contact (A := A) (grp := grp) (k := k) (fun a b => (stepCount L a b : ℤ) * step Prod.snd a b) fun a b h => by rw [z a b h, zero_mul]]
      refine (sum_uses (stepCost Prod.snd) M).symm.trans (Finset.sum_congr rfl fun e _ => ?_)
      rw [hM e]; rfl
    have e2 := total_steps (step Prod.snd) L
    rw [e2, e1, ← Fintype.sum_prod_type (f := fun a : Slot Γ m => ∑ j, (stepCount L (a.1, a.2) (a.1, j) : ℤ) * step id a.2 j), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Slot Γ m => a.1 ≠ b.1)]
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a.1 (fun b _ hb => by simp [hb.symm]) (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [step]
  have h3 : ∑ g, pays r L g = ∑ a, ((ringVisits L a : ℤ) - r a) +
      ∑ g, ∑ i, ∑ j, (stepCount L (g, i) (g, j) : ℤ) * step id i j := by
    unfold pays; rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
  rw [h1, h2, h3]; push_cast; ring

/-- A contracted cycle costs at least one. -/
theorem contact_price (hC : Dial A grp k T Γ φ) {l : List (Contact A grp k Γ)} (h : IsCycle from' to' l) :
    (l.map fun e => slotPrice φ e.1.1 e.1.2).sum = (cost (stepCost Prod.snd) l : ℤ) ∧ 1 ≤ cost (stepCost Prod.snd) l := by
  obtain ⟨h1, -, g, h3⟩ := h
  have tele : ∀ {l : List (Contact A grp k Γ)} {u v}, IsWalk from' to' u l v →
      (l.map fun e => slotPrice φ e.1.1 e.1.2).sum = (cost (stepCost Prod.snd) l : ℤ) + (φ v - φ u) := by
    intro l
    induction l with
    | nil => intro u v h; rw [show u = v from h]; simp [cost]
    | cons e l ih =>
      intro u v h
      have := ih h.2
      have p := (slot_step hC e.2.1).1
      have h1 : e.1.1.1 = u := h.1
      unfold cost at this ⊢
      rw [List.map_cons, List.sum_cons, this, p, List.map_cons, List.sum_cons, h1]
      unfold to' stepCost; push_cast; ring
  have e := tele h3
  rw [sub_self, add_zero] at e
  refine ⟨e, ?_⟩
  have : 0 < (l.map fun e => slotPrice φ e.1.1 e.1.2).sum := by
    refine List.sum_pos _ (fun r hr => ?_) (by simpa using h1)
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hr
    exact (slot_step hC e.2.1).2.2.2.2 e.2.2
  rw [e] at this
  exact_mod_cast this

section own
variable (hL : RingCover (slotGraph A grp k Γ) (r) L)
include hL

theorem inside_nonneg (g : {g // g ∈ Γ}) (i j : ZMod m) : (0 : ℤ) ≤ (stepCount L (g, i) (g, j) : ℤ) * step id i j := by
  by_cases n : stepCount L (g, i) (g, j) = 0
  · simp [n]
  · have := val_pos (inner_ne hL.1 n)
    exact mul_nonneg (by positivity) (by unfold step; simp only [id]; linarith)

theorem pays_nonneg (g : {g // g ∈ Γ}) : 0 ≤ pays r L g :=
  add_nonneg (Finset.sum_nonneg fun i _ => by have := hL.2 (g, i); omega)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => inside_nonneg hL g i j)

/-- **The old demand is at most the contacts plus what the group pays itself.** -/
theorem jumps_le (g : {g // g ∈ Γ}) : ((∑ i, (r (g, i + 1) - r (g, i)) : ℕ) : ℤ) ≤ ∑ i, (leave L (g, i) : ℤ) + pays r L g := by
  have bal : ∑ i, (enter L (g, i) : ℤ) = ∑ i, (leave L (g, i) : ℤ) := by
    have h1 : ∑ i, (ringVisits L (g, i) : ℤ) = ∑ i, ∑ j, (stepCount L (g, i) (g, j) : ℤ) + ∑ i, (leave L (g, i) : ℤ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by exact_mod_cast out_split L g i
    have h2 : ∑ i, (ringVisits L (g, i) : ℤ) = ∑ i, ∑ j, (stepCount L (g, j) (g, i) : ℤ) + ∑ i, (enter L (g, i) : ℤ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by exact_mod_cast in_split L g i
    rw [Finset.sum_comm] at h2; linarith
  have one : ∀ i : ZMod m, ((r (g, i + 1) - r (g, i) : ℕ) : ℤ) ≤ (enter L (g, i + 1) : ℤ) +
      ((ringVisits L (g, i) : ℤ) - r (g, i)) + ∑ j, (stepCount L (g, j) (g, i + 1) : ℤ) * step id j (i + 1) := by
    intro i
    have a1 := in_split L g (i + 1)
    have a2 := out_split L g i
    have a3 := hL.2 (g, i + 1)
    have a4 := hL.2 (g, i)
    have a5 : stepCount L (g, i) (g, i + 1) ≤ ∑ j, stepCount L (g, i) (g, j) :=
      Finset.single_le_sum (f := fun j => stepCount L (g, i) (g, j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have a6 : (∑ j, (stepCount L (g, j) (g, i + 1) : ℤ)) ≤ stepCount L (g, i) (g, i + 1) +
        ∑ j, (stepCount L (g, j) (g, i + 1) : ℤ) * step id j (i + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase Finset.univ (fun j => _ * step id j (i + 1)) (Finset.mem_univ i)]
      have b1 := inside_nonneg hL g i (i + 1)
      have b2 : ∑ j ∈ Finset.univ.erase i, (stepCount L (g, j) (g, i + 1) : ℤ) ≤
          ∑ j ∈ Finset.univ.erase i, (stepCount L (g, j) (g, i + 1) : ℤ) * step id j (i + 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        by_cases n : stepCount L (g, j) (g, i + 1) = 0
        · simp [n]
        · have v := val_pos (inner_ne hL.1 n)
          have v2 : (i + 1 - j).val ≠ 1 := by
            intro h
            have : i + 1 - j = 1 := by
              rw [← ZMod.natCast_zmod_val (i + 1 - j), h, Nat.cast_one]
            exact (Finset.mem_erase.1 hj).1 (by linear_combination -this)
          have : 1 ≤ step id j (i + 1) := by unfold step; simp only [id]; omega
          exact le_mul_of_one_le_right (by positivity) this
      linarith
    have a7 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => inside_nonneg hL g j (i + 1)
    zify at a1 a2 a3 a4 a5
    by_cases c : r (g, i) ≤ r (g, i + 1)
    · push_cast [Nat.cast_sub c]; linarith
    · rw [Nat.sub_eq_zero_of_le (not_le.1 c).le]
      have := Int.natCast_nonneg (enter L (g, i + 1))
      push_cast; linarith
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one i
  have r : ∀ f : ZMod m → ℤ, ∑ i, f (i + 1) = ∑ i, f i := fun f => Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) f
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, r (fun i => (enter L (g, i) : ℤ)),
    r (fun i => ∑ j, (stepCount L (g, j) (g, i) : ℤ) * step id j i), Finset.sum_comm (f := fun i j => (stepCount L (g, j) (g, i) : ℤ) * step id j i), bal] at s
  unfold pays; push_cast at s ⊢; linarith

/-- If a group pays nothing itself, its weights change exactly at the contacts. -/
theorem pays_zero {g : {g // g ∈ Γ}} (h : pays r L g = 0) (i : ZMod m) :
    (r (g, i) : ℤ) - r (g, i + 1) = leave L (g, i) - enter L (g, i + 1) := by
  have n1 : ∀ i ∈ Finset.univ, 0 ≤ (ringVisits L (g, i) : ℤ) - r (g, i) := fun i _ => by have := hL.2 (g, i); omega
  have n2 : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, (stepCount L (g, i) (g, j) : ℤ) * step id i j := fun i _ => Finset.sum_nonneg fun j _ => inside_nonneg hL g i j
  unfold pays at h
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg n1) (Finset.sum_nonneg n2)).1 h
  have h1 := fun i => (Finset.sum_eq_zero_iff_of_nonneg n1).1 h1 i (Finset.mem_univ i)
  have h2 := fun i j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => inside_nonneg hL g i j).1
    ((Finset.sum_eq_zero_iff_of_nonneg n2).1 h2 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have only : ∀ i j, j ≠ i + 1 → stepCount L (g, i) (g, j) = 0 := by
    intro i j n
    rcases mul_eq_zero.1 (h2 i j) with h | h
    · exact_mod_cast h
    · refine absurd ?_ n
      unfold step at h
      have : (j - i).val = 1 := by simp only [id] at h; omega
      have : j - i = 1 := by rw [← ZMod.natCast_zmod_val (j - i), this, Nat.cast_one]
      linear_combination this
  have a1 := in_split L g (i + 1)
  have a2 := out_split L g i
  rw [Finset.sum_eq_single i (fun j _ hj => only j (i + 1) fun e => hj (add_right_cancel e).symm) (by simp)] at a1
  rw [Finset.sum_eq_single (i + 1) (fun j _ hj => only i j hj) (by simp)] at a2
  have b1 := h1 i; have b2 := h1 (i + 1)
  omega

end own

/-- What it means that a group pays nothing: no excess visit, and every step inside goes to the next slot. -/
theorem pays_zero_steps (hL : RingCover (slotGraph A grp k Γ) r L) {g : {g // g ∈ Γ}} (h : pays r L g = 0) :
    (∀ i, ringVisits L (g, i) = r (g, i)) ∧ ∀ i j, stepCount L (g, i) (g, j) ≠ 0 → j = i + 1 := by
  have n1 : ∀ i ∈ Finset.univ, 0 ≤ (ringVisits L (g, i) : ℤ) - r (g, i) := fun i _ => by have := hL.2 (g, i); omega
  have n2 : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, (stepCount L (g, i) (g, j) : ℤ) * step id i j := fun i _ => Finset.sum_nonneg fun j _ => inside_nonneg hL g i j
  unfold pays at h
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg n1) (Finset.sum_nonneg n2)).1 h
  refine ⟨fun i => by have := (Finset.sum_eq_zero_iff_of_nonneg n1).1 h1 i (Finset.mem_univ i); omega, fun i j n => ?_⟩
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => inside_nonneg hL g i j).1
    ((Finset.sum_eq_zero_iff_of_nonneg n2).1 h2 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have h := (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast n)
  unfold step at h
  have : (j - i).val = 1 := by simp only [id] at h; omega
  have : j - i = 1 := by rw [← ZMod.natCast_zmod_val (j - i), this, Nat.cast_one]
  linear_combination this

/-- **Section 3 without geometry, for every cover of budget one.**  `L` covers the slots to their weights `r`, price plus excess visits is at most one, and at least two groups have weights that are
not constant.  Then the steps of `L` between different groups form one simple cycle of groups, of price one; there is no excess visit; all steps inside a group go to the next slot; and at every
group `r i − r (i+1) = (contacts of the cycle that leave at slot i) − (contacts that arrive at slot i+1)`. -/
theorem single_cycle (hC : Dial A grp k T Γ φ) (hL : RingCover (slotGraph A grp k Γ) r L)
    (hb : total (slotPrice φ) L + ∑ a, ((ringVisits L a : ℝ) - r a) ≤ 1)
    (two : ∃ g g' : {g // g ∈ Γ}, g ≠ g' ∧ (∑ i, (r (g, i + 1) - r (g, i))) ≠ 0 ∧ (∑ i, (r (g', i + 1) - r (g', i))) ≠ 0) :
    ∃ l : List (Contact A grp k Γ), IsCycle from' to' l ∧ cost (stepCost Prod.snd) l = 1 ∧ (∀ e, stepCount L e.1.1 e.1.2 = uses [l] e) ∧
      (∀ a, ringVisits L a = r a) ∧ (∀ g i j, stepCount L (g, i) (g, j) ≠ 0 → j = i + 1) ∧
      ∀ (g : {g // g ∈ Γ}) (i : ZMod m), (r (g, i) : ℤ) - r (g, i + 1) =
        ((l.map fun e => e.1.1).count (g, i) : ℤ) - (l.map fun e => e.1.2).count (g, i + 1) := by
  obtain ⟨M, m1, m2⟩ := contract hL.1
  rw [budget_split hC hL.1 m2] at hb
  have hb : totalCost (stepCost Prod.snd) M + ∑ g, pays r L g ≤ 1 := by exact_mod_cast hb
  have on := fun g => pays_nonneg hL g
  have len : (M.length : ℤ) ≤ totalCost (stepCost Prod.snd) M := by
    have := List.sum_le_sum (l := M) (f := fun _ => (1 : ℤ)) (g := cost (stepCost Prod.snd)) fun l hl => (contact_price hC (m1 l hl)).2
    simpa [totalCost] using this
  obtain ⟨g, g', ne, mg, mg'⟩ := two
  obtain ⟨l, rfl⟩ : ∃ l, M = [l] := by
    rcases M with _ | ⟨l, _ | ⟨l', M⟩⟩
    · exfalso
      have d : ∀ g : {g // g ∈ Γ}, (∑ i, (r (g, i + 1) - r (g, i))) ≠ 0 → 1 ≤ pays r L g := fun g h4 => by
        have h2 := jumps_le hL g
        have h3 := visits_contract hL.1 m2 g
        have h5 : ∑ i, (leave L (g, i) : ℤ) = 0 := by exact_mod_cast h3.symm
        rw [h5] at h2
        omega
      have s : pays r L g + pays r L g' ≤ ∑ g, pays r L g := by
        rw [← Finset.sum_pair (f := pays r L) ne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ => on g
      have := d g mg; have := d g' mg'
      simp only [List.length_nil] at len
      push_cast at len; linarith
    · exact ⟨l, rfl⟩
    · exfalso
      have := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) => on g
      simp only [List.length_cons] at len; push_cast at len; linarith
  have c1 := contact_price hC (m1 l List.mem_cons_self)
  have so := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) => on g
  have ce : totalCost (stepCost Prod.snd) [l] = cost (stepCost Prod.snd) l := by simp [totalCost]
  rw [ce] at hb
  have ceq : cost (stepCost Prod.snd) l = 1 := by linarith [c1.2]
  have zero : ∀ g, pays r L g = 0 := fun g =>
    (Finset.sum_eq_zero_iff_of_nonneg fun g _ => on g).1 (le_antisymm (by linarith) so) g (Finset.mem_univ g)
  refine ⟨l, m1 l List.mem_cons_self, ceq, fun e => (m2 e).symm, fun a => (pays_zero_steps hL (zero a.1)).1 a.2,
    fun g => (pays_zero_steps hL (zero g)).2, fun g i => ?_⟩
  rw [pays_zero hL (zero g) i]
  have us : ∀ e : Contact A grp k Γ, (uses [l] e : ℤ) = stepCount L e.1.1 e.1.2 := fun e => by rw [m2 e]
  have z : ∀ a b, ¬(slotGraph A grp k Γ).Adj a b → (stepCount L a b : ℤ) = 0 := fun a b h => by
    by_contra n; exact h (step_adj hL.1 (by exact_mod_cast n))
  have cnt : ∀ (r : Contact A grp k Γ → Slot Γ m) (a), (((l.map r).count a : ℕ) : ℤ) = ∑ e with r e = a, (stepCount L e.1.1 e.1.2 : ℤ) := fun r a => by
    have := visits_uses r [l] a
    have e : visits r [l] a = (l.map r).count a := by simp [visits]
    rw [e] at this; rw [this]
    exact Finset.sum_congr rfl fun e _ => us e
  congr 1
  · rw [cnt (fun e => e.1.1), Finset.sum_filter]
    symm
    refine (sum_contact (fun a b => if a = (g, i) then (stepCount L a b : ℤ) else 0) fun a b h => by simp [z a b h]).trans ?_
    rw [Finset.sum_eq_single (g, i) (fun b _ hb => by simp [hb]) (by simp)]
    unfold leave; simp
  · rw [cnt (fun e => e.1.2), Finset.sum_filter]
    symm
    refine (sum_contact (fun a b => if b = (g, i + 1) then (stepCount L a b : ℤ) else 0) fun a b h => by simp [z a b h]).trans ?_
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_eq_single (g, i + 1) (fun b _ hb => by simp [hb]) (by simp)]
    unfold enter; rw [Finset.sum_filter]; push_cast
    exact Finset.sum_congr rfl fun a _ => by simp [eq_comm]

/-- **The cycle in terms of rays**: arrows between groups in place of contacts between slots.  If `e` arrives at a group and `e'` leaves it, then
`r i − r (i+1) = [i = slot from which e' leaves] − [i + 1 = slot in which e arrives]`; a group that the cycle does not visit has constant weights. -/
theorem single_cycle_rays (hC : Dial A grp k T Γ φ) (hL : RingCover (slotGraph A grp k Γ) r L)
    (hb : total (slotPrice φ) L + ∑ a, ((ringVisits L a : ℝ) - r a) ≤ 1)
    (two : ∃ g g' : {g // g ∈ Γ}, g ≠ g' ∧ (∑ i, (r (g, i + 1) - r (g, i))) ≠ 0 ∧ (∑ i, (r (g', i + 1) - r (g', i))) ≠ 0) :
    ∃ l : List (Arrow grp A.Adj), IsCycle from' to' l ∧ cost (stepCost k) l = 1 ∧ (∀ a, ringVisits L a = r a) ∧ (∀ g i j, stepCount L (g, i) (g, j) ≠ 0 → j = i + 1) ∧
      (∀ g : {g // g ∈ Γ}, (g : H) ∉ l.map from' → ∀ i, r (g, i + 1) = r (g, i)) ∧
      ∀ e ∈ l, ∀ e' ∈ l, ∀ g : {g // g ∈ Γ}, to' e = g → from' e' = g → ∀ i, (r (g, i) : ℤ) - r (g, i + 1) =
        (if k e'.1.1 = i then 1 else 0) - if k e.1.2 = i + 1 then 1 else 0 := by
  obtain ⟨l, h2, h3, -, h5, h6, h4⟩ := single_cycle hC hL hb two
  refine ⟨l.map rayOf, rayOf_cycle h2, ?_, h5, h6, fun g hg i => ?_, fun e he e' he' g q q' i => ?_⟩
  · rw [← h3]; unfold cost; rw [List.map_map]; exact congrArg _ (List.map_congr_left fun e _ => rayOf_cost e)
  · have c : g ∉ l.map from' := fun hm => by
      obtain ⟨e, he, q⟩ := List.mem_map.1 hm
      exact hg (List.mem_map.2 ⟨rayOf e, List.mem_map_of_mem he, (rayOf_spec e).1.1.trans (congrArg Subtype.val q)⟩)
    have c' : g ∉ l.map to' := by
      obtain ⟨-, -, u, hw⟩ := h2; rwa [(closed_perm hw).mem_iff]
    have := h4 g i
    rw [count_none (fun e : Contact A grp k Γ => e.1.1) c, count_none (fun e : Contact A grp k Γ => e.1.2) c'] at this
    omega
  · obtain ⟨e, h0, rfl⟩ := List.mem_map.1 he
    obtain ⟨e', h0', rfl⟩ := List.mem_map.1 he'
    obtain ⟨-, r1, r2⟩ := rayOf_spec e
    obtain ⟨⟨r3, r4⟩, -⟩ := rayOf_spec e'
    have q1 : e.1.2.1 = g := Subtype.ext (r1.symm.trans q)
    have q2 : e'.1.1.1 = g := Subtype.ext (r3.symm.trans q')
    have := h4 g i
    rw [← q1, count_slot (fun e : Contact A grp k Γ => e.1.2) (nodup_enter h2) h0 (i + 1)] at this
    rw [q1, ← q2, count_slot (fun e : Contact A grp k Γ => e.1.1) h2.2.1 h0' i] at this
    rw [q2] at this
    rw [r2, r4, this]
    push_cast; rfl

end PrescribedCuts
