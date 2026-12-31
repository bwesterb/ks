import WindingNumber.Slots

/-! Section 4 without geometry: contract every group to a point, keep the steps between different groups. -/

open Classical TriangleRules
attribute [-instance] Sum.instBEq instDecidableEqSum instBEqProd instDecidableEqProd Subtype.instDecidableEq
set_option linter.unusedSectionVars false

namespace WindingNumber

variable {R H : Type} [Fintype R] {m : ℕ} [NeZero m] {A : SimpleGraph R} {grp : R → H} {k : R → ZMod m} {T : Finset (Finset R)}
  {Γ : Finset H} {φ : H → ℝ} {L : List (List (Slot Γ m))}

/-- The steps between slots of different groups. -/
abbrev Contact (A : SimpleGraph R) (grp : R → H) (k : R → ZMod m) (Γ : Finset H) : Type :=
  Arrow (fun a : Slot Γ m => a.1) (slotGraph A grp k Γ).Adj

/-- **What a group pays by itself**: its excess visits, and the price of the steps inside it. -/
noncomputable def own (grp : R → H) (k : R → ZMod m) (T : Finset (Finset R)) (L : List (List (Slot Γ m))) (g : {g // g ∈ Γ}) : ℤ :=
  ∑ i, ((ringVisits L (g, i) : ℤ) - slotWeight grp k T (g, i)) + ∑ i, ∑ j, (stepCount L (g, i) (g, j) : ℤ) * step id i j

/-- The steps that leave, and that enter, the group of the slot `a` there. -/
noncomputable def leave (L : List (List (Slot Γ m))) (a : Slot Γ m) : ℕ := ∑ b with a.1 ≠ b.1, stepCount L a b
noncomputable def enter (L : List (List (Slot Γ m))) (a : Slot Γ m) : ℕ := ∑ b with a.1 ≠ b.1, stepCount L b a

theorem sum_same (f : Slot Γ m → ℕ) (g : {g // g ∈ Γ}) : ∑ b with g = b.1, f b = ∑ j, f (g, j) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single g (fun b _ hb => by simp [hb.symm]) (by simp)]; simp

theorem out_split (L : List (List (Slot Γ m))) (g : {g // g ∈ Γ}) (i : ZMod m) :
    ringVisits L (g, i) = ∑ j, stepCount L (g, i) (g, j) + leave L (g, i) := by
  rw [← step_out, ← Finset.sum_filter_add_sum_filter_not _ (fun b : Slot Γ m => g = b.1), sum_same]; rfl

theorem in_split (L : List (List (Slot Γ m))) (g : {g // g ∈ Γ}) (i : ZMod m) :
    ringVisits L (g, i) = ∑ j, stepCount L (g, j) (g, i) + enter L (g, i) := by
  rw [← step_in, ← Finset.sum_filter_add_sum_filter_not _ (fun b : Slot Γ m => g = b.1), sum_same (fun b => stepCount L b (g, i))]; rfl

theorem inner_ne (hL : ∀ C ∈ L, IsRing (slotGraph A grp k Γ) C) {g : {g // g ∈ Γ}} {i j : ZMod m} (h : stepCount L (g, i) (g, j) ≠ 0) : i ≠ j := by
  rcases step_adj hL h with ⟨-, n⟩ | ⟨n, -⟩
  · exact n
  · exact absurd rfl n

/-- Sums over the contacts. -/
theorem sum_contact (q : Slot Γ m → Slot Γ m → ℤ) (hq : ∀ a b, ¬(slotGraph A grp k Γ).Adj a b → q a b = 0) :
    ∑ e : Contact A grp k Γ, q e.1.1 e.1.2 = ∑ a, ∑ b with a.1 ≠ b.1, q a b := by
  have h1 : ∑ e ∈ Finset.univ.filter fun e : Slot Γ m × Slot Γ m => (slotGraph A grp k Γ).Adj e.1 e.2 ∧ e.1.1 ≠ e.2.1, q e.1 e.2 =
      ∑ e : Contact A grp k Γ, q e.1.1 e.1.2 := by
    refine Finset.sum_subtype _ (fun e => ?_) (fun e : Slot Γ m × Slot Γ m => q e.1 e.2)
    simp
  rw [← h1, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases n : a.1 = b.1
  · simp [n]
  · by_cases c : (slotGraph A grp k Γ).Adj a b
    · simp [n, c]
    · simp [n, c, hq a b c]

/-- **Contraction**: the steps between different groups of a cover split into simple cycles of groups. -/
theorem contract (hL : ∀ C ∈ L, IsRing (slotGraph A grp k Γ) C) : ∃ M : List (List (Contact A grp k Γ)), (∀ l ∈ M, IsCycle from' to' l) ∧
    ∀ e, uses M e = stepCount L e.1.1 e.1.2 := by
  have z : ∀ a b, ¬(slotGraph A grp k Γ).Adj a b → (stepCount L a b : ℤ) = 0 := fun a b h => by
    by_contra n; exact h (step_adj hL (by exact_mod_cast n))
  have out : ∀ g, ∑ e : Contact A grp k Γ with from' e = g, (stepCount L e.1.1 e.1.2 : ℤ) = ∑ i, (leave L (g, i) : ℤ) := by
    intro g
    rw [Finset.sum_filter]
    refine (sum_contact (fun a b => if a.1 = g then (stepCount L a b : ℤ) else 0) fun a b h => by simp [z a b h]).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single g (fun b _ hb => by simp [hb]) (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold leave; simp
  have inn : ∀ g, ∑ e : Contact A grp k Γ with to' e = g, (stepCount L e.1.1 e.1.2 : ℤ) = ∑ i, (enter L (g, i) : ℤ) := by
    intro g
    rw [Finset.sum_filter]
    refine (sum_contact (fun a b => if b.1 = g then (stepCount L a b : ℤ) else 0) fun a b h => by simp [z a b h]).trans ?_
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single g (fun b _ hb => by simp [hb]) (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold enter; rw [Finset.sum_filter]; push_cast
    exact Finset.sum_congr rfl fun a _ => by simp [eq_comm]
  have bal : ∀ g, ∑ i, (enter L (g, i) : ℤ) = ∑ i, (leave L (g, i) : ℤ) := by
    intro g
    have h1 : ∑ i, (ringVisits L (g, i) : ℤ) = ∑ i, ∑ j, (stepCount L (g, i) (g, j) : ℤ) + ∑ i, (leave L (g, i) : ℤ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by exact_mod_cast out_split L g i
    have h2 : ∑ i, (ringVisits L (g, i) : ℤ) = ∑ i, ∑ j, (stepCount L (g, j) (g, i) : ℤ) + ∑ i, (enter L (g, i) : ℤ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by exact_mod_cast in_split L g i
    rw [Finset.sum_comm] at h2; linarith
  have circ : IsCirculation (from' (grp := fun a : Slot Γ m => a.1) (adj := (slotGraph A grp k Γ).Adj)) to' 0
      fun e => (stepCount L e.1.1 e.1.2 : ℤ) := ⟨fun e => by simp, fun g => by rw [out, inn, bal]⟩
  obtain ⟨M, h1, h2⟩ := decompose _ _ circ (Int.self_le_toNat _)
  exact ⟨M, h1, fun e => by exact_mod_cast (h2 e).symm⟩

/-- The visits of the contracted cycles at a group: the contacts that leave it. -/
theorem visits_contract (hL : ∀ C ∈ L, IsRing (slotGraph A grp k Γ) C) {M : List (List (Contact A grp k Γ))}
    (hM : ∀ e, uses M e = stepCount L e.1.1 e.1.2) (g : {g // g ∈ Γ}) : visits from' M g = ∑ i, leave L (g, i) := by
  have h1 := visits_uses (from' (grp := fun a : Slot Γ m => a.1) (adj := (slotGraph A grp k Γ).Adj)) M g
  simp only [hM] at h1
  have z : ∀ a b, ¬(slotGraph A grp k Γ).Adj a b → (stepCount L a b : ℤ) = 0 := fun a b h => by
    by_contra n; exact h (step_adj hL (by exact_mod_cast n))
  have : ∑ e : Contact A grp k Γ with from' e = g, (stepCount L e.1.1 e.1.2 : ℤ) = ∑ i, (leave L (g, i) : ℤ) := by
    rw [Finset.sum_filter]
    refine (sum_contact (fun a b => if a.1 = g then (stepCount L a b : ℤ) else 0) fun a b h => by simp [z a b h]).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single g (fun b _ hb => by simp [hb]) (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold leave; simp
  rw [this] at h1; exact_mod_cast h1

/-- **The budget**: price plus excess = the cost of the contracted cycles + what the groups pay themselves. -/
theorem budget (hC : Clock A grp k T Γ φ) (hL : ∀ C ∈ L, IsRing (slotGraph A grp k Γ) C) {M : List (List (Contact A grp k Γ))}
    (hM : ∀ e, uses M e = stepCount L e.1.1 e.1.2) :
    total (slotPrice φ) L + ∑ a, ((ringVisits L a : ℝ) - slotWeight grp k T a) =
      ((totalCost (stepCost Prod.snd) M + ∑ g, own grp k T L g : ℤ) : ℝ) := by
  have h1 : total (slotPrice φ) L = (total (step Prod.snd) L : ℤ) := by
    rw [total_congr hL fun a b h => (slot_step hC.toDial h).1, total_add, total_diff (fun a : Slot Γ m => φ a.1), add_zero, total_cast]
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
  have h3 : ∑ g, own grp k T L g = ∑ a, ((ringVisits L a : ℤ) - slotWeight grp k T a) +
      ∑ g, ∑ i, ∑ j, (stepCount L (g, i) (g, j) : ℤ) * step id i j := by
    unfold own; rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
  rw [h1, h2, h3]; push_cast; ring

/-- A contracted cycle costs at least one. -/
theorem contact_cost (hC : Clock A grp k T Γ φ) {l : List (Contact A grp k Γ)} (h : IsCycle from' to' l) :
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
      have p := (slot_step hC.toDial e.2.1).1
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
    exact (slot_step hC.toDial e.2.1).2.2.2.2 e.2.2
  rw [e] at this
  exact_mod_cast this

section own
variable (hL : RingCover (slotGraph A grp k Γ) (slotWeight grp k T) L)
include hL

theorem inner_nonneg (g : {g // g ∈ Γ}) (i j : ZMod m) : (0 : ℤ) ≤ (stepCount L (g, i) (g, j) : ℤ) * step id i j := by
  by_cases n : stepCount L (g, i) (g, j) = 0
  · simp [n]
  · have := val_pos (inner_ne hL.1 n)
    exact mul_nonneg (by positivity) (by unfold step; simp only [id]; linarith)

theorem own_nonneg (g : {g // g ∈ Γ}) : 0 ≤ own grp k T L g :=
  add_nonneg (Finset.sum_nonneg fun i _ => by have := hL.2 (g, i); omega)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => inner_nonneg hL g i j)

/-- **The old demand is at most the contacts plus what the group pays itself.** -/
theorem demand_le (g : {g // g ∈ Γ}) : (demand grp k T g : ℤ) ≤ ∑ i, (leave L (g, i) : ℤ) + own grp k T L g := by
  have bal : ∑ i, (enter L (g, i) : ℤ) = ∑ i, (leave L (g, i) : ℤ) := by
    have h1 : ∑ i, (ringVisits L (g, i) : ℤ) = ∑ i, ∑ j, (stepCount L (g, i) (g, j) : ℤ) + ∑ i, (leave L (g, i) : ℤ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by exact_mod_cast out_split L g i
    have h2 : ∑ i, (ringVisits L (g, i) : ℤ) = ∑ i, ∑ j, (stepCount L (g, j) (g, i) : ℤ) + ∑ i, (enter L (g, i) : ℤ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by exact_mod_cast in_split L g i
    rw [Finset.sum_comm] at h2; linarith
  have one : ∀ i : ZMod m, ((wt grp k T g (i + 1) - wt grp k T g i : ℕ) : ℤ) ≤ (enter L (g, i + 1) : ℤ) +
      ((ringVisits L (g, i) : ℤ) - slotWeight grp k T (g, i)) + ∑ j, (stepCount L (g, j) (g, i + 1) : ℤ) * step id j (i + 1) := by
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
      have b1 := inner_nonneg hL g i (i + 1)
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
    have a7 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => inner_nonneg hL g j (i + 1)
    unfold slotWeight at *
    simp only at a3 a4 ⊢
    zify at a1 a2 a3 a4 a5
    by_cases c : wt grp k T g i ≤ wt grp k T g (i + 1)
    · push_cast [Nat.cast_sub c]; linarith
    · rw [Nat.sub_eq_zero_of_le (not_le.1 c).le]
      have := Int.natCast_nonneg (enter L (g, i + 1))
      push_cast; linarith
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one i
  have r : ∀ f : ZMod m → ℤ, ∑ i, f (i + 1) = ∑ i, f i := fun f => Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) f
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, r (fun i => (enter L (g, i) : ℤ)),
    r (fun i => ∑ j, (stepCount L (g, j) (g, i) : ℤ) * step id j i), Finset.sum_comm (f := fun i j => (stepCount L (g, j) (g, i) : ℤ) * step id j i), bal] at s
  unfold demand own; push_cast at s ⊢; linarith

/-- If a group pays nothing itself, its weights change exactly at the contacts. -/
theorem own_zero {g : {g // g ∈ Γ}} (h : own grp k T L g = 0) (i : ZMod m) :
    (wt grp k T g i : ℤ) - wt grp k T g (i + 1) = leave L (g, i) - enter L (g, i + 1) := by
  have n1 : ∀ i ∈ Finset.univ, 0 ≤ (ringVisits L (g, i) : ℤ) - slotWeight grp k T (g, i) := fun i _ => by have := hL.2 (g, i); omega
  have n2 : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, (stepCount L (g, i) (g, j) : ℤ) * step id i j := fun i _ => Finset.sum_nonneg fun j _ => inner_nonneg hL g i j
  unfold own at h
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg n1) (Finset.sum_nonneg n2)).1 h
  have h1 := fun i => (Finset.sum_eq_zero_iff_of_nonneg n1).1 h1 i (Finset.mem_univ i)
  have h2 := fun i j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => inner_nonneg hL g i j).1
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
  unfold slotWeight at b1 b2
  simp only at b1 b2
  push_cast at b1 b2
  omega

end own

/-- A group moves if and only if its demand is positive. -/
theorem moving_iff (g : H) : Moving grp k T g ↔ demand grp k T g ≠ 0 := by
  constructor
  · rintro ⟨i, j, n⟩ h
    refine n ?_
    unfold demand at h
    have le : ∀ i : ZMod m, wt grp k T g (i + 1) ≤ wt grp k T g i := fun i =>
      Nat.sub_eq_zero_iff_le.1 ((Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i))
    have all : ∀ (i : ZMod m) (n : ℕ), wt grp k T g (i + n) ≤ wt grp k T g i := by
      intro i n
      induction n with
      | zero => simp
      | succ n ih => push_cast; rw [← add_assoc]; exact (le _).trans ih
    have e : ∀ i j : ZMod m, wt grp k T g j ≤ wt grp k T g i := fun i j => by
      have := all i (j - i).val
      rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
    exact le_antisymm (e j i) (e i j)
  · intro h
    by_contra c
    unfold Moving at c; push Not at c
    exact h (Finset.sum_eq_zero fun i _ => by rw [c (i + 1) i, Nat.sub_self])

/-- **Section 4 without geometry.**  If the budget `∑ (m - |t|) - m` is one and at least two groups move, one simple cycle of contacts between
groups with total price one does everything: at every group (visited or not) the weights satisfy
`w i - w (i+1) = (contacts of the cycle that leave at slot i) - (contacts that arrive at slot i+1)`. -/
theorem one_cycle (hC : Clock A grp k T Γ φ) (h1 : (m : ℤ) * T.card = m + ∑ t ∈ T, (t.card : ℤ) + 1)
    (two : ∃ g g', g ≠ g' ∧ Moving grp k T g ∧ Moving grp k T g') :
    ∃ l : List (Contact A grp k Γ), IsCycle from' to' l ∧ cost (stepCost Prod.snd) l = 1 ∧
      (l.map fun e => slotPrice φ e.1.1 e.1.2).sum = 1 ∧ 
      ∀ (g : {g // g ∈ Γ}) (i : ZMod m), (wt grp k T g i : ℤ) - wt grp k T g (i + 1) =
        ((l.map fun e => e.1.1).count (g, i) : ℤ) - (l.map fun e => e.1.2).count (g, i + 1) := by
  obtain ⟨L, hL, -, hb⟩ := slot_cover hC
  obtain ⟨M, m1, m2⟩ := contract hL.1
  rw [budget hC hL.1 m2] at hb
  have hb : totalCost (stepCost Prod.snd) M + ∑ g, own grp k T L g ≤ 1 := by
    have : totalCost (stepCost Prod.snd) M + ∑ g, own grp k T L g + m + ∑ t ∈ T, (t.card : ℤ) ≤ m * T.card := by exact_mod_cast hb
    linarith
  have on := fun g => own_nonneg hL g
  have len : (M.length : ℤ) ≤ totalCost (stepCost Prod.snd) M := by
    have := List.sum_le_sum (l := M) (f := fun _ => (1 : ℤ)) (g := cost (stepCost Prod.snd)) fun l hl => (contact_cost hC (m1 l hl)).2
    simpa [totalCost] using this
  have inΓ : ∀ g, Moving grp k T g → g ∈ Γ := by
    rintro g ⟨i, j, n⟩
    by_contra c
    have : ∀ i, wt grp k T g i = 0 := fun i => Finset.sum_eq_zero fun u hu => by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht hut => c ?_)
      rw [← (Finset.mem_filter.1 hu).2.1]; exact hC.mem_base t ht u hut
    exact n (by rw [this, this])
  obtain ⟨g, g', ne, mg, mg'⟩ := two
  obtain ⟨l, rfl⟩ : ∃ l, M = [l] := by
    rcases M with _ | ⟨l, _ | ⟨l', M⟩⟩
    · exfalso
      have d : ∀ (g) (hg : g ∈ Γ), Moving grp k T g → 1 ≤ own grp k T L ⟨g, hg⟩ := fun g hg h => by
        have h2 := demand_le hL ⟨g, hg⟩
        have h3 := visits_contract hL.1 m2 ⟨g, hg⟩
        have h4 := (moving_iff g).1 h
        have h5 : ∑ i, (leave L (⟨g, hg⟩, i) : ℤ) = 0 := by exact_mod_cast h3.symm
        rw [h5] at h2
        simp only at h2; omega
      have s : own grp k T L ⟨g, inΓ g mg⟩ + own grp k T L ⟨g', inΓ g' mg'⟩ ≤ ∑ g, own grp k T L g := by
        rw [← Finset.sum_pair (f := own grp k T L) (fun h => ne (congrArg Subtype.val h))]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ => on g
      have := d g (inΓ g mg) mg; have := d g' (inΓ g' mg') mg'
      simp only [List.length_nil] at len
      push_cast at len; linarith
    · exact ⟨l, rfl⟩
    · exfalso
      have := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) => on g
      simp only [List.length_cons] at len; push_cast at len; linarith
  have c1 := contact_cost hC (m1 l List.mem_cons_self)
  have so := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) => on g
  have ce : totalCost (stepCost Prod.snd) [l] = cost (stepCost Prod.snd) l := by simp [totalCost]
  rw [ce] at hb
  have ceq : cost (stepCost Prod.snd) l = 1 := by linarith [c1.2]
  have zero : ∀ g, own grp k T L g = 0 := fun g =>
    (Finset.sum_eq_zero_iff_of_nonneg fun g _ => on g).1 (le_antisymm (by linarith) so) g (Finset.mem_univ g)
  refine ⟨l, m1 l List.mem_cons_self, ceq, by rw [c1.1, ceq]; simp, fun g i => ?_⟩
  rw [own_zero hL (zero g) i]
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

end WindingNumber
