import PrescribedCuts.Forced

/-! Section 3: with the budget one all groups with `c(G) > 0` lie on one simple directed cycle. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches WindingNumber
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E} {P₀ P₁ : Set V} {u w h v y : V}

/-- The price of an arrow between two groups. -/
theorem block_price (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (e : Arrow (block x p) (ActiveOrth x p)) :
    edgePrice p a b (x e.1.1) (x e.1.2) = stepCost (colour x p a b) e + (blockPhase x p a b (to' e) - blockPhase x p a b (from' e)) ∧
      0 < edgePrice p a b (x e.1.1) (x e.1.2) := by
  obtain ⟨⟨u, w⟩, ⟨hu, hw, o⟩, n⟩ := e
  have k := edgePrice_eq hp X hu.1 hw.1 o
  refine ⟨?_, k.2.1⟩
  simp only [from', to']
  rw [blockPhase_eq hx hp X hu.2, blockPhase_eq hx hp X hw.2, k.1]
  unfold stepCost step colour; push_cast; ring

theorem block_cycle_price (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) {l : List (Arrow (block x p) (ActiveOrth x p))} (hl : IsCycle from' to' l) :
    (l.map fun e => edgePrice p a b (x e.1.1) (x e.1.2)).sum = (cost (stepCost (colour x p a b)) l : ℝ) := by
  obtain ⟨-, -, u, h3⟩ := hl
  have k := walk_sum' (blockPhase x p a b) h3
  rw [sub_self] at k
  rw [← add_zero ((cost _ l : ℤ) : ℝ), ← k]
  unfold cost
  clear k h3
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, ih, (block_price hx hp X e).1]; push_cast; ring

theorem jumps_eq (g : {g // g ∈ blocks x p}) :
    ((∑ i, (cutWeight x T p a b P₀ P₁ (g, i + 1) - cutWeight x T p a b P₀ P₁ (g, i)) : ℕ) : ℤ) = rise (net x T p a b P₀ P₁ g) := by
  unfold rise
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := cutWeight_eq (x := x) (T := T) (p := p) (a := a) (b := b) (P₀ := P₀) (P₁ := P₁) (g, i)
  have h2 := cutWeight_eq (x := x) (T := T) (p := p) (a := a) (b := b) (P₀ := P₀) (P₁ := P₁) (g, i + 1)
  simp only at h1 h2
  omega

theorem rise_const {w : ZMod 4 → ℤ} (h : ∀ i, w (i + 1) = w i) : rise w = 0 := by unfold rise; simp [h]

/-- **Section 3, one cycle.**  `L` is any cover of the slots as in (1) of section 2, with the budget one, and there are at least two groups with `c(G) > 0`.  Then `L` has no excess visit, all its
steps inside a group are forward quarter turns, and its steps between groups form one simple directed cycle `l` of right angles between active rays of different groups:
* it visits every group with `c(G) > 0`;
* if `e` arrives at a group and `e'` leaves it: either `c(G) > 0`, and `w` is constant plus one on the run from the slot where `e` arrives to the slot from which `e'` leaves; or `w` is constant,
  `e'` leaves one quarter turn before the slot where `e` arrives, and the group comes from two perpendicular horizontals;
* the turns exceed 90 degrees by 90 degrees in all; every turn `θ` lies strictly between 90 and 180 degrees, and `sin(θ − 90°) = ρρ'` for the two rays of the step. -/
theorem one_ring (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (X : Axes p a b) {L : List (List (Slot (blocks x p) 4))}
    (hL : RingCover (cutGraph x p a b) (cutWeight x T p a b P₀ P₁) L)
    (hb : ∑ s, ((ringVisits L s : ℝ) - cutWeight x T p a b P₀ P₁ s) + total (slotPrice (blockPhase x p a b)) L ≤ 1)
    (two : ∃ g g', g ≠ g' ∧ 0 < rise (net x T p a b P₀ P₁ g) ∧ 0 < rise (net x T p a b P₀ P₁ g')) :
    (∀ s, ringVisits L s = cutWeight x T p a b P₀ P₁ s) ∧ (∀ g i j, stepCount L (g, i) (g, j) ≠ 0 → j = i + 1) ∧
    ∃ l : List (Arrow (block x p) (ActiveOrth x p)), IsCycle from' to' l ∧ (∀ g, 0 < rise (net x T p a b P₀ P₁ g) → g ∈ l.map from') ∧
      (∀ e ∈ l, ∀ e' ∈ l, to' e = from' e' →
        (0 < rise (net x T p a b P₀ P₁ (to' e)) ∧ Run (net x T p a b P₀ P₁ (to' e)) (colour x p a b e.1.2) (colour x p a b e'.1.1)) ∨
        ((∀ i j, net x T p a b P₀ P₁ (to' e) i = net x T p a b P₀ P₁ (to' e) j) ∧ colour x p a b e'.1.1 = colour x p a b e.1.2 - 1 ∧
          ∃ h h', Horizontal x p h ∧ Horizontal x p h' ∧ Orth x h h' ∧ Orth x h e.1.2 ∧ Orth x h' e'.1.1)) ∧
      (l.map fun e => turn p a b (x e.1.1) (x e.1.2) - Real.pi / 2).sum = Real.pi / 2 ∧
      ∀ e ∈ l, Real.pi / 2 < turn p a b (x e.1.1) (x e.1.2) ∧ turn p a b (x e.1.1) (x e.1.2) < Real.pi ∧
        Real.sin (turn p a b (x e.1.1) (x e.1.2) - Real.pi / 2) = slope p a b (x e.1.1) * slope p a b (x e.1.2) := by
  have pp := Real.pi_pos
  have out : ∀ g, 0 < rise (net x T p a b P₀ P₁ g) → g ∈ blocks x p := fun g hg => by
    by_contra c
    have z : ∀ i, net x T p a b P₀ P₁ g i = 0 := fun i => by unfold net; rw [occurs_outside hx hT c, mark_outside c]; simp
    rw [rise_const fun i => by rw [z, z]] at hg; exact lt_irrefl _ hg
  obtain ⟨g1, g2, ne, r1, r2⟩ := two
  have ent : ∃ l : List (Arrow (block x p) (ActiveOrth x p)), IsCycle from' to' l ∧ cost (stepCost (colour x p a b)) l = 1 ∧ (∀ s, ringVisits L s = cutWeight x T p a b P₀ P₁ s) ∧
      (∀ g i j, stepCount L (g, i) (g, j) ≠ 0 → j = i + 1) ∧
      (∀ g : {g // g ∈ blocks x p}, (g : Set V) ∉ l.map from' → ∀ i, cutWeight x T p a b P₀ P₁ (g, i + 1) = cutWeight x T p a b P₀ P₁ (g, i)) ∧
      ∀ e ∈ l, ∀ e' ∈ l, ∀ g : {g // g ∈ blocks x p}, to' e = g → from' e' = g → ∀ i, (cutWeight x T p a b P₀ P₁ (g, i) : ℤ) - cutWeight x T p a b P₀ P₁ (g, i + 1) =
        (if colour x p a b e'.1.1 = i then 1 else 0) - if colour x p a b e.1.2 = i + 1 then 1 else 0 :=
    single_cycle_rays (dial hx hT hp X) hL (by rw [add_comm]; exact hb) ⟨⟨g1, out g1 r1⟩, ⟨g2, out g2 r2⟩, fun h => ne (congrArg Subtype.val h),
      fun h => by have := jumps_eq (T := T) (a := a) (b := b) (P₀ := P₀) (P₁ := P₁) ⟨g1, out g1 r1⟩; rw [h] at this; simp only at this; push_cast at this; omega,
      fun h => by have := jumps_eq (T := T) (a := a) (b := b) (P₀ := P₀) (P₁ := P₁) ⟨g2, out g2 r2⟩; rw [h] at this; simp only at this; push_cast at this; omega⟩
  obtain ⟨l, h1, h2, k1, k2, h3, h4⟩ := ent
  refine ⟨k1, k2, l, h1, fun g hg => ?_, fun e he e' he' q => ?_, ?_⟩
  · by_contra c
    have := h3 ⟨g, out g hg⟩ c
    rw [rise_const fun i => ?_] at hg
    · exact lt_irrefl _ hg
    · have e1 := cutWeight_eq (x := x) (T := T) (p := p) (a := a) (b := b) (P₀ := P₀) (P₁ := P₁) (⟨g, out g hg⟩, i)
      have e2 := cutWeight_eq (x := x) (T := T) (p := p) (a := a) (b := b) (P₀ := P₀) (P₁ := P₁) (⟨g, out g hg⟩, i + 1)
      have := this i
      simp only at e1 e2
      omega
  · have gΓ : to' e ∈ blocks x p := mem_blocks e.2.1.2.1.2
    have j := h4 e he e' he' ⟨to' e, gΓ⟩ rfl q.symm
    have ce : ∀ i, (cutWeight x T p a b P₀ P₁ (⟨to' e, gΓ⟩, i) : ℤ) = 1 + net x T p a b P₀ P₁ (to' e) i := fun i => cutWeight_eq (⟨to' e, gΓ⟩, i)
    rcases run_of_jumps (w := fun i => cutWeight x T p a b P₀ P₁ (⟨to' e, gΓ⟩, i)) j with ⟨c, w⟩ | ⟨c, d, w⟩
    · refine Or.inr ⟨fun i j => ?_, c, ?_⟩
      · have := ce i; have := ce j; have := w i j; omega
      · have s : SameGroup x p e.1.2 e'.1.1 := (together_active e.2.1.2.1 e'.2.1.1).1 ((block_eq hx hp).1 q)
        exact pair_of_odd hx hp X e.2.1.2.1 ((group_eq hx hp e.2.1.2.1).2 s).symm c
    · have R : Run (net x T p a b P₀ P₁ (to' e)) (colour x p a b e.1.2) (colour x p a b e'.1.1) := by
        refine ⟨c, (d : ℤ) - 1, fun i => ?_⟩
        have e1 := ce i; have e2 := w i; simp only at e2
        rw [e2] at e1; push_cast at e1
        split_ifs at e1 ⊢ <;> linarith
      refine Or.inl ⟨?_, R⟩
      obtain ⟨n, c, w⟩ := R
      have I := w (colour x p a b e.1.2)
      have O := w (colour x p a b e.1.2 - 1)
      have k : ∀ I O : ZMod 4, O ≠ I - 1 → (I - I).val ≤ (O - I).val ∧ ¬(I - 1 - I).val ≤ (O - I).val := by decide
      obtain ⟨k1, k2⟩ := k _ _ n
      rw [ite_eq_left k1] at I; rw [ite_eq_right k2] at O
      refine Finset.sum_pos' (fun _ _ => le_max_right _ _) ⟨colour x p a b e.1.2 - 1, Finset.mem_univ _, ?_⟩
      rw [sub_add_cancel, I, O]; simp
  · have c1 : (l.map fun e => edgePrice p a b (x e.1.1) (x e.1.2)).sum = 1 := by rw [block_cycle_price hx hp X h1]; exact_mod_cast h2
    have tp : ∀ y z : E, turn p a b y z - Real.pi / 2 = edgePrice p a b y z * (Real.pi / 2) := fun y z => by unfold edgePrice; field_simp
    have pos := fun e : Arrow (block x p) (ActiveOrth x p) => block_price hx hp X e
    have lt : ∀ e ∈ l, edgePrice p a b (x e.1.1) (x e.1.2) < 1 := by
      intro e he
      by_contra! c
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
      have nn : ∀ l : List (Arrow (block x p) (ActiveOrth x p)), 0 ≤ (l.map fun e => edgePrice p a b (x e.1.1) (x e.1.2)).sum ∧
          (l ≠ [] → 0 < (l.map fun e => edgePrice p a b (x e.1.1) (x e.1.2)).sum) := fun l =>
        ⟨List.sum_nonneg fun r hr => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hr; exact (pos e).2.le,
          fun hl => List.sum_pos _ (fun r hr => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hr; exact (pos e).2) (by simpa using hl)⟩
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at c1
      have e1 : l₁ = [] := by by_contra n; have := (nn l₁).2 n; have := (nn l₂).1; linarith
      have e2 : l₂ = [] := by by_contra n; have := (nn l₂).2 n; have := (nn l₁).1; linarith
      subst e1; subst e2
      obtain ⟨-, -, u, hw⟩ := h1
      exact e.2.2 (hw.1.trans hw.2.symm)
    refine ⟨?_, fun e he => ?_⟩
    · have : (l.map fun e => turn p a b (x e.1.1) (x e.1.2) - Real.pi / 2).sum = (l.map fun e => edgePrice p a b (x e.1.1) (x e.1.2) * (Real.pi / 2)).sum :=
        congrArg _ (List.map_congr_left fun e _ => tp _ _)
      rw [this, List.sum_map_mul_right, c1, one_mul]
    · have h0 := (pos e).2
      have hl := lt e he
      have k := tp (x e.1.1) (x e.1.2)
      have k1 : 0 < edgePrice p a b (x e.1.1) (x e.1.2) * (Real.pi / 2) := by positivity
      refine ⟨by linarith, by nlinarith, ?_⟩
      obtain ⟨-, -, -, c⟩ := turn_eq hp X e.2.1.1.1 e.2.1.2.1.1 e.2.1.2.2
      rw [Real.sin_sub_pi_div_two, c, neg_neg]

end PrescribedCuts
