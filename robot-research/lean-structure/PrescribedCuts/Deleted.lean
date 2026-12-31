import PrescribedCuts.Ring

/-! Section 3 in the form of the text: untouched requirements are deleted, and this forces a ray to one. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches WindingNumber
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {V : Type} [Fintype V] {x : V → E} {T D : Finset (Finset V)} {p a b : E} {u w h v y : V}

theorem Bases.rest (hT : Bases x T) : Bases x (T \ D) := fun t ht => hT t (Finset.mem_sdiff.1 ht).1

theorem untouched_rest : untouched x (T \ D) p = untouched x T p \ D := by
  ext t; simp only [mem_untouched, Finset.mem_sdiff]; tauto

theorem card_rest_untouched (hD : D ⊆ untouched x T p) : (untouched x (T \ D) p).card + D.card = (untouched x T p).card := by
  rw [untouched_rest]; exact Finset.card_sdiff_add_card_eq_card hD

/-- **`t′ = t − |D|`, `Z = 1`, `K = t − |D| − 3`.** -/
theorem budget_deleted (hx : IsRays x) (hp : p ≠ 0) (hD : D ⊆ untouched x T p) (hy : Active x p y) :
    budgetK x (T \ D) p a b {y} ∅ = (untouched x T p).card - D.card - 3 := by
  have := card_rest_untouched hD
  unfold budgetK
  rw [(marks_single hx hp hy.2).1]
  unfold requestPrice; rw [ite_eq_left hy]; push_cast; omega

theorem mark_other {g : Set V} (n : block x p y ≠ g) (i : ZMod 4) : mark x p a b {y} ∅ g i = 0 := by
  rw [mark_single_zero, ite_eq_right fun h => n h.2.1]

/-- A horizontal ray whose group does not contain the active ray `y`: `y` is no neighbour of `h`, nor of a mate of `h`. -/
theorem outside_hor (hx : IsRays x) (hp : p ≠ 0) (hy : Active x p y) (hh : Horizontal x p h) (n : ¬Orth x h y)
    (n' : ∀ h', Horizontal x p h' → Orth x h h' → ¬Orth x h' y) : block x p y ≠ block x p h := by
  intro e
  rcases (block_eq hx hp).1 e with rfl | ⟨k, k', ⟨hk, f⟩, f', m⟩
  · exact hy.1 hh
  · obtain rfl := foot_eq hx hp f' ⟨hh, Or.inl rfl⟩
    rcases f with rfl | ⟨-, o⟩
    · exact hy.1 hk
    · rcases m.2.2 with rfl | o'
      · exact n o
      · exact n' k hk (osymm o') o

theorem mult_le_meeting (o : Orth x h v) : mult x T p v ≤ meeting x T p h := by
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  exact Finset.mem_filter.2 ⟨h1, v, h2, o⟩

section
variable (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hD : D ⊆ untouched x T p) (hy : Active x p y) (hF : Forces x (T \ D) p y)
include hx hT hp hD hy hF

/-- **Section 3, the tests outside the group of `y`.**  `t` untouched bases, `D` is a set of them; without the bases of `D`, the ray `y` is forced to one if `X` is zero.  With `K = t − |D| − 3`:
`K ≥ 0`; the neighbours of an unpaired horizontal lie in at most `K` remaining untouched bases; for a perpendicular pair of horizontals the two numbers differ by at most `K`; and a ray without
a horizontal neighbour lies in at most `K` of them. -/
theorem deleted_tests : (D.card : ℤ) + 3 ≤ (untouched x T p).card ∧
    (∀ h, Horizontal x p h → ¬Orth x h y → (∀ h', Horizontal x p h' → Orth x h h' → ∀ u, Active x p u → ¬Orth x h' u) →
      (meeting x (T \ D) p h : ℤ) ≤ (untouched x T p).card - D.card - 3) ∧
    (∀ h h', Horizontal x p h → Horizontal x p h' → Orth x h h' → ¬Orth x h y → ¬Orth x h' y →
      |(meeting x (T \ D) p h : ℤ) - meeting x (T \ D) p h'| ≤ (untouched x T p).card - D.card - 3) ∧
    ∀ v, Active x p v → v ≠ y → (∀ h, Horizontal x p h → ¬Orth x h v) → (mult x (T \ D) p v : ℤ) ≤ (untouched x T p).card - D.card - 3 := by
  obtain ⟨a, b, X⟩ := exists_axes hp
  have hB := forces_iff.1 hF
  have e : ∀ u ∈ (∅ : Set V), Off x p u := fun u hu => absurd hu (Set.notMem_empty u)
  have K := budget_deleted (a := a) (b := b) hx hp hD hy
  rw [← K]
  refine ⟨?_, fun h hh n hn => ?_, fun h h' hh hh' o n n' => ?_, fun v hv n hn => ?_⟩
  · have := budget_nonneg hx (Bases.rest hT) hp hB e X
    rw [K] at this; omega
  · exact unpaired_le hx (Bases.rest hT) hp hB e X hh hn (mark_other (outside_hor hx hp hy hh n fun h' hh' o => hn h' hh' o y hy))
  · refine paired_le hx (Bases.rest hT) hp hB e X hh hh' o (mark_other (outside_hor hx hp hy hh n fun k hk o' => ?_))
    rwa [mate_unique hx hp hh hk hh' o' o]
  · exact free_le hx (Bases.rest hT) hp hB e X hv hn (mark_other fun q => n ((block_alone hx hp hv hn).1 q).symm)

/-- **The example at the start of the text**, for any numbers: if an active `v` outside the group of `y` still lies in more than `K = t − |D| − 3` untouched bases, then `v` has a horizontal
neighbour `h` with a perpendicular horizontal mate `h'`; moreover the neighbours of `h'` meet at least `mult v − K` of the remaining untouched bases. -/
theorem deleted_pair (hv : Active x p v) (n : ¬SameGroup x p v y) (hm : ((untouched x T p).card : ℤ) - D.card - 3 < mult x (T \ D) p v) :
    ∃ h h', Horizontal x p h ∧ Horizontal x p h' ∧ Orth x h v ∧ Orth x h h' ∧
      (mult x (T \ D) p v : ℤ) ≤ meeting x (T \ D) p h' + ((untouched x T p).card - D.card - 3) := by
  obtain ⟨-, t1, t2, t3⟩ := deleted_tests hx hT hp hD hy hF
  have ne : v ≠ y := by rintro rfl; exact n ⟨hv, hv, Or.inl rfl⟩
  obtain ⟨h, hh, o⟩ : ∃ h, Horizontal x p h ∧ Orth x h v := by
    by_contra! c; have := t3 v hv ne c; omega
  have ny : ∀ h', Mates x p h h' → ¬Orth x h' y := fun h' m o' => n ⟨hv, hy, Or.inr ⟨h, h', m, o, o'⟩⟩
  have mm : (mult x (T \ D) p v : ℤ) ≤ meeting x (T \ D) p h := by exact_mod_cast mult_le_meeting o
  obtain ⟨h', hh', o'⟩ : ∃ h', Horizontal x p h' ∧ Orth x h h' := by
    by_contra! c
    have := t1 h hh (ny h ⟨hh, hh, Or.inl rfl⟩) fun h' hh' o => absurd o (c h' hh'); omega
  have := t2 h h' hh hh' o' (ny h ⟨hh, hh, Or.inl rfl⟩) (ny h' ⟨hh, hh', Or.inr o'⟩)
  exact ⟨h, h', hh, hh', o, o', by have := (abs_le.1 this).2; omega⟩

/-- **Section 3, one simple cycle** (`K = 1`, so in the text `t = 6` and `|D| = 2`).  There is a cover of the slots as in section 2 with budget one, and if at least two groups have `c(G) > 0`, the
steps of any such cover between the groups form one simple directed cycle with the properties of `one_ring`. -/
theorem deleted_ring (ht : (untouched x T p).card = D.card + 4) (X : Axes p a b) :
    (∀ g, rise (net x (T \ D) p a b {y} ∅ g) ≤ 1) ∧ ∃ L : List (List (Slot (blocks x p) 4)), RingCover (cutGraph x p a b) (cutWeight x (T \ D) p a b {y} ∅) L ∧
      ∑ s, ((ringVisits L s : ℝ) - cutWeight x (T \ D) p a b {y} ∅ s) + total (slotPrice (blockPhase x p a b)) L ≤ 1 := by
  have hB := forces_iff.1 hF
  have e : ∀ u ∈ (∅ : Set V), Off x p u := fun u hu => absurd hu (Set.notMem_empty u)
  have K : budgetK x (T \ D) p a b {y} ∅ = 1 := by rw [budget_deleted hx hp hD hy, ht]; push_cast; ring
  obtain ⟨L, h1, -, h2⟩ := slots_cover hx (Bases.rest hT) hp hB e X
  rw [K] at h2
  exact ⟨fun g => K ▸ group_bound hx (Bases.rest hT) hp hB e X g, L, h1, by exact_mod_cast h2⟩

end

/-- In the group of `y`: "subtract one from the slot containing `y`". -/
theorem net_at (hy : Active x p y) (i : ZMod 4) :
    net x T p a b {y} ∅ (block x p y) i = (occurs x T p a b (block x p y) i : ℤ) - if i = colour x p a b y then 1 else 0 := by
  unfold net; rw [mark_single_zero]
  congr 1
  push_cast
  exact if_congr ⟨fun h => ((bit_active hy).1 h.2.2).symm, fun h => ⟨hy.2, rfl, (bit_active hy).2 h.symm⟩⟩ rfl rfl

/-- **The application to 056bh**: in a list `F` without a colouring, the bases of any set `D` that is marked from `y` (for example two direct sources of `y`, a direct and an indirect one, or all of
`pred x F {y}`) force `y` to one when they are deleted; `X` at zero is not even needed. -/
theorem forces_of_discharged {F : Finset (Finset V)} (hl : SeparatedTargets.Listed x F) (hP : CubicArrows.Discharged (orthGraph x) F {y} D) : Forces x (F \ D) p y := by
  intro c h1 _ h3
  obtain ⟨z, rfl, hz⟩ := hP.one_of hl.none (c := c) ⟨fun u hu w hw o => h1 u hu w hw o.1 o.2, h3⟩
  exact hz

/-- Two private cubic predecessors of `y`: two different bases with arrows to `y`. -/
theorem two_direct {F : Finset (Finset V)} {A B : Finset V} (s : SeparatedTargets.Source x F A u y) (s' : SeparatedTargets.Source x F B w y) :
    CubicArrows.Discharged (orthGraph x) F {y} {A, B} := by
  have k : CubicArrows.Discharged (orthGraph x) F {y} {B} := .cons .nil s'.base s'.mem s'.only (fun e => s'.adj.ne e) fun z a => (s'.near z a).imp id Or.inl
  exact .cons k s.base s.mem s.only (fun e => s.adj.ne e) fun z a => (s.near z a).imp id Or.inl

/-- A direct and an indirect predecessor: an arrow from `A` to `y`, and an arrow from `B` to a private ray `v` of `A`. -/
theorem direct_indirect {F : Finset (Finset V)} {A B : Finset V} (s : SeparatedTargets.Source x F A u y) (s' : SeparatedTargets.Source x F B w v)
    (hv : ∀ t ∈ F, v ∈ t → t = A) (n : w ≠ y) : CubicArrows.Discharged (orthGraph x) F {y} {B, A} := by
  have k : CubicArrows.Discharged (orthGraph x) F {y} {A} := .cons .nil s.base s.mem s.only (fun e => s.adj.ne e) fun z a => (s.near z a).imp id Or.inl
  refine .cons k s'.base s'.mem s'.only n fun z a => (s'.near z a).imp id fun e => Or.inr fun t ht hz => ?_
  subst e; exact Finset.mem_singleton.2 (hv t ht hz)

end PrescribedCuts
