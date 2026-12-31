import PrescribedCuts.Penalties
import PrescribedCuts.Cover

/-! Section 2: the cover of the slots with the budget `K`. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches WindingNumber
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E} {P₀ P₁ : Set V} {u w : V}

/-- The rays seen from `p`, with the groups of this text, have the properties used in 051n. -/
theorem dial (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (X : Axes p a b) :
    Dial (activeGraph x p) (block x p) (colour x p a b) (untouched x T p) (blocks x p) (blockPhase x p a b) where
  two_le := by norm_num
  mem_adj _ _ h := mem_blocks h.1.2
  mem_base _ ht _ hu := mem_blocks (active_of_untouched hx hT ht hu).2
  cliques _ ht _ hu _ hw n := groups_cliques hx hT _ ht _ hu _ hw n
  proper := groups_proper hp X
  turn_pos u w h n := arrow_pos hx hp X (⟨(u, w), h, n⟩ : Arrow (block x p) (ActiveOrth x p))

/-- **The weight `1 + wᵢ(G)` is never negative.** -/
theorem cutWeight_eq (s : Slot (blocks x p) 4) : (cutWeight x T p a b P₀ P₁ s : ℤ) = 1 + net x T p a b P₀ P₁ s.1 s.2 := by
  unfold cutWeight
  refine Int.toNat_of_nonneg ?_
  have := mark_le (x := x) (p := p) (a := a) (b := b) (P₀ := P₀) (P₁ := P₁) s.1 s.2
  unfold net; omega

section
variable (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocked x T p P₀ P₁) (h1 : ∀ u ∈ P₁, Off x p u) (X : Axes p a b)
include hx hT hp hB h1 X

/-- **"With `g` groups the maximum independent weight is at most `g + t − 1`."** -/
theorem cut_independent {S : Finset (Slot (blocks x p) 4)} (hS : (cutGraph x p a b).IsIndepSet S) :
    ∑ s ∈ S, cutWeight x T p a b P₀ P₁ s + 1 ≤ (blocks x p).card + (untouched x T p).card := by
  have hC := dial hx hT hp X
  have inj : ∀ s ∈ S, ∀ s' ∈ S, s.1 = s'.1 → s = s' := fun s hs s' hs' e => by
    by_contra n
    exact hS hs hs' n (Or.inl ⟨e, fun h => n (Prod.ext e h)⟩)
  have cS : S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn fun s hs s' hs' e => inj s hs s' hs' e).symm
  have cΓ : Fintype.card {g // g ∈ blocks x p} = (blocks x p).card := Fintype.card_coe _
  have cle : (S.image Prod.fst).card ≤ (blocks x p).card := by rw [← cΓ]; exact Finset.card_le_univ _
  have e : ((∑ s ∈ S, cutWeight x T p a b P₀ P₁ s : ℕ) : ℤ) = S.card + ∑ s ∈ S, net x T p a b P₀ P₁ s.1 s.2 := by
    push_cast
    rw [Finset.sum_congr rfl fun s _ => cutWeight_eq s, Finset.sum_add_distrib]; simp
  have goal : ((∑ s ∈ S, cutWeight x T p a b P₀ P₁ s : ℕ) : ℤ) ≤ (blocks x p).card + (untouched x T p).card - 1 := by
    rw [e]
    rcases cle.lt_or_eq with c | c
    · -- a group is missed: at most `t` occurrences
      have one : ∀ t ∈ untouched x T p, {u ∈ t | ∃ h : block x p u ∈ blocks x p, ((⟨block x p u, h⟩, colour x p a b u) : Slot (blocks x p) 4) ∈ S}.card ≤ 1 := by
        intro t ht
        refine Finset.card_le_one.2 fun u hu w hw => ?_
        obtain ⟨hu, gu, su⟩ := Finset.mem_filter.1 hu
        obtain ⟨hw, gw, sw⟩ := Finset.mem_filter.1 hw
        by_contra n
        have a := hC.cliques t ht hu hw n
        have p' := hC.proper u w a
        refine hS su sw (fun h => p' (congrArg Prod.snd h)) ?_
        by_cases c : block x p u = block x p w
        · exact Or.inl ⟨Subtype.ext c, p'⟩
        · exact Or.inr ⟨fun h => c (congrArg Subtype.val h), u, w, a, ⟨rfl, rfl⟩, rfl, rfl⟩
      have h2 : ∑ s ∈ S, occurs x T p a b s.1 s.2 ≤ (untouched x T p).card := by
        have := (wt_sum hC S).le.trans (Finset.sum_le_sum one)
        rwa [Finset.sum_const, smul_eq_mul, mul_one] at this
      have h3 : ∑ s ∈ S, net x T p a b P₀ P₁ s.1 s.2 ≤ ((∑ s ∈ S, occurs x T p a b s.1 s.2 : ℕ) : ℤ) := by
        push_cast
        exact Finset.sum_le_sum fun s _ => by unfold net; omega
      have : ((∑ s ∈ S, occurs x T p a b s.1 s.2 : ℕ) : ℤ) ≤ (untouched x T p).card := by exact_mod_cast h2
      omega
    · -- every group has a slot
      have full : ∀ g : {g // g ∈ blocks x p}, ∃ i, (g, i) ∈ S := by
        intro g
        have : S.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _ (by rw [c, cΓ])
        have hg : g ∈ S.image Prod.fst := by rw [this]; exact Finset.mem_univ g
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hg
        exact ⟨s.2, hs⟩
      choose h hh using full
      let s : Set V → ZMod 4 := fun g => if q : g ∈ blocks x p then h ⟨g, q⟩ else 0
      have sh : ∀ g : {g // g ∈ blocks x p}, s g = h g := fun g => dite_eq_left g.2
      have ind : Independent x p a b s := by
        rintro u w o ⟨e1, e2⟩
        have gu : block x p u ∈ blocks x p := mem_blocks o.1.2
        have gw : block x p w ∈ blocks x p := mem_blocks o.2.1.2
        have p' := colour_ne hp X o
        rw [sh ⟨_, gu⟩] at e1; rw [sh ⟨_, gw⟩] at e2
        have su := hh ⟨_, gu⟩; have sw := hh ⟨_, gw⟩
        rw [← e1] at su; rw [← e2] at sw
        refine hS su sw (fun h => p' (congrArg Prod.snd h)) ?_
        by_cases c : block x p u = block x p w
        · exact Or.inl ⟨Subtype.ext c, p'⟩
        · exact Or.inr ⟨fun h => c (congrArg Subtype.val h), u, w, o, ⟨rfl, rfl⟩, rfl, rfl⟩
      have e3 : ∑ s ∈ S, net x T p a b P₀ P₁ s.1 s.2 = ∑ g : {g // g ∈ blocks x p}, net x T p a b P₀ P₁ g (s g) := by
        refine (Finset.sum_bij (fun g _ => (g, h g)) (fun g _ => hh g) (fun g _ g' _ e => congrArg Prod.fst e) (fun a ha => ⟨a.1, Finset.mem_univ _, inj _ (hh _) _ ha rfl⟩)
          fun g _ => by rw [sh g]).symm
      have e4 : ∑ g : {g // g ∈ blocks x p}, net x T p a b P₀ P₁ g (s g) = ∑ g, net x T p a b P₀ P₁ g (s g) := by
        rw [← Finset.sum_subset (Finset.subset_univ (blocks x p)) fun g _ hg => by unfold net; rw [occurs_outside hx hT hg, mark_outside hg]; simp]
        exact Finset.sum_coe_sort (blocks x p) fun g => net x T p a b P₀ P₁ g (s g)
      have := net_le hx hT hp hB h1 X ind
      rw [e3, e4, cS, c]; linarith
  omega

omit hx hp hB h1 X in
/-- **"The weight sum `4g + 3t − Z`."** -/
theorem cut_sum (hx : IsRays x) : ((∑ s, cutWeight x T p a b P₀ P₁ s : ℕ) : ℤ) = 4 * (blocks x p).card + 3 * (untouched x T p).card - marks x p a b P₀ P₁ := by
  push_cast
  rw [Finset.sum_congr rfl fun s _ => cutWeight_eq s, Finset.sum_add_distrib, Fintype.sum_prod_type (f := fun s : Slot (blocks x p) 4 => net x T p a b P₀ P₁ s.1 s.2)]
  have e4 : ∑ g : {g // g ∈ blocks x p}, ∑ i, net x T p a b P₀ P₁ g i = ∑ g, ∑ i, net x T p a b P₀ P₁ g i := by
    rw [← Finset.sum_subset (Finset.subset_univ (blocks x p)) fun g _ hg => Finset.sum_eq_zero fun i _ => by
      unfold net; rw [occurs_outside hx hT hg, mark_outside hg]; simp]
    exact Finset.sum_coe_sort (blocks x p) fun g => ∑ i, net x T p a b P₀ P₁ g i
  dsimp only
  rw [e4, sum_net hT]
  simp [ZMod.card]; ring

/-- **Section 2.**  The slots are covered to their weights `1 + wᵢ(G)` by directed simple cycles, with total winding at most `g + t − 1`, and
(1) excess visits plus `∑ (θ − 90°)/90°` over the steps at most `K`. -/
theorem slots_cover : ∃ L : List (List (Slot (blocks x p) 4)), RingCover (cutGraph x p a b) (cutWeight x T p a b P₀ P₁) L ∧
    (L.map (winding (slotAngle (blockPhase x p a b)))).sum ≤ (blocks x p).card + (untouched x T p).card - 1 ∧
    ∑ s, ((ringVisits L s : ℝ) - cutWeight x T p a b P₀ P₁ s) + total (slotPrice (blockPhase x p a b)) L ≤ budgetK x T p a b P₀ P₁ := by
  have t0 : 1 ≤ (blocks x p).card + (untouched x T p).card := by
    simpa using cut_independent hx hT hp hB h1 X (S := ∅) (by simp)
  obtain ⟨L, k1, k2, k3⟩ := cover_of_bound (N := (blocks x p).card + (untouched x T p).card - 1) (r := cutWeight x T p a b P₀ P₁) (dial hx hT hp X)
    fun S hS => by have := cut_independent hx hT hp hB h1 X hS; omega
  have c : (((blocks x p).card + (untouched x T p).card - 1 : ℕ) : ℝ) = (blocks x p).card + (untouched x T p).card - 1 := by
    rw [Nat.cast_sub t0]; push_cast; ring
  rw [c] at k2 k3
  refine ⟨L, k1, k2, ?_⟩
  have e : (∑ s, (cutWeight x T p a b P₀ P₁ s : ℝ)) = 4 * (blocks x p).card + 3 * (untouched x T p).card - marks x p a b P₀ P₁ := by
    exact_mod_cast cut_sum hT hx (x := x) (p := p) (a := a) (b := b) (P₀ := P₀) (P₁ := P₁)
  rw [e] at k3
  unfold budgetK; push_cast at k3 ⊢; linarith

omit hB h1 in
/-- The four slots of a group are its four azimuths, and the price of a step between two groups is `(θ − 90°)/90°` for any two rays that supply it. -/
theorem slot_price_rays {u w : V} (o : ActiveOrth x p u w) (n : block x p u ≠ block x p w) :
    slotPrice (blockPhase x p a b) (⟨_, mem_blocks o.1.2⟩, colour x p a b u) ((⟨_, mem_blocks o.2.1.2⟩, colour x p a b w) : Slot (blocks x p) 4) =
      edgePrice p a b (x u) (x w) := by
  rw [(slot_step (dial hx hT hp X) (Or.inr ⟨fun h => n (congrArg Subtype.val h), u, w, o, ⟨rfl, rfl⟩, rfl, rfl⟩)).1]
  have k := (edgePrice_eq hp X o.1.1 o.2.1.1 o.2.2).1
  simp only []
  rw [blockPhase_eq hx hp X o.1.2, blockPhase_eq hx hp X o.2.1.2, k]
  unfold step colour; push_cast; ring

end

end PrescribedCuts
