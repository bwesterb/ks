import PairsAtThirty.Statement

/-! # Two ordinary choices at thirty rays: main theorems

READ THIS.  `nineOrdinary`, `criterion`. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FewMarksPair (Compatible marks)
open FewMarksThirty (times)
open FourMarksNine ProjectChoice

namespace PairsAtThirty

variable {V : Type} [Fintype V] {x : V → E}

theorem nineOrdinary : NineOrdinary := by
  intro V _ x F
  have s : ∑ v, mul (orthGraph x) v = 39 := by
    have := NineFromFourteen.sum_bases (x := x) fun _ => 1
    simp only [mul_one] at this
    rw [this, sum_congr rfl fun t ht => show ∑ v ∈ t, 1 = 3 by rw [← card_eq_sum_ones]; exact (mem_bases.1 ht).2, sum_const, F.thirteen]; rfl
  have e : ∑ v, mul (orthGraph x) v = 30 + #{v | mul (orthGraph x) v = 2} := by
    rw [← F.order, ← card_univ, card_eq_sum_ones, card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rcases F.once_or_twice v with k | k <;> rw [k] <;> rfl
  omega

theorem family (F : Flat30 x) : FewMarksPair.Family (orthGraph x) :=
  ⟨Or.inr F.order, FewMarksPair.unique_of_rays F.ks.ne_zero F.ks.not_parallel, F.thirteen, F.once_or_twice⟩

/-- **The criterion.** -/
theorem criterion (T : FourTwice) : Criterion := by
  intro V _ x F u v c m5 z3
  have N := nine_missed (family F) c
  obtain ⟨M, hM'⟩ : ∃ M : Set V, M = {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} := ⟨_, rfl⟩
  have hM : ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w := fun w => by rw [hM']; rfl
  have em : nm (missed (orthGraph x) u v) M = marks (orthGraph x) u v := by
    unfold nm marks missed
    refine sum_congr (by ext; simp) fun t _ => ?_
    congr 1; ext w; simp only [mem_filter, hM]
  have le : ∀ w, times (missed (orthGraph x) u v) w ≤ mul (orthGraph x) w := fun w => by rw [LooseFull.mul_eq]; exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  have r : 7 ≤ #(rep (missed (orthGraph x) u v) M) + FewMarksFlat.zeta (orthGraph x) u v := by
    have o := nineOrdinary V x F
    have sub : ({w | mul (orthGraph x) w = 2} : Finset V) ⊆ {u, v} ∪ (({w | mul (orthGraph x) w = 2 ∧ w ≠ u ∧ w ≠ v ∧ ((orthGraph x).Adj u w ∨ (orthGraph x).Adj v w)} : Finset V) ∪ rep (missed (orthGraph x) u v) M) := fun w hw => by
      have w2 := (mem_filter.1 hw).2
      by_cases e1 : w = u
      · exact mem_union_left _ (by simp [e1])
      by_cases e2 : w = v
      · exact mem_union_left _ (by simp [e2])
      refine mem_union_right _ ?_
      by_cases a : (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, w2, e1, e2, a⟩)
      refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun k => a ((hM w).1 k), ?_⟩)
      have : times (missed (orthGraph x) u v) w = mul (orthGraph x) w := by
        rw [LooseFull.mul_eq]; unfold times; congr 1; ext t; simp only [mem_filter, missed]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun q => a (Or.inl (LooseFull.base_adj h.1 q h.2 (Ne.symm e1))), fun q => a (Or.inr (LooseFull.base_adj h.1 q h.2 (Ne.symm e2)))⟩, h.2⟩⟩
      omega
    have k := (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add card_le_two (card_union_le _ _)))
    have z : FewMarksFlat.zeta (orthGraph x) u v = #{w | mul (orthGraph x) w = 2 ∧ w ≠ u ∧ w ≠ v ∧ ((orthGraph x).Adj u w ∨ (orthGraph x).Adj v w)} := by unfold FewMarksFlat.zeta; congr!
    omega
  obtain ⟨I, h1, h2, h3, h4⟩ := T V x F.ks u v c.1 c.2.2.2 N.nine (by rw [← hM', em]; exact m5) (fun w _ => by have := le w; rcases F.once_or_twice w with k | k <;> omega) (by rw [← hM']; omega)
  rw [F.thirteen] at h4
  exact ⟨I, h1, h2, h3, by omega⟩

end PairsAtThirty
