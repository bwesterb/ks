import ProjectChoice.Main

/-!
# Three doubled rays when at most one intact list is isolated (math-model 107zq): READ THIS

`Nine G B`: nine bases, all bases on their union; `M`: the marked rays; `nm`: the number of marks; `sz M t`: the size of the list at `t`; `av`, `rep`: the available rays, and those in
two or more lists (M632); `Repair` (M630): an independent choice of unmarked rays meets eight of the nine.
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FewMarksPair (Compatible Family)
open FewMarksThirty (times Repair)
open FewMarksFlat (zeta)
open FourMarksNine NineInPaths FourMarksRepair ProjectChoice

namespace OneIsolatedTriple

/-- **The intact isolated lists**: three unmarked rays, each in this base only. -/
noncomputable def isolated {V : Type} [Fintype V] (B : Finset (Finset V)) (M : Set V) : Finset (Finset V) := {t ∈ B | ∀ v ∈ t, v ∉ M ∧ times B v = 1}

/-- **The 35 diagrams of section 2**: no failure with exactly five marks, no empty list, nineteen available rays, three of them in two lists and the others in one, and at most one
intact isolated list.  (That the diagrams of the table are all is part of the hypothesis.) -/
def Runs : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V), Input x B M → #(av B M) = 19 → #(rep B M) = 3 → ¬#(isolated B M) ≤ 1

/-- **The theorem**: at most five marks, three available rays in two lists, the others in one, at most one intact list isolated. -/
def ThreeTwice : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, Nine (orthGraph x) B → nm B M ≤ 5 → (∀ v, v ∉ M → times B v ≤ 2) → #(rep B M) = 3 → #(isolated B M) ≤ 1 →
  Repair (orthGraph x) B M

theorem threeTwice (H : EightBases) (F : FourMarks) (R : Runs) : ThreeTwice := by
  intro V _ x hx B M N m5 tw r3 i1
  by_cases m4 : nm B M ≤ 4
  · exact F V x hx B M N m4
  by_contra h
  have t := total_twice N tw
  exact R V x B M ⟨hx, N, h, by omega, fun t ht => by
    by_contra k; exact h (repair_of_empty hx N m5 ht (by omega)), tw, fun v hv => many_of_fail H hx N h m5 hv,
    fun v vM v1 t ht vt _ => outside_of_fail H hx N h m5 vM v1 ht vt⟩ (by omega) r3 i1

variable {V : Type} [Fintype V] {x : V → E}

/-- An ordinary ray at a right angle to neither choice is in two of the nine lists. -/
theorem times_two (F : Family (orthGraph x)) {u v w : V} (wu : w ≠ u) (wv : w ≠ v) (a : ¬(orthGraph x).Adj u w) (b : ¬(orthGraph x).Adj v w) :
    times (missed (orthGraph x) u v) w = mul (orthGraph x) w := by
  rw [LooseFull.mul_eq]
  unfold times missed
  congr 1; ext t
  simp only [mem_filter]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun k => a ?_, fun k => b ?_⟩, h.2⟩⟩
  · exact (mem_bases.1 h.1).1 u k w h.2 wu.symm
  · exact (mem_bases.1 h.1).1 v k w h.2 wv.symm

/-- **Section 1**: a family of thirty rays without a colouring, thirteen bases, each ray in one or two of them, at most one base of private rays.  Two compatible ordinary rays with at most
five marked slots in the nine bases they miss, and at most four other ordinary rays at a right angle to one of them, are part of an independent set that meets twelve of the thirteen bases. -/
theorem two_ordinary (P : Placements) (H : EightBases) (FM : FourMarks) (Rn : Runs) (ks : IsKS x) (F : Family (orthGraph x)) (h30 : Fintype.card V = 30)
    (loose : #{t ∈ bases (orthGraph x) | ∀ v ∈ t, mul (orthGraph x) v = 1} ≤ 1) {u v : V} (c : Compatible (orthGraph x) u v)
    (m5 : nm (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 5) (z4 : zeta (orthGraph x) u v ≤ 4) :
    ∃ I : Set V, u ∈ I ∧ v ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ 12 ≤ #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ I} := by
  suffices G : Good x u v by
    obtain ⟨I, h1, h2, h3, h4⟩ := G
    rw [F.thirteen] at h4
    exact ⟨I, h1, h2, h3, by omega⟩
  have hx : BowTies.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  have N := nine_missed F c
  obtain ⟨M, hM⟩ : ∃ M : Set V, M = {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} := ⟨_, rfl⟩
  have mM : ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w := fun w => by rw [hM]; rfl
  by_cases m4 : nm (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 4
  · exact good_of_repair c.2.2.2 N.nine (fun _ => Iff.rfl) (FM V x hx _ _ N m4)
  have tw : ∀ w, w ∉ M → times (missed (orthGraph x) u v) w ≤ 2 := fun w _ => by
    have : times (missed (orthGraph x) u v) w ≤ mul (orthGraph x) w := by rw [LooseFull.mul_eq]; exact card_le_card (filter_subset_filter _ N.sub)
    rcases F.once_or_twice w with k | k <;> omega
  rw [← hM] at m5 m4
  -- nine ordinary rays
  have nine : #{w : V | mul (orthGraph x) w = 2} = 9 := by have := F.order_eq; omega
  have rz : #(rep (missed (orthGraph x) u v) M) + zeta (orthGraph x) u v = 7 := by
    have e : rep (missed (orthGraph x) u v) M = ({w | mul (orthGraph x) w = 2 ∧ w ≠ u ∧ w ≠ v ∧ ¬((orthGraph x).Adj u w ∨ (orthGraph x).Adj v w)} : Finset V) := by
      ext w
      simp only [rep, mem_filter, mem_univ, true_and, mM]
      constructor
      · rintro ⟨a, b⟩
        have wu : w ≠ u := by
          rintro rfl
          obtain ⟨t, ht⟩ := card_pos.1 (by omega : 0 < times (missed (orthGraph x) w v) w)
          exact (missed_mem.1 (mem_filter.1 ht).1).2.1 (mem_filter.1 ht).2
        have wv : w ≠ v := by
          rintro rfl
          obtain ⟨t, ht⟩ := card_pos.1 (by omega : 0 < times (missed (orthGraph x) u w) w)
          exact (missed_mem.1 (mem_filter.1 ht).1).2.2 (mem_filter.1 ht).2
        have := times_two F wu wv (fun k => a (Or.inl k)) fun k => a (Or.inr k)
        exact ⟨by rcases F.once_or_twice w with k | k <;> omega, wu, wv, a⟩
      · rintro ⟨a, wu, wv, b⟩
        have := times_two F wu wv (fun k => b (Or.inl k)) fun k => b (Or.inr k)
        exact ⟨b, by omega⟩
    have s := card_filter_add_card_filter_not (s := (({w | mul (orthGraph x) w = 2} : Finset V).erase u).erase v) fun w => (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w
    rw [card_erase_of_mem (mem_erase.2 ⟨c.1.symm, mem_filter.2 ⟨mem_univ _, c.2.2.1⟩⟩), card_erase_of_mem (s := ({w | mul (orthGraph x) w = 2} : Finset V)) (a := u) (mem_filter.2 ⟨mem_univ _, c.2.1⟩), nine] at s
    rw [e]; unfold zeta
    have e1 : ((({w | mul (orthGraph x) w = 2} : Finset V).erase u).erase v).filter (fun w => (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w) = ({w | mul (orthGraph x) w = 2 ∧ w ≠ u ∧ w ≠ v ∧ ((orthGraph x).Adj u w ∨ (orthGraph x).Adj v w)} : Finset V) := by
      ext w; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto
    have e2 : ((({w | mul (orthGraph x) w = 2} : Finset V).erase u).erase v).filter (fun w => ¬((orthGraph x).Adj u w ∨ (orthGraph x).Adj v w)) = ({w | mul (orthGraph x) w = 2 ∧ w ≠ u ∧ w ≠ v ∧ ¬((orthGraph x).Adj u w ∨ (orthGraph x).Adj v w)} : Finset V) := by
      ext w; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto
    rw [e1, e2] at s; omega
  have t := total_twice N tw
  by_cases z3 : zeta (orthGraph x) u v ≤ 3
  · rw [hM] at m5 m4 t rz
    exact eighteenAvailable P V x ks u v c.1 c.2.2.2 N.nine m5 (by omega)
  · refine good_of_repair c.2.2.2 N.nine mM (threeTwice H FM Rn V x hx _ M N m5 tw (by omega) ((card_le_card fun t ht => ?_).trans loose))
    obtain ⟨tB, h⟩ := mem_filter.1 ht
    obtain ⟨tb, ut, vt⟩ := missed_mem.1 tB
    refine mem_filter.2 ⟨tb, fun w hw => ?_⟩
    obtain ⟨a, b⟩ := h w hw
    rw [mM] at a
    rw [← times_two F (fun e : w = u => ut (by rw [← e]; exact hw)) (fun e : w = v => vt (by rw [← e]; exact hw)) (fun k => a (Or.inl k)) fun k => a (Or.inr k)]; exact b

end OneIsolatedTriple
