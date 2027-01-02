import ProjectChoice.Main

/-!
# Nineteen available rays (the corollary of math-model 107zz): READ THIS

`Good x u v` (M645): some independent selection contains `u` and `v` and meets all bases but one.  `missed`: the bases without `u` and `v`; `nm`: the number of marks; `av`: the
available rays; `cr y a b`: the scalar product of the common perpendiculars `N(y,a)`, `N(y,b)`.
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FewMarksPair (Compatible Family)
open FewMarksThirty (times Repair)
open FewMarksFlat (zeta)
open FourMarksNine NineInPaths ProjectChoice

namespace NineteenAvailable

/-- **The obstructions at nineteen available rays all project** (classification 107zy, 107zz section 1, and 107zv, 107zz section 2), at any order of the family and without the
assumption that the family has no colouring: in a failure with at most five marks caused by two compatible rays `u`, `v`, and exactly nineteen available rays, an independent
selection contains one of `u`, `v`, not the other, meets the nine bases, and passes the projection test at the other.  (Which of the two is not ours to choose.) -/
def Twelve : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ (B : Finset (Finset V)) (u v : V), Nine (orthGraph x) B → u ≠ v → ¬(orthGraph x).Adj u v →
  (∀ t ∈ B, u ∉ t ∧ v ∉ t) → nm B {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 5 → #(av B {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}) = 19 →
  ¬Repair (orthGraph x) B {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} →
  ∃ p r, (p = u ∧ r = v ∨ p = v ∧ r = u) ∧ ∃ S : Finset V, p ∈ S ∧ r ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) ∧ (∀ t ∈ B, ∃ a ∈ t, a ∈ S) ∧ Projects x S r

variable {V : Type} [Fintype V] {x : V → E}

/-- **The corollary of 107zz**: at most nineteen available rays. -/
theorem nineteen_available (C : Placements) (T : Twelve) (ks : IsKS x) {u v : V} (uv : u ≠ v) (c : ¬(orthGraph x).Adj u v) (n9 : #(missed (orthGraph x) u v) = 9)
    (m5 : nm (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 5)
    (a19 : #(av (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}) ≤ 19) : Good x u v := by
  have hx : BowTies.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  by_cases a18 : #(av (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}) ≤ 18
  · exact eighteenAvailable C V x ks u v uv c n9 m5 a18
  by_cases r : Repair (orthGraph x) (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}
  · exact good_of_repair c n9 (fun _ => Iff.rfl) r
  obtain ⟨p, r, h, S, pS, rS, iS, hit, P⟩ := T V x hx _ u v (missed_nine n9) uv c (fun t ht => (missed_mem.1 ht).2) m5 (by omega) r
  obtain ⟨I, -, h2, h3⟩ := onePlane V x hx S r rS iS (fun t ht rt => by
    by_cases pt : p ∈ t
    · exact ⟨p, pt, pS⟩
    · refine hit t (missed_mem.2 ⟨ht, ?_, ?_⟩)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption) P
  exact absurd h3 fun h3 => GeneratingMinimum.no_ks ks h2 h3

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

/-- **Thirty rays**: a family of thirty rays without a colouring, thirteen bases, each ray in one or two of them.  Two compatible ordinary rays with at most five marked slots in the
nine bases they miss, and at most four other ordinary rays at a right angle to one of them, are part of an independent set that meets twelve of the thirteen bases. -/
theorem two_ordinary (P : Placements) (T : Twelve) (ks : IsKS x) (F : Family (orthGraph x)) (h30 : Fintype.card V = 30) {u v : V} (c : Compatible (orthGraph x) u v)
    (m5 : nm (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 5) (z4 : zeta (orthGraph x) u v ≤ 4)
    (FM : FourMarksRepair.FourMarks) :
    ∃ I : Set V, u ∈ I ∧ v ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ 12 ≤ #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ I} := by
  suffices G : Good x u v by
    obtain ⟨I, h1, h2, h3, h4⟩ := G
    rw [F.thirteen] at h4
    exact ⟨I, h1, h2, h3, by omega⟩
  have hx : BowTies.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  have N := nine_missed F c
  by_cases m4 : nm (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 4
  · exact good_of_repair c.2.2.2 N.nine (fun _ => Iff.rfl) (FM V x hx _ _ N m4)
  obtain ⟨M, hM⟩ : ∃ M : Set V, M = {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} := ⟨_, rfl⟩
  have mM : ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w := fun w => by rw [hM]; rfl
  have tw : ∀ w, w ∉ M → times (missed (orthGraph x) u v) w ≤ 2 := fun w _ => by
    have : times (missed (orthGraph x) u v) w ≤ mul (orthGraph x) w := by rw [LooseFull.mul_eq]; exact card_le_card (filter_subset_filter _ N.sub)
    rcases F.once_or_twice w with k | k <;> omega
  rw [← hM] at m4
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
  rw [hM] at m4 t rz
  exact nineteen_available P T ks c.1 c.2.2.2 N.nine m5 (by omega)

end NineteenAvailable
