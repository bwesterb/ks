import FiveRepeats.Statement

/-! # Five repeated rays always suffice on nine bases (math-model 107x): main theorems

READ THIS.  `theorem107x` from 090d, the rows of 090g and the six rows of 107x; `nineteen` and `specifiedPair` use 107w and so 090f (and 094e). -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open FewMarksPair (Compatible marks)
open FewMarksThirty (times Repair)
open FourMarksNine NineInPaths

namespace FiveRepeats

variable {V : Type} [Fintype V] {x : V → E} {B : Finset (Finset V)} {M : Set V}

theorem inter_le (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) {s t : Finset V} (hs : s ∈ B) (ht : t ∈ B) (st : s ≠ t) : #(s ∩ t) ≤ 1 := by
  by_contra k
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (not_le.1 k)
  rw [mem_inter] at ha hb
  exact st (uniq hx (N.sub hs) (N.sub ht) ab ha.1 hb.1 ha.2 hb.2)

/-- Two centres meet and hold all five repeated rays. -/
theorem two_centres (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (r5 : #(rep B M) = 5) {s t : Finset V} (hs : Centre B M s) (ht : Centre B M t) (st : s ≠ t) : #(s ∩ t) = 1 ∧ s ∪ t = rep B M := by
  have sub : s ∪ t ⊆ rep B M := union_subset hs.2 ht.2
  have a := inter_le hx N hs.1 ht.1 st
  have b := card_union_add_card_inter s t
  have c := card_le_card sub
  rw [N.three hs.1, N.three ht.1] at b
  exact ⟨by omega, eq_of_subset_of_card_le sub (by omega)⟩

/-- **The theorem of 107x.** -/
theorem theorem107x (H : EightBases) (R : Runs) (R1 : OneCentre) (R2 : TwoCentres) : Theorem107x := by
  intro V _ x hx B M N m5 tw r5
  by_contra h
  obtain ⟨M', I, e, c⟩ := reduce H hx N h m5 tw (by omega)
  have r5' : #(rep B M') = 5 := by rw [e]; exact r5
  have a17 : #(av B M') = 17 := by omega
  obtain ⟨t, ht, k⟩ := R 17 (by omega) (by omega) V x B M' I a17 (by omega)
  by_cases u : ∀ s, Centre B M' s → s = t
  · exact R1 V x B M' I a17 r5' t ⟨ht, k⟩ u
  · push Not at u
    obtain ⟨s, hs, st⟩ := u
    obtain ⟨a, b⟩ := two_centres hx N r5' hs ⟨ht, k⟩ st
    exact R2 V x B M' I a17 r5' s t hs ⟨ht, k⟩ st a b

/-- **The corollary.** -/
theorem nineteen (F : Smallest) (T : Theorem107x) : Nineteen := by
  intro V _ x hx B M N m4 tw h
  have a := four_marks F hx N h m4
  have t := total_twice N tw
  by_contra lt
  by_cases m : nm B M = 4
  · exact h (T V x hx B M N (by omega) tw (by omega))
  · obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #(once B M) by omega)
    have b := mark_mk hv; have c := mark_av hv
    have := four_marks F hx N (mark_repair h (v := v)) (by omega)
    omega

/-- **Section 2.** -/
theorem specifiedPair (F : Smallest) (P : SlidingBasis.TwoPendants) (T : Theorem107x) : SpecifiedPair := by
  intro V _ x fl u v c m5 z3
  by_cases z : FewMarksFlat.zeta (orthGraph x) u v ≤ 2
  · exact smallZeta F P V x fl u v c m5 z
  have N := nine_missed (FewMarksFlat.family fl) c
  obtain ⟨M, hM⟩ : ∃ M : Set V, ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w := ⟨{w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}, fun _ => Iff.rfl⟩
  obtain ⟨em, tw, r⟩ := pair_lists fl c hM
  exact extend (FewMarksFlat.family fl) c hM (T V x ⟨fl.ks.ne_zero, fl.ks.not_parallel⟩ _ M N (by omega) tw (by omega))

end FiveRepeats
