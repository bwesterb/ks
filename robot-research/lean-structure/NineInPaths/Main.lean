import NineInPaths.Reduce

/-! # Nine bases with repeated choices in paths and cycles (math-model 090g): main theorems

READ THIS.  `theorem090g`: the theorem of 090g from 090d and the six rows.  `hardPatterns`: section 1. -/

open Classical Finset TriangleRules
open scoped InnerProductSpace
open TwoThreefold (bases mul mem_bases)
open FewMarksPair (Compatible marks)
open FewMarksThirty (times Repair NineLists Theorem090g)
open FourMarksNine
open LooseFull (Flat Full)

namespace NineInPaths

variable {V : Type} [Fintype V] {x : V → E} {B : Finset (Finset V)} {M : Set V}

/-- At most nine rays are repeated if no list has three. -/
theorem rep_le (N : Nine (orthGraph x) B) (no : ∀ t ∈ B, ¬∀ v ∈ t, v ∈ rep B M) : #(rep B M) ≤ 9 := by
  have a : ∑ v ∈ rep B M, 2 ≤ ∑ v ∈ rep B M, times B v := sum_le_sum fun v hv => (mem_filter.1 hv).2.2
  have b : ∑ v ∈ rep B M, times B v = ∑ t ∈ B, #{v ∈ t | v ∈ rep B M} := by
    have := sum_times (B := B) fun v => v ∈ rep B M
    refine Eq.trans (sum_congr ?_ fun _ _ => rfl) (this.trans (sum_congr rfl fun t _ => by congr))
    ext v; simp only [mem_filter, mem_univ, true_and]
  have c : ∑ t ∈ B, #{v ∈ t | v ∈ rep B M} ≤ ∑ t ∈ B, 2 := sum_le_sum fun t ht => by
    have : #{v ∈ t | v ∈ rep B M} < #t := card_lt_card (filter_ssubset.2 (by have := no t ht; push Not at this; exact this))
    rw [N.three ht] at this; omega
  rw [sum_const, smul_eq_mul] at a; rw [sum_const, N.nine, smul_eq_mul] at c; omega

/-- **The theorem of 090g.** -/
theorem theorem090g (H : EightBases) (R : Runs) : Theorem090g := by
  intro V _ x hx B M L
  have N : Nine (orthGraph x) B := ⟨L.sub, L.nine, L.all⟩
  by_contra h
  have rt : ∀ t ∈ B, ¬∀ v ∈ t, v ∈ rep B M := fun t ht k => L.noTriple t ht fun v hv => by
    have := (mem_filter.1 (k v hv)).2; exact ⟨this.1, le_antisymm (L.twice v this.1) this.2⟩
  have r9 := rep_le N rt
  have r4 : 4 ≤ #(rep B M) := L.four.trans (card_le_card fun v hv => by have := (mem_filter.1 hv).2; exact mem_filter.2 ⟨mem_univ _, this.1, this.2.ge⟩)
  obtain ⟨M', I, e, c⟩ := reduce H hx N h L.five L.twice r9
  obtain ⟨t, ht, k⟩ := R _ (by omega) (by omega) V x B M' I rfl (by rw [e]; exact r4)
  exact rt t ht (by rw [e] at k; exact k)

/-- **The marked lists of a compatible pair in a flat family**: `8 - ζ` repeated available rays. -/
theorem pair_lists (fl : Flat x) {u v : V} (c : Compatible (orthGraph x) u v) (hM : ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w) :
    nm (missed (orthGraph x) u v) M = marks (orthGraph x) u v ∧ (∀ w, w ∉ M → times (missed (orthGraph x) u v) w ≤ 2) ∧
      #(rep (missed (orthGraph x) u v) M) + FewMarksFlat.zeta (orthGraph x) u v = 8 := by
  have F := FewMarksFlat.family fl
  have N := nine_missed F c
  have em : nm (missed (orthGraph x) u v) M = marks (orthGraph x) u v := by
    unfold nm marks missed; refine sum_congr rfl fun t _ => ?_; congr 1; exact filter_congr fun w _ => hM w
  have ea : av (missed (orthGraph x) u v) M = FewMarksFlat.avail (orthGraph x) u v := by
    ext w; simp only [av, FewMarksFlat.avail, mem_filter, mem_univ, true_and, hM, not_or, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun ⟨t, a, b, d, e⟩ => card_pos.2 ⟨t, mem_filter.2 ⟨mem_filter.2 ⟨a, b, d⟩, e⟩⟩⟩
    obtain ⟨t, ht⟩ := card_pos.1 h
    obtain ⟨p, q⟩ := mem_filter.1 ht; obtain ⟨p1, p2⟩ := mem_filter.1 p
    exact ⟨t, p1, p2.1, p2.2, q⟩
  have n := FewMarksFlat.available_flat fl c
  rw [← ea, ← em] at n
  have tw : ∀ w, w ∉ M → times (missed (orthGraph x) u v) w ≤ 2 := fun w _ => by
    have : times (missed (orthGraph x) u v) w ≤ mul (orthGraph x) w := by rw [LooseFull.mul_eq]; exact card_le_card (filter_subset_filter _ N.sub)
    rcases fl.once_or_twice w with k | k <;> omega
  have t := total_twice N tw
  exact ⟨em, tw, by omega⟩


theorem bases_of (v : V) : #{t ∈ bases (orthGraph x) | v ∈ t} = mul (orthGraph x) v := (LooseFull.mul_eq _).symm

/-- Without a full base and without extra right angles `ζ ≤ 4`. -/
theorem zeta_four (nf : ∀ t ∈ bases (orthGraph x), ¬Full (orthGraph x) t)
    (ne : ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 → (orthGraph x).Adj u v → ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t) {u v : V} (c : Compatible (orthGraph x) u v) :
    FewMarksFlat.zeta (orthGraph x) u v ≤ 4 := by
  have one : ∀ a, mul (orthGraph x) a = 2 → ∀ t ∈ ({t ∈ bases (orthGraph x) | a ∈ t} : Finset _), #{w ∈ t | mul (orthGraph x) w = 2 ∧ w ≠ a} ≤ 1 := fun a ha t ht => by
    obtain ⟨tb, at'⟩ := mem_filter.1 ht
    have l : #{w ∈ t | mul (orthGraph x) w = 2} < #t := card_lt_card (filter_ssubset.2 (by have := nf t tb; unfold LooseFull.Full at this; push Not at this; exact this))
    have e : ({w ∈ t | mul (orthGraph x) w = 2 ∧ w ≠ a} : Finset V) = ({w ∈ t | mul (orthGraph x) w = 2} : Finset V).erase a := by ext w; simp only [mem_filter, mem_erase]; tauto
    rw [e, card_erase_of_mem (mem_filter.2 ⟨at', ha⟩)]; rw [(mem_bases.1 tb).2] at l; omega
  let S : V → Finset V := fun a => ({t ∈ bases (orthGraph x) | a ∈ t} : Finset _).biUnion fun t => {w ∈ t | mul (orthGraph x) w = 2 ∧ w ≠ a}
  have s2 : ∀ a, mul (orthGraph x) a = 2 → #(S a) ≤ 2 := fun a ha => (card_biUnion_le_card_mul _ _ 1 (one a ha)).trans (by rw [bases_of, ha])
  have sub : ({w | mul (orthGraph x) w = 2 ∧ w ≠ u ∧ w ≠ v ∧ ((orthGraph x).Adj u w ∨ (orthGraph x).Adj v w)} : Finset V) ⊆ S u ∪ S v := fun w hw => by
    obtain ⟨-, w2, wu, wv, a | a⟩ := mem_filter.1 hw
    · obtain ⟨t, tb, h1, h2⟩ := ne u w c.2.1 w2 a
      exact mem_union_left _ (mem_biUnion.2 ⟨t, mem_filter.2 ⟨tb, h1⟩, mem_filter.2 ⟨h2, w2, wu⟩⟩)
    · obtain ⟨t, tb, h1, h2⟩ := ne v w c.2.2.1 w2 a
      exact mem_union_right _ (mem_biUnion.2 ⟨t, mem_filter.2 ⟨tb, h1⟩, mem_filter.2 ⟨h2, w2, wv⟩⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have h1 := s2 u c.2.1; have h2 := s2 v c.2.2.1
  refine le_trans (b := #{w | mul (orthGraph x) w = 2 ∧ w ≠ u ∧ w ≠ v ∧ ((orthGraph x).Adj u w ∨ (orthGraph x).Adj v w)}) (le_of_eq (by unfold FewMarksFlat.zeta; congr)) (by omega)

/-- **Section 1.** -/
theorem hardPatterns (T : Theorem090g) : HardPatterns := by
  intro V _ x fl nf ne u v c m5
  have F := FewMarksFlat.family fl
  have N := nine_missed F c
  obtain ⟨M, hM⟩ : ∃ M : Set V, ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w := ⟨{w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}, fun _ => Iff.rfl⟩
  obtain ⟨em, tw, r⟩ := pair_lists fl c hM
  have z := zeta_four nf ne c
  refine extend F c hM (T V x ⟨fl.ks.ne_zero, fl.ks.not_parallel⟩ _ M ⟨N.sub, N.nine, N.all, by unfold nm at em; omega, tw, ?_, fun t ht k => ?_⟩)
  · refine le_trans (b := #(rep (missed (orthGraph x) u v) M)) (by omega) (card_le_card fun w hw => ?_)
    obtain ⟨-, a, b⟩ := mem_filter.1 hw
    simp only [mem_filter, mem_univ, true_and]; exact ⟨a, le_antisymm (tw w a) b⟩
  · refine nf t (N.sub ht) fun w hw => ?_
    have a := (k w hw).2
    have : times (missed (orthGraph x) u v) w ≤ mul (orthGraph x) w := by rw [LooseFull.mul_eq]; exact card_le_card (filter_subset_filter _ N.sub)
    rcases fl.once_or_twice w with q | q <;> omega

end NineInPaths
