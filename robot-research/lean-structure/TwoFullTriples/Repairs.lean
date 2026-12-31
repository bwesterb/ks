import TwoFullTriples.LowPairs
import TwoSidedRepairs.Slots

/-!
# At most one binary pair has a slot with a single contact

`LowPairs 1` from `TwoSidedRepairs.seven_binary` (math-model 056al, section 3): outside at most one pair context both slots have contacts on both sides
of the plane of the context, hence at least two contacts.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open SplitSlots (AvoidsAll slotContact)

namespace TwoFullTriples

/-- **056al, section 3**, as the search uses it.  No hypothesis. -/
theorem lowPairs_one : LowPairs 1 := by
  classical
  intro V x v F hx hF h9 h7 R hR hK hn s hs hl
  -- the retained contacts as a set of unordered pairs
  let K := (TwoSidedRepairs.slotContacts x v F).filter fun e => ∃ p q, e = s(p, q) ∧ R p q
  have KR : ∀ {p q}, s(p, q) ∈ K → R p q := by
    intro p q h
    obtain ⟨-, p', q', e, r⟩ := Finset.mem_filter.1 h
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [r, hR _ _ r]
  have Kslot : ∀ {p q}, s(p, q) ∈ K → IsSlot x v F q := by
    intro p q h
    obtain ⟨h1, A, B, a, b, e, c⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 h).1
    have qF := (Finset.mem_product.1 (Finset.mk_mem_sym2_iff.1 h1).2).1
    rcases Sym2.eq_iff.1 e with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨qF, c.memB, c.actB⟩, ⟨qF, c.memA, c.actA⟩]
  have forbid : TwoSidedRepairs.SlotsForbid x v F K := by
    intro f hf
    by_contra hh
    push Not at hh
    refine hn ⟨f, hf, fun A hA B hB r => hh A hA B hB ?_⟩
    have c := hK _ _ r
    have m : ∀ t ∈ F, (t, f t) ∈ F ×ˢ ActivePairs.rays F := fun t ht =>
      Finset.mem_product.2 ⟨ht, by unfold ActivePairs.rays; exact Finset.mem_biUnion.2 ⟨t, ht, (hf t ht).1⟩⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨m A hA, m B hB⟩, A, B, f A, f B, rfl,
      c.1, (hf A hA).1, (hf B hB).1, (hf A hA).2, (hf B hB).2, c.2⟩, _, _, rfl, r⟩
  obtain ⟨-, -, ⟨S, -, S1, -, S2⟩, -⟩ := TwoSidedRepairs.seven_binary hx hF (Finset.filter_subset _ _) forbid h9 h7
  refine (Finset.card_le_card fun t ht => ?_).trans S1
  by_contra tS
  obtain ⟨a, ha, q, -, -, u⟩ := hl t ht
  have tp := hs ht
  obtain ⟨h, hh, h0⟩ : ∃ h ∈ t, ⟪x v, x h⟫_ℝ = 0 := by
    unfold ActivePairs.pairs at tp
    exact (Finset.mem_filter.1 tp).2
  -- a contact on each side
  obtain ⟨y, ⟨B, hy⟩, y1⟩ := S2 t tp tS a ha.2.1 ha.2.2 h hh h0 true
  obtain ⟨z, ⟨C, hz⟩, z1⟩ := S2 t tp tS a ha.2.1 ha.2.2 h hh h0 false
  have e := (u _ (Kslot hy) (KR hy)).trans (u _ (Kslot hz) (KR hz)).symm
  obtain rfl : y = z := congrArg Prod.snd e
  simp only [TwoSidedRepairs.Side, ite_true, Bool.false_eq_true, ite_false] at y1 z1
  exact lt_asymm y1 z1

end TwoFullTriples
