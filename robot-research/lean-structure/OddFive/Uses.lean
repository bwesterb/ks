import OddFive.Main

/-!
# Consequences for lists of bases of ℝ³ (libraries `Cutting`, `ActivePairs`, `SplitSlots.Uses`)

`F` is a finite list of bases that miss the ray `v`, `ActivePairs.pairs x v F` its members with a ray at a right angle to `v` (the binary contexts), `Cutting.Forces x F v`: `v` cannot be 1.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting SplitSlots

namespace OddFive

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}

theorem binaries_eq [DecidableEq V] (hF : ∀ t ∈ F, v ∉ t) :
    binaries (orthGraph x) (fun t : F => t.1) v = (ActivePairs.pairs x v F : Set (Finset V)) := by
  ext t
  simp only [binaries, SplitSlots.Full, ActivePairs.pairs, NineRequired.Touched, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, ⟨t, ht⟩, rfl⟩
    push Not at h2
    obtain ⟨a, ha, h⟩ := h2
    exact ⟨ht, a, ha, h.2⟩
  · rintro ⟨h1, a, ha, h⟩
    exact ⟨hF t h1, fun k => k a ha ⟨fun e => hF t h1 (e ▸ ha), h⟩, ⟨t, h1⟩, rfl⟩

/-- **A forced zero with at most three full and at most six binary contexts**: `v` is forced to 0 if and only if every independent choice of slots picks both ends of a contact.
(`SplitSlots.forces_iff_slots` has at most two full ones and any number of binary ones.) -/
theorem forces_iff_slots_three (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h3 : (F \ ActivePairs.pairs x v F).card ≤ 3)
    (h6 : (ActivePairs.pairs x v F).card ≤ 6) : Forces x (F : Set (Finset V)) v ↔ ¬∃ f, AvoidsAll x v F (slotContact x) f := by
  have : Nonempty V := ⟨v⟩
  have main := independent_slots (v := x) (T := fun t : F => t.1) (x := v) (by simp) hx.ne_zero hx.not_parallel (fun t => (hF t.1 t.2).1)
    (by
      change (fulls (orthGraph x) (fun t : F => t.1) v).encard ≤ 3
      rw [fulls_eq fun t ht => (hF t ht).2, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast h3)
    (by
      change (binaries (orthGraph x) (fun t : F => t.1) v).encard ≤ 6
      rw [binaries_eq fun t ht => (hF t ht).2, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast h6)
  rw [DirectedContacts.forces_iff_not, not_iff_not]
  constructor
  · rintro ⟨c, c1, c2, c3⟩
    choose! f f1 f2 using c3
    refine ⟨f, fun t ht => ⟨f1 t ht, c1 v c2 _ (f2 t ht) fun e => (hF t ht).2 (e ▸ f1 t ht)⟩, fun s hs t ht h => ?_⟩
    exact c1 _ (f2 s hs) _ (f2 t ht) (fun e => Finset.disjoint_left.1 h.1 (f1 s hs) (e ▸ f1 t ht)) h.2
  · rintro ⟨f, f1, f2⟩
    obtain ⟨S, S1, S2, S3⟩ := main.2 ⟨fun t => f t.1.1, fun t => ⟨(f1 _ t.1.2).1, fun h => (f1 _ t.1.2).2 h.2⟩,
      fun s t d h => f2 _ s.1.2 _ t.1.2 ⟨d, h.2⟩⟩
    refine ⟨S, fun a ha b hb ne h => S1 a ha b hb ⟨ne, h⟩, S2, fun t ht => ?_⟩
    obtain ⟨a, ha, -⟩ := S3 ⟨t, ht⟩
    exact ⟨a, ha⟩

/-- **Nine bases with at least six binary contexts**: the slot problem may replace the colouring problem.  (`SplitSlots.nine_seven`: at least seven.) -/
theorem nine_six (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h9 : F.card = 9) (h6 : 6 ≤ (ActivePairs.pairs x v F).card) :
    Forces x (F : Set (Finset V)) v ↔ ¬∃ f, AvoidsAll x v F (slotContact x) f := by
  have s : ActivePairs.pairs x v F ⊆ F := Finset.filter_subset _ _
  have c := Finset.card_sdiff_of_subset s
  rcases h6.eq_or_lt with e | h7
  · exact forces_iff_slots_three hx hF (by omega) e.ge
  · exact nine_seven hx hF h9 h7

end OddFive
