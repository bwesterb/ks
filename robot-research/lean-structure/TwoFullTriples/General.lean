import TwoFullTriples.Main

/-!
# Any number of full bases (not in the text)

The reduction to the finite search needs "at most two full bases" only for the splitting into independent slots (056al).  It also works for any number
of full bases if no two of them have a common ray.  So the case of nine bases with exactly three full ones is the same kind of search, on three full
and six binary contexts, except when full bases share rays.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace TwoFullTriples

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}

/-- The search on `k` full and `m` binary contexts finds nothing. -/
def SearchEmptyFor (k m : ℕ) : Prop := ∀ G : SimpleGraph (Slot (Fin k) (Fin 3) (Fin m)), Candidate G → ∀ q, ¬Numbers G q

theorem searchEmpty_iff : SearchEmpty 7 ↔ SearchEmptyFor 2 7 :=
  ⟨fun h G hG => h G hG fun s _ => (Finset.card_le_univ s).trans (by simp), fun h G hG _ => h G hG⟩

open Classical in
/-- **Splitting for disjoint full bases**: `F` a finite list of bases that miss `v`, no two different full ones with a common ray.  If `v` is
forced to 0, every slot choice picks both ends of a contact. -/
theorem forces_slots_disjoint (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t)
    (hd : ((F \ ActivePairs.pairs x v F : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) (hf : Forces x (F : Set (Finset V)) v) :
    ¬∃ f, SplitSlots.AvoidsAll x v F (SplitSlots.slotContact x) f := by
  rintro ⟨f, f1, f2⟩
  have main := SplitSlots.split_disjoint_full (G := orthGraph x) (T := fun t : F => t.1) (x := v) (SplitSlots.noSquare_rays hx)
    (fun t => (hF t.1 t.2).1) (by rw [SplitSlots.fulls_eq fun t ht => (hF t ht).2]; exact hd)
  obtain ⟨S, S1, S2, S3⟩ := main.2 ⟨fun t => f t.1.1, fun t => ⟨(f1 _ t.1.2).1, fun h => (f1 _ t.1.2).2 h.2⟩,
    fun s t d h => f2 _ s.1.2 _ t.1.2 ⟨d, h.2⟩⟩
  obtain ⟨t, ht, miss⟩ := hf S (fun a ha b hb ne h => S1 a ha b hb ⟨ne, h⟩) S2
  obtain ⟨a, ⟨ha, aS⟩, -⟩ := S3 ⟨t, ht⟩
  exact miss a ha aS

open Classical in
/-- **At most nine bases with `k` full ones, no two of these with a common ray, do not forbid `v`** if the search on `k` full and `m` binary contexts
finds nothing. -/
theorem not_forces_disjoint {k m : ℕ} (hs : SearchEmptyFor k m) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h9 : F.card ≤ 9)
    (hk : (F \ ActivePairs.pairs x v F).card = k) (hm : (ActivePairs.pairs x v F).card = m)
    (hd : ((F \ ActivePairs.pairs x v F : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) : ¬Forces x F v := fun hf => by
  obtain ⟨G, hG, q, hq⟩ := exists_candidate hx hF h9 hk hm (forces_slots_disjoint hx hF hd hf)
  exact hs G hG q hq

end TwoFullTriples
