import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic

/-!
# Restoring a discarded member: any symmetric relation, sets of any size, any number of them

`O a b` is "right angle" in the application.  No geometry: this holds in every dimension, for complex rays and for abstract graphs.
-/

namespace DirectedContacts

variable {V : Type*}

/-- `c` has no two members in the relation `O`. -/
def Indep (O : V → V → Prop) (c : Set V) : Prop := ∀ a ∈ c, ∀ b ∈ c, a ≠ b → ¬O a b

/-- **The repair.**  `c` contains `v` and meets every member of `F` except possibly `B`.  Let `u ∈ B` be not related to `v`, and suppose that
every other member of `F` with a neighbour `y ∉ B` of `u`, `y` not related to `v`, contains `u` itself.  Then some `c'` with `v ∈ c'` meets
every member of `F` and `B`. -/
theorem restore {O : V → V → Prop} (hO : ∀ a b, O a b → O b a) {F : Set (Finset V)} {B : Finset V} {u v : V} (hu : u ∈ B)
    (huv : ¬O v u) (h : ∀ C ∈ F, C ≠ B → ∀ y ∈ C, y ∉ B → O u y → ¬O v y → u ∈ C)
    {c : Set V} (hc : Indep O c) (hv : v ∈ c) (hm : ∀ C ∈ F, C ≠ B → ∃ a ∈ C, a ∈ c) :
    ∃ c' : Set V, Indep O c' ∧ v ∈ c' ∧ (∀ C ∈ F, ∃ a ∈ C, a ∈ c') ∧ ∃ a ∈ B, a ∈ c' := by
  by_cases hB : ∃ a ∈ B, a ∈ c
  · refine ⟨c, hc, hv, fun C hC => ?_, hB⟩
    by_cases e : C = B
    · exact e ▸ hB
    · exact hm C hC e
  refine ⟨insert u {a | a ∈ c ∧ ¬O u a}, ?_, Or.inr ⟨hv, fun e => huv (hO _ _ e)⟩, fun C hC => ?_, u, hu, Or.inl rfl⟩
  · rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · exact hb.2
    · exact fun e => ha.2 (hO _ _ e)
    · exact hc a ha.1 b hb.1 hab
  · by_cases e : C = B
    · exact ⟨u, e ▸ hu, Or.inl rfl⟩
    obtain ⟨a, ha, hac⟩ := hm C hC e
    by_cases ua : O u a
    · have av : v ≠ a := by rintro rfl; exact huv (hO _ _ ua)
      exact ⟨u, h C hC e a ha (fun k => hB ⟨a, k, hac⟩) ua (hc v hv a hac av), Or.inl rfl⟩
    · exact ⟨a, ha, Or.inr ⟨hac, ua⟩⟩

end DirectedContacts
