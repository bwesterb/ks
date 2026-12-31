import NineRequired.Statement
import NineRequired.Count
import Cutting.Main

/-!
# Eight bases cannot force a zero: main theorems

Math-model 027b and 027c.  No hypothesis is left: the three angular tables and the sign test are evaluated by the kernel.
-/

open TriangleRules Exchange

namespace NineRequired

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

/-- **Math-model 027c.**  Forcing a ray to 0 needs at least nine bases that miss it. -/
theorem basePrice_nine : Cutting.BasePrice 9 := by
  intro V x v F hx hF hf
  by_contra h
  exact not_forces ⟨hx, hF⟩ (by omega) hf

/-- The same with a choice of rays: for at most eight bases that miss `v` there is a set of rays without a right angle that
contains `v` and a ray of every one of the bases. -/
theorem exists_choice (hx : Cutting.IsRays x) {v : V} (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h8 : F.card ≤ 8) :
    ∃ c : Set V, Cutting.NoRightAngle x c ∧ v ∈ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  have h := not_forces ⟨hx, hF⟩ h8
  unfold Cutting.Forces at h
  push Not at h
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, h2, fun t ht => h3 t (by simpa using ht)⟩

open Classical in
/-- **Uncolourable lists.**  In an uncolourable finite list of `T` bases every ray lies in at most `T - 9` of them. -/
theorem members_le (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : Uncolourable x F) (v : V) :
    (F.filter fun t => v ∈ t).card + 9 ≤ F.card := by
  have h1 : 9 ≤ (F.filter fun t => v ∉ t).card := by
    refine basePrice_nine x v _ hx (fun t ht => ?_) fun c hc hv => ?_
    · rw [Finset.mem_filter] at ht; exact ⟨hF t ht.1, ht.2⟩
    · obtain ⟨t, ht, hmiss⟩ := h c hc
      exact ⟨t, by simpa using ⟨ht, fun hvt => hmiss v hvt hv⟩, hmiss⟩
  have := Finset.card_filter_add_card_filter_not (s := F) (fun t => v ∈ t)
  omega

open Classical in
/-- **Eleven bases are flat**: in an uncolourable list of eleven bases every ray lies in at most two of them. -/
theorem eleven_flat (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : Uncolourable x F) (h11 : F.card = 11) (v : V) :
    (F.filter fun t => v ∈ t).card ≤ 2 := by
  have := members_le hx hF h v
  omega

/-- The same for a Kochen-Specker system with all its bases. -/
theorem through_le [Fintype V] (h : IsKS x) (v : V) : (Cutting.through x v).card + 9 ≤ (Cutting.bases x).card :=
  Cutting.through_le basePrice_nine h v

end NineRequired
