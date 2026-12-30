import SevenCaps.Core
import SevenCaps.Data.Tree

/-!
# Seven gaps of bases cannot cover a cap of 45 degrees: main theorems

Math-model 025b, "Seven bases cannot force a zero".  The certificate is not the one of the text: cells are triangles on which
half widths are bounded by straight lines and transport plans are averaged between the corners, so 5,695 cells suffice.
-/

open TriangleRules Exchange CapCircles

namespace SevenCaps

/-- The finite check, evaluated by the kernel. -/
theorem finiteCheck : FiniteCheck law table c0_0_0_0 :=
  ⟨law_ok, table_ok, by rw [lim_eq]; exact c0_0_0_0_ok⟩

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

/-- **Seven gaps never cover.**  If every direction less than 45 degrees from `p` lies in the gap of a base of `F`,
then `F` has at least eight bases.  The bases may contain `p`, share rays, or repeat rays. -/
theorem eight_of_cover {p : E} (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (h : CoversCap x F p) :
    8 ≤ F.card := eight_of_cover_of_check finiteCheck hx hp hF h

/-- The same as an uncovered direction: seven bases leave a direction less than 45 degrees from `p` that is less than 45
degrees from a ray of each of them. -/
theorem uncovered {p : E} (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (h7 : F.card ≤ 7) :
    ∃ u : E, Near u p ∧ ∀ t ∈ F, ∃ a ∈ t, Near u (x a) := by
  by_contra hcon
  push Not at hcon
  have : 8 ≤ F.card := eight_of_cover hx hp hF fun u hu => hcon u hu
  omega

/-- **Math-model 025b.**  Forcing a ray to 0 needs at least eight bases that miss it. -/
theorem basePrice_eight : Cutting.BasePrice 8 := basePrice_eight_of_check finiteCheck

open Classical in
/-- **Uncolourable lists.**  In an uncolourable finite list of `T` bases every ray lies in at most `T - 8` of them. -/
theorem members_le (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : Uncolourable x F) (v : V) :
    (F.filter fun t => v ∈ t).card + 8 ≤ F.card := by
  have h1 : 8 ≤ (F.filter fun t => v ∉ t).card := by
    refine basePrice_eight x v _ hx (fun t ht => ?_) fun c hc hv => ?_
    · rw [Finset.mem_filter] at ht; exact ⟨hF t ht.1, ht.2⟩
    · obtain ⟨t, ht, hmiss⟩ := h c hc
      exact ⟨t, by simpa using ⟨ht, fun hvt => hmiss v hvt hv⟩, hmiss⟩
  have := Finset.card_filter_add_card_filter_not (s := F) (fun t => v ∈ t)
  omega

/-- The same for a Kochen-Specker system with all its bases. -/
theorem through_le [Fintype V] (h : IsKS x) (v : V) : (Cutting.through x v).card + 8 ≤ (Cutting.bases x).card :=
  Cutting.through_le basePrice_eight h v

end SevenCaps
