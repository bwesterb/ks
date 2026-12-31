import UnavoidablePairs.Nine
import EightOutsiders.Examples

/-!
# Controls

The ray systems are those of `EightOutsiders.Examples.sharp`: `k` disjoint bases of outsiders, each outsider with its own neighbour in `Q`.
-/

open Classical TriangleRules EightOutsiders

namespace UnavoidablePairs.Examples

/-- If `r` omissions never suffice, the colourings of `Q` that do not extend are a family that omits any `r` vertices together. -/
lemma family_of {V : Type} {G : SimpleGraph V} {Q : Set V} {r : ℕ} (h : ∀ S ⊆ Q, S.encard < (r + 1 : ℕ) → ¬AllExtend G Q S) :
    Family G Q r {c | IsColouring G Q c ∧ ¬∃ d, IsColouring G Set.univ d ∧ d ∩ Q = c} := by
  refine ⟨fun c hc => hc.1, fun X hX hc => ?_, fun c hc => hc.2⟩
  by_contra hn
  refine h X hX (lt_of_le_of_lt hc (by exact_mod_cast Nat.lt_succ_self r)) fun c hcol hd => by_contra fun he => hn ⟨c, ⟨hcol, he⟩, hd⟩

/-- **The hypotheses of the theorems for at most eight outsiders can be met** (six outsiders, rays in space, all real coordinates allowed). -/
theorem six_met : ∃ (V : Type) (x : V → E) (Q : Set V) (F : Set (Set V)), BowTies.IsRays x ∧ ClosedPerp x Q ∧ Family (orthGraph x) Q 1 F ∧
    Peeled (orthGraph x) Q ∧ Qᶜ.encard = 6 ∧ ∀ v ∈ Q, Over ⊤ (x v) := by
  obtain ⟨V, x, Q, hx, hQ, _, h6, hn⟩ := EightOutsiders.Examples.sharp 2 (by norm_num) (by norm_num)
  have h4 := noFourCycle_rays hx
  have h1 := oneNeighbour_closed hQ
  have hF := family_of (r := 1) hn
  refine ⟨V, x, Q, _, hx, hQ, hF, ?_, by exact_mod_cast h6, fun v _ => over_iff.2 ⟨hx.1 v, 1, one_ne_zero, fun i => Subfield.mem_top _⟩⟩
  exact (peeled_or_of (n := 5) (s := 1) (fun W G' Q' a b c => (EightOutsiders.main W G' Q' a b).2.1 (by exact_mod_cast c)) h4 h1 (by rw [h6])).resolve_right
    fun h => no_suffice hF h

/-- **The hypotheses of the theorems for nine outsiders can be met**, and two omissions do not suffice there: three is the right number. -/
theorem nine_met : ∃ (V : Type) (x : V → E) (Q : Set V) (F : Set (Set V)), BowTies.IsRays x ∧ ClosedPerp x Q ∧ Family (orthGraph x) Q 2 F ∧
    Qᶜ.encard = 9 ∧ (∀ v ∈ Q, Over ⊤ (x v)) ∧ ¬Suffice (orthGraph x) Q 2 := by
  obtain ⟨V, x, Q, hx, hQ, _, h9, hn⟩ := EightOutsiders.Examples.sharp 3 (by norm_num) (by norm_num)
  have hF := family_of (r := 2) hn
  exact ⟨V, x, Q, _, hx, hQ, hF, by exact_mod_cast h9, fun v _ => over_iff.2 ⟨hx.1 v, 1, one_ne_zero, fun i => Subfield.mem_top _⟩, fun h => no_suffice hF h⟩

/-- **The omissions are needed**: a (nonempty) family of colourings that do not extend, without the assumption that every vertex of `Q` is omitted by some
member: three outsiders are possible, so "at least six" fails. -/
theorem omission_needed : ∃ (V : Type) (G : SimpleGraph V) (Q : Set V) (F : Set (Set V)), NoFourCycle G ∧ OneNeighbour G Q ∧ Family G Q 0 F ∧ Qᶜ.encard = 3 := by
  obtain ⟨V, x, Q, hx, hQ, _, h3, hn⟩ := EightOutsiders.Examples.sharp 1 (by norm_num) (by norm_num)
  exact ⟨V, _, Q, _, noFourCycle_rays hx, oneNeighbour_closed hQ, family_of (r := 0) hn, by exact_mod_cast h3⟩

/-- **Single omissions are not enough at nine**: with six outsiders there is a family that omits any single vertex, but none that omits any two. -/
theorem two_needed : ∃ (V : Type) (G : SimpleGraph V) (Q : Set V) (F : Set (Set V)), NoFourCycle G ∧ OneNeighbour G Q ∧ Family G Q 1 F ∧ Qᶜ.encard = 6 ∧
    ¬∃ F', Family G Q 2 F' := by
  obtain ⟨V, x, Q, F, hx, hQ, hF, _, h6, _⟩ := six_met
  refine ⟨V, _, Q, F, noFourCycle_rays hx, oneNeighbour_closed hQ, hF, h6, ?_⟩
  rintro ⟨F', hF'⟩
  exact no_suffice hF' ((EightOutsiders.main V _ Q (noFourCycle_rays hx) (oneNeighbour_closed hQ)).1 (by rw [h6]; norm_num))

end UnavoidablePairs.Examples
