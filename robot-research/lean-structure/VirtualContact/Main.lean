import VirtualContact.TwentySeven
import ThreeForced.Main

/-!
# Main theorems

`any_ten`, `all_ten`: the two assertions of 057d, without a hypothesis.   `forcedPair_27`: the same in the form that `PentagonCut` and `ThreeForced` ask for.
`noCubicBase_30`: 055d with 037b as the only hypothesis left.   `connected_31`: the consequence for pentagons on twelve bases (the three hypotheses are the
computations of 055 and 055b, as in `PentagonCut`).   `list_27`, `far_four`, `total27`, `core_term` are used on the way and hold in more generality.
-/

open TriangleRules Exchange Cutting

namespace VirtualContact

open PentagonCut (ColoursList ForcedAt)

/-- 036: ten bases always have a colouring. -/
theorem colours_ten {V : Type} {x : V → E} {F : Finset (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : F.card ≤ 10) :
    ∃ s, ColoursList x F s := by
  by_contra hn
  refine TenRequired.ten_graph (orthGraph x) x F hx.ne_zero (fun _ _ k => k.2) hF h fun c hc => ?_
  by_contra hcon
  push Not at hcon
  exact hn ⟨c, fun p hp q hq hne h => hc p hp q hq ⟨hne, h⟩, hcon⟩

/-- **057d, first assertion.** -/
theorem any_ten : AnyTen := fun _ _ _ _ _ _ hx hF h10 fa fb hab h => list_27 hx hF h10 (colours_ten hx hF h10.le) hab fa fb h

/-- **057d, second assertion.** -/
theorem all_ten : AllTen := fun _ _ _ _ _ hx h10 fa fb hab h =>
  all_28 hx h10 (colours_ten hx (fun _ ht => PentagonCut.mem_bases.1 ht) h10.le) hab fa fb h

/-- **The hypothesis `ForcedPair 27` of 055d** (and with it `ForcedPair 26` of 055c) is a theorem. -/
theorem forcedPair_27 : PentagonCut.ForcedPair 27 := by
  intro V _ x a b hx hV h10 _ hab fa fb
  by_contra h
  have h1 := all_ten V x a b hx h10 fa fb hab (not_lt.1 h)
  have h2 := Set.ncard_le_ncard (Set.subset_univ (used (Cutting.bases x))) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h2
  omega

/-- **055d, now only from 037b**: a Kochen-Specker system of at most 30 rays with exactly eleven bases: every base of three private rays has a ray of degree
at least four. -/
theorem noCubicBase_30 (h037b : TypeCosts.ForcedOneNeeds 23) : ThreeForced.NoCubicBase 30 := ThreeForced.main_055d h037b forcedPair_27

/-- **055c through 31 rays**: a ray-critical family with exactly twelve bases and at most 31 rays: deleting the five rays of a pentagon leaves a connected graph. -/
theorem connected_31 (hS : PentagonCut.SixSingleton) (h3 : PentagonCut.ThreeTriangles) (hT : PentagonCut.TwelveSearch) {V : Type} [Fintype V] {x : V → E}
    {c : Fin 5 → V} (hK : PentagonCut.RayCritical x) (hc : PentagonCut.IsPentagon x c) (h12 : (Cutting.bases x).card = 12) (hV : Fintype.card V ≤ 31) :
    (PentagonCut.rest x c).Connected :=
  PentagonCut.connected_of_forcedPair PentagonCut.sixBases hS h3 hT forcedPair_27 hK hc h12 hV

end VirtualContact
