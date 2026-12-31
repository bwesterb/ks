import ForcedTwentyEight.Statement
import ForcedTwentyEight.Case
import VirtualContact.Main
import ThreeForced.Main
import LowOverlap.Main

/-!
# Main theorems (math-model 057e, sections 4 to 6)

`atLeast29`, `forcedPair_28`: without a hypothesis.  Consequences, each with the hypotheses that are left: `noCubicBase_31` (055f, from 037b), `connected_32`
(055c through 32 rays), `forcedPair_all`, `tenBases`, `twelveConnected` (057j, from the uniqueness of the pattern of eight bases).
-/

open TriangleRules Exchange Cutting

namespace ForcedTwentyEight

open VirtualContact (Pair exists_pair colours_ten all_ten)

/-- **057e**: ten bases that force two rays with `|cos| ≤ 1/3` contain at least 29 rays. -/
theorem atLeast29 : AtLeast29 := by
  intro V _ x a b hx h10 hab fa fb low
  have h28 : 28 ≤ {v | ∃ t ∈ Cutting.bases x, v ∈ t}.ncard := all_ten V x a b hx h10 fa fb hab low
  by_contra hn
  obtain ⟨W, _, y, L, a', b', P, hW, ga, gb, -, full⟩ := exists_pair hx (fun _ ht => PentagonCut.mem_bases.1 ht) h10
    (colours_ten hx (fun _ ht => PentagonCut.mem_bases.1 ht) h10.le) hab fa fb low
  have hW : Fintype.card W = {v | ∃ t ∈ Cutting.bases x, v ∈ t}.ncard := hW
  classical
  have e : L = EndPrices.bases (orthGraph y) := by
    ext t
    exact ⟨fun ht => EndPrices.mem_bases.2 (P.base t ht), fun ht => full (fun t ht => PentagonCut.mem_bases.2 ht) t (EndPrices.mem_bases.1 ht)⟩
  subst e
  exact no_pair P (by omega) ga gb

/-- **The hypothesis `ForcedPair 28` of 055f and 057j** is a theorem. -/
theorem forcedPair_28 : PentagonCut.ForcedPair 28 := by
  intro V _ x a b hx hV h10 _ hab fa fb
  by_contra h
  have h1 := atLeast29 V x a b hx h10 hab fa fb (not_lt.1 h)
  have h2 := Set.ncard_le_ncard (Set.subset_univ {v | ∃ t ∈ Cutting.bases x, v ∈ t}) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h2
  omega

/-- **055f, now only from 037b**: a Kochen-Specker system of at most 31 rays with exactly eleven bases: every base of three private rays has a ray of degree
at least four. -/
theorem noCubicBase_31 (h037b : TypeCosts.ForcedOneNeeds 23) : ThreeForced.NoCubicBase 31 := ThreeForced.main_055f h037b forcedPair_28

/-- **055c through 32 rays**: a ray-critical family with exactly twelve bases and at most 32 rays: deleting the five rays of a pentagon leaves a connected graph. -/
theorem connected_32 (hS : PentagonCut.SixSingleton) (h3 : PentagonCut.ThreeTriangles) (hT : PentagonCut.TwelveSearch) {V : Type} [Fintype V] {x : V → E}
    {c : Fin 5 → V} (hK : PentagonCut.RayCritical x) (hc : PentagonCut.IsPentagon x c) (h12 : (Cutting.bases x).card = 12) (hV : Fintype.card V ≤ 32) :
    (PentagonCut.rest x c).Connected :=
  PentagonCut.connected_of_forcedPair PentagonCut.sixBases hS h3 hT forcedPair_28 hK hc h12 hV

/-- **057j, for every number of rays, only from the uniqueness of the pattern of eight bases** (057i, section 2). -/
theorem forcedPair_all (hU : AlmostAllContacts.EightUnique) (N : ℕ) : PentagonCut.ForcedPair N := LowOverlap.forcedPair forcedPair_28 hU N

/-- The same as the theorem of 057j. -/
theorem tenBases (hU : AlmostAllContacts.EightUnique) : LowOverlap.TenBases := LowOverlap.tenBases forcedPair_28 hU

/-- **The corollary of 057j**; `hS`, `h3`, `hT` are the searches of 055 and 055b. -/
theorem twelveConnected (hU : AlmostAllContacts.EightUnique) (hS : PentagonCut.SixSingleton) (h3 : PentagonCut.ThreeTriangles)
    (hT : PentagonCut.TwelveSearch) : LowOverlap.TwelveConnected := LowOverlap.twelveConnected forcedPair_28 hU hS h3 hT

end ForcedTwentyEight
