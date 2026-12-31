import ThreeForced.ThirtyOne

/-!
# Main theorems

`main_055d`: 055d (at most 30 rays), from 037b and 057d.   `main_055f`: 055f (at most 31 rays), from 037b and 057e.
`deleted_impossible`: the form for later texts (057o): any family of ten bases on at most 28 rays with three such forced rays, wherever it comes from.
Proved on the way without a hypothesis: `rest_of_private` (section 1), `three_winners` (section 2), `count_main_of` (sections 3, 4), `cover_false`, `cover_one`
(055f, section 2).
-/

open Classical TriangleRules

namespace ThreeForced

open EndPrices

/-- **055d**: a Kochen-Specker system of at most 30 rays with exactly eleven bases: every base of three private rays has a ray of degree at least four. -/
theorem main_055d (h037b : TypeCosts.ForcedOneNeeds 23) (h057d : PentagonCut.ForcedPair 27) : NoCubicBase 30 := noCubicBase_30 h037b h057d

/-- **055f**: the same through 31 rays. -/
theorem main_055f (h037b : TypeCosts.ForcedOneNeeds 23) (h057e : PentagonCut.ForcedPair 28) : NoCubicBase 31 := noCubicBase_31 h037b h057e

/-- **The family of ten bases alone**: three different rays that are 1 in every colouring cannot be at right angles to the three members of one orthonormal
base (one each), on at most 28 rays, if the bounds of 031 for `k` hold. -/
theorem deleted_impossible {W : Type} [Fintype W] {y : W → E} {e : Fin 3 → E} {z : Fin 3 → W} (h037b : TypeCosts.ForcedOneNeeds 23)
    (h057e : PentagonCut.ForcedPair 28) (hn : Fintype.card W ≤ 28) : ¬Deleted y e z := fun D => D.not_28 h037b h057e hn

/-- In terms of a base: some ray has two extra neighbours. -/
theorem two_extra {N : ℕ} (H : NoCubicBase N) {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (hn : Fintype.card V ≤ N) (h11 : (bases (orthGraph x)).card = 11)
    {t : Finset V} (ht : t ∈ bases (orthGraph x)) (hp : ∀ v ∈ t, numBases (orthGraph x) v = 1) : ∃ v ∈ t, 2 ≤ mm (orthGraph x) v := by
  obtain ⟨v, hv, h4⟩ := H x h hn h11 t ht hp
  have := degree_eq (TurnsHarmonic.noSq (x := x) ⟨h.ne_zero, h.not_parallel⟩) v
  rw [hp v hv] at this
  exact ⟨v, hv, by omega⟩

end ThreeForced
