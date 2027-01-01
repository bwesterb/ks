import LooseFull.Main
import PathsAndCycle.Shape

/-!
# Three paths and at most one cycle (094c)
-/

open Classical Finset TriangleRules
open TwoThreefold (bases)
namespace PathsAndCycle
open LooseFull

variable {W : Type} [Fintype W] {Γ : SimpleGraph W}

/-- **094c §1, which root**: if no two full vertices are joined and one of them has no neighbour of
degree one, its profile is 111, and this is a greatest one. -/
theorem max_111 (h3 : ∀ v, Γ.degree v ≤ 3) (hI : ∀ v w, Γ.degree v = 3 → Γ.degree w = 3 → ¬Γ.Adj v w)
    {v : W} (hv : Γ.degree v = 3) (hn : ∀ w, Γ.Adj v w → Γ.degree w ≠ 1) :
    prof Γ v = [1,1,1] ∧ IsMax Γ v := by
  have dig : ∀ u, Γ.degree u = 3 → ∀ n ∈ prof Γ u, ∃ w, Γ.Adj u w ∧ Γ.degree w - 1 = n := by
    intro u _ n hn
    rw [← Multiset.mem_coe, prof_coe, Multiset.mem_map] at hn
    obtain ⟨w, hw, e⟩ := hn
    exact ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).1 hw, e⟩
  have pos : ∀ u w, Γ.Adj u w → 0 < Γ.degree w := fun u w h => (Γ.degree_pos_iff_exists_adj w).2 ⟨u, h.symm⟩
  have le1 : ∀ u, Γ.degree u = 3 → ∀ n ∈ prof Γ u, n ≤ 1 := by
    intro u hu n hn
    obtain ⟨w, hw, rfl⟩ := dig u hu n hn
    have := h3 w; have := hI u w hu; have : Γ.degree w ≠ 3 := fun h => this h hw
    omega
  have e1 : ∀ n ∈ prof Γ v, 1 ≤ n := by
    intro n h
    obtain ⟨w, hw, rfl⟩ := dig v hv n h
    have := hn w hw; have := pos v w hw; omega
  have hp : prof Γ v = [1,1,1] := by
    have h1 := le1 v hv
    have key : ∀ p ∈ profiles, (∀ n ∈ p, n ≤ 1) → (∀ n ∈ p, 1 ≤ n) → p = [1,1,1] := by decide
    exact key _ (prof_mem h3 hv) h1 e1
  refine ⟨hp, hv, fun w hw => ?_⟩
  have key : ∀ p ∈ profiles, (∀ n ∈ p, n ≤ 1) → rank p ≤ rank [1,1,1] := by decide
  rw [hp]; exact key _ (prof_mem h3 hw) (le1 w hw)

theorem flat_apart (H : ThirteenBases) (C : Cost046f) (R : Runs094) (R' : Runs094b) {V : Type} [Fintype V]
    {x : V → E} (h : Flat x) (s t : Bas (orthGraph x)) (hs : (bg (orthGraph x)).degree s = 3)
    (ht : (bg (orthGraph x)).degree t = 3) : ¬(bg (orthGraph x)).Adj s t := by
  rintro ⟨hne, v, a, b⟩
  exact disjoint_left.1 (fullDisjoint H C R R' V x h s.1 t.1 s.2 t.2 (fun e => hne (Subtype.ext e))
    ((h.full_iff s).1 hs) ((h.full_iff t).1 ht)) a b

/-- **094c §1**: every full base has a neighbour of degree one. -/
theorem fullHasPendant (H : ThirteenBases) (C : Cost046f) (R : Runs094) (R' : Runs094b) (R'' : Run094c) :
    FullHasPendant := by
  intro V _ x h F hF
  by_contra hno
  push Not at hno
  obtain ⟨e, hm⟩ := max_111 h.le_three (flat_apart H C R R' h) ((h.full_iff F).2 hF) hno
  have hl := atMostTwoLoose H C R V x h
  rw [← h.numLoose] at hl
  exact R'' x (h.critical H) h F hm e (by omega)

/-- **094c §2**: the shape. -/
theorem threePathsOneCycle (H : ThirteenBases) (C : Cost046f) (R : Runs094) (R' : Runs094b) (R'' : Run094c) :
    ThreePathsOneCycle := by
  intro V _ x h
  refine ⟨?_, fun g hg => ?_⟩
  · have : ∀ F, ∃ B, (bg (orthGraph x)).degree F = 3 →
        (bg (orthGraph x)).Adj F B ∧ (bg (orthGraph x)).degree B = 1 := fun F => by
      by_cases hF : (bg (orthGraph x)).degree F = 3
      · obtain ⟨B, hB⟩ := fullHasPendant H C R R' R'' V x h F ((h.full_iff F).1 hF)
        exact ⟨B, fun _ => hB⟩
      · exact ⟨F, fun h => absurd h hF⟩
    choose g hg using this
    exact ⟨g, hg⟩
  · have hl := atMostTwoLoose H C R V x h
    rw [← h.numLoose] at hl
    exact shape h.le_three h.card_bas h.sum_degree (bg_triangle h.thin h.once_or_twice)
      (bg_square h.thin h.once_or_twice) hl (flat_apart H C R R' h) hg

end PathsAndCycle
