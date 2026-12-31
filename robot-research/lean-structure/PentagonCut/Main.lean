import PentagonCut.Incidence

/-!
# Deleting the vertices of a pentagon (math-model 055, 055b, 055c): main theorems

Hypotheses that stand for computations: `SixSingleton` (055, section 5); `ThreeTriangles`, `TwelveSearch` (055b); `PairCount` (055c, sections 2 to 5);
`TypeCosts.ForcedOneNeeds 23` is 037b.  The table of 055, section 4 (`typeTable`) and the case six and six of 055b (`six_six`) are proved.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut

variable {V : Type} [Fintype V] {x : V → E} {c : Fin 5 → V}

/-- **055**: a ray-critical family with exactly eleven bases stays connected if the five rays of a pentagon are deleted. -/
theorem pentagon_eleven (hS : SixSingleton) (hK : RayCritical x) (h11 : (bases x).card = 11) (hc : IsPentagon x c) : (rest x c).Connected :=
  eleven sixBases hS hK h11 hc

/-- **055, for any number of bases**: a cut never has a side with fewer than two bases; if one side has two, the other forces two nonconsecutive rays
of the pentagon to 1 and has at least ten. -/
theorem cut_sides (hK : RayCritical x) {A B : Set V} (h : IsCut x c A B) (hc : IsPentagon x c) : 2 ≤ (side x c A).card ∧
    ((side x c A).card = 2 → 10 ≤ (side x c B).card ∧
      ∃ i, ∀ s, NoRightAngle x s → (∀ t ∈ side x c B, ∃ a ∈ t, a ∈ s) → c i ∈ s ∧ c (i + 2) ∈ s) := by
  classical
  refine ⟨h.two_le hK hc, fun h2 => ?_⟩
  obtain ⟨i, U, W, u, w, p, q, -, only, ten⟩ := h.two_forces hK hc h2
  refine ⟨ten, i, fun s s1 s2 => ?_⟩
  have := only (Finset.univ.filter fun i => c i ∈ s) ⟨s, s1, s2, fun i => by simp⟩
  have a1 : i ∈ Finset.univ.filter fun i => c i ∈ s := by rw [this]; simp
  have a2 : i + 2 ∈ Finset.univ.filter fun i => c i ∈ s := by rw [this]; simp
  exact ⟨(Finset.mem_filter.1 a1).2, (Finset.mem_filter.1 a2).2⟩

/-- **055b**: exactly twelve bases, and deleting a pentagon disconnects: two components, two and ten bases, Clifton's gadget on two rays of the pentagon
with `|cos| ≤ 1/3`, the small component has six or four rays (`TwelveCut`). -/
theorem pentagon_twelve (hS : SixSingleton) (h3 : ThreeTriangles) (hT : TwelveSearch) (hK : RayCritical x) (h12 : (bases x).card = 12)
    (hc : IsPentagon x c) : (rest x c).Connected ∨ ∃ A B i t₁ t₂, TwelveCut x c A B i t₁ t₂ :=
  or_iff_not_imp_left.2 (twelve sixBases hS h3 hT hK hc h12)

/-- **055c, Theorem**: exactly twelve bases and at most thirty rays: deleting a pentagon leaves a connected graph. -/
theorem pentagon_thirty (hS : SixSingleton) (h3 : ThreeTriangles) (hT : TwelveSearch) (h23 : TypeCosts.ForcedOneNeeds 23) (hC : PairCount)
    (hK : RayCritical x) (h12 : (bases x).card = 12) (hV : Fintype.card V ≤ 30) (hc : IsPentagon x c) : (rest x c).Connected :=
  connected_of_forcedPair sixBases hS h3 hT (forcedPair_of_count h23 hC) hK hc h12 hV

end PentagonCut
