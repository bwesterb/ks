import FrameRings.Rings

/-! # A simple ring of frames that cycles all three axes: main theorems (math-model 060)

`x : V → E` is a Kochen-Specker system (finite or not), `without x v` its graph of right angles without the ray `v`.
The graph lemma of section 3 is `exists_consistent` in `GraphLemma.lean`; the theorems for any graph are in
`Frames.lean`.  The only hypothesis on angles is `HalfTurn` (060b), and only for "more than 180 degrees" and, in the
first version, "at least five turns". -/

open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies

namespace FrameRings

variable {V : Type} {x : V → E}

/-! ### The two versions, for connected systems -/

/-- **Shortest turns (sections 2, 3 and 4).**  An uncolourable system whose graph is connected and stays connected
without the right angles inside any one frame.  For every choice of shortest turns (both directions allowed at 45
degrees) there is a simple ring of frames whose transport moves all three axes.  It turns by at least 135 degrees; with
060b by more than 180 degrees, and then it has at least five turns. -/
theorem ring_of_shortest (hx : IsKS x) (hc : (orthGraph x).Preconnected) (ht : FrameTough (orthGraph x)) (L : Axes x)
    {σ : Links (frameGraph (orthGraph x)) (Fin 3)} (hσ : IsShortest L σ) :
    ∃ n F v, IsRing L.toSlots n F v (fun k => σ.map (F k) (F (k + 1))) ∧
      3 * Real.pi / 4 ≤ L.total n F (fun k => σ.map (F k) (F (k + 1))) ∧
      (HalfTurn → Real.pi < L.total n F (fun k => σ.map (F k) (F (k + 1))) ∧ 5 ≤ n) := by
  have hr := hx.isRays
  obtain ⟨F₀, c, h1, h2⟩ := exists_frame_cycle ((isKS_iff_not_colourable hr).1 hx) hc ht hσ.1
  obtain ⟨n, F, v, h⟩ := ring_of_cycle hσ.1 h1 h2
  refine ⟨n, F, v, h, h.easy, fun hH => ⟨h.half hH hr, h.five_of_short hH hr fun k hk => ?_⟩⟩
  exact hσ.2 _ _ ⟨h.next_ne hk, v k, (h.pivot k hk).1, (h.pivot k hk).2⟩

/-- **Different pivots (section 4).**  In addition no ray cuts the graph.  For all incidence maps there is a simple ring
of frames with different pivots, next pivots at right angles, whose transport moves all three axes.  It has at least
five pivots, every turn is less than 90 degrees, and the total is at least 135 degrees; with 060b more than 180. -/
theorem ring_of_incidence (hx : IsKS x) (h2 : NoCut (orthGraph x)) (ht : FrameTough (orthGraph x)) (L : Axes x)
    {m : V → Frame (orthGraph x) → Equiv.Perm (Fin 3)} (hm : IsIncidence L.toSlots m) :
    ∃ n F v, let β := fun k => (m (v k) (F (k + 1)))⁻¹ * m (v k) (F k)
      IsRing L.toSlots n F v β ∧ (∀ k < n, ∀ l < n, v k = v l → k = l) ∧ 5 ≤ n ∧
      (∀ k, k + 1 < n → Orth x (v k) (v (k + 1))) ∧ (∀ k < n, L.turn (F k) (F (k + 1)) (β k) < Real.pi / 2) ∧
      3 * Real.pi / 4 ≤ L.total n F β ∧ (HalfTurn → Real.pi < L.total n F β) := by
  have hr := hx.isRays
  obtain ⟨p, c, h1, h3⟩ := exists_rayFrame_cycle ((isKS_iff_not_colourable hr).1 hx) (preconnected_of_noCut hx h2) ht h2 hm
  obtain ⟨F₀, c, h1, h3⟩ := start_at_frame h1 h3
  obtain ⟨n, F, v, h, hv⟩ := ring_of_rayFrame_cycle hm h1 h3
  exact ⟨n, F, v, h, hv, (h.five_of_pivots hr hv).1, (h.five_of_pivots hr hv).2, fun k hk => h.turn_lt hr hk, h.easy,
    fun hH => h.half hH hr⟩

/-- **The exact criterion (section 5).**  Rays with the two connectivity assumptions form a Kochen-Specker system
exactly if for ALL incidence maps some simple cycle in the graph of rays and frames moves all three slots. -/
theorem isKS_iff_cycles (hx : IsRays x) (hc : (orthGraph x).Preconnected) (h2 : NoCut (orthGraph x))
    (ht : FrameTough (orthGraph x)) (L : Axes x) :
    IsKS x ↔ ∀ m, IsIncidence L.toSlots m → ∃ (p : V ⊕ Frame (orthGraph x)) (c : (rayFrameGraph (orthGraph x)).Walk p p),
      c.IsCycle ∧ MovesAll ((incidence m).along c) := by
  rw [isKS_iff_not_colourable hx, colourable_iff L.toSlots hc ht h2]
  push Not
  rfl

/-! ### Which systems are connected enough -/

/-- The conclusions of both versions for all numberings of the axes, all shortest turns and all incidence maps. -/
def HasRings (x : V → E) : Prop :=
  ∀ L : Axes x,
    (∀ σ, IsShortest L σ → ∃ n F v, IsRing L.toSlots n F v (fun k => σ.map (F k) (F (k + 1))) ∧
      3 * Real.pi / 4 ≤ L.total n F (fun k => σ.map (F k) (F (k + 1))) ∧
      (HalfTurn → Real.pi < L.total n F (fun k => σ.map (F k) (F (k + 1))) ∧ 5 ≤ n)) ∧
    ∀ m, IsIncidence L.toSlots m → ∃ n F v, let β := fun k => (m (v k) (F (k + 1)))⁻¹ * m (v k) (F k)
      IsRing L.toSlots n F v β ∧ (∀ k < n, ∀ l < n, v k = v l → k = l) ∧ 5 ≤ n ∧
      (∀ k, k + 1 < n → Orth x (v k) (v (k + 1))) ∧ (∀ k < n, L.turn (F k) (F (k + 1)) (β k) < Real.pi / 2) ∧
      3 * Real.pi / 4 ≤ L.total n F β ∧ (HalfTurn → Real.pi < L.total n F β)

/-- **No cut ray, and every ray has a neighbour outside each of its frames: both versions.**  This is weaker than what
the text asks for (connected after deleting a ray and an edge). -/
theorem hasRings_of_noCut (hx : IsKS x) (h2 : NoCut (orthGraph x)) (h3 : LeavesFrames (orthGraph x)) : HasRings x :=
  fun L => ⟨fun _ hσ => ring_of_shortest hx (preconnected_of_noCut hx h2) (frameTough_of_noCut h2 h3) L hσ,
    fun _ hm => ring_of_incidence hx h2 (frameTough_of_noCut h2 h3) L hm⟩

/-- **The hypothesis of the text**: any uncolourable system whose graph is connected after deleting any two edges
(first version). -/
theorem ring_of_two_edges (hx : IsKS x) (h : TwoEdges (orthGraph x)) (L : Axes x)
    {σ : Links (frameGraph (orthGraph x)) (Fin 3)} (hσ : IsShortest L σ) :
    ∃ n F v, IsRing L.toSlots n F v (fun k => σ.map (F k) (F (k + 1))) ∧
      3 * Real.pi / 4 ≤ L.total n F (fun k => σ.map (F k) (F (k + 1))) ∧
      (HalfTurn → Real.pi < L.total n F (fun k => σ.map (F k) (F (k + 1))) ∧ 5 ≤ n) := by
  refine ring_of_shortest hx (fun a b => ?_) (frameTough_of_two_edges h) L hσ
  exact (h s(a, b) s(a, b) a b).mono (deleteEdges_le _)

/-- A ray-critical system in which no ray cuts the graph. -/
theorem hasRings_of_critical [Fintype V] (hx : OneCut.RayCritical x) (h : ∀ v, (OneCut.without x v).Connected) :
    HasRings x :=
  hasRings_of_noCut hx.ks (fun v => (h v).preconnected) (leavesFrames_of_critical hx)

/-- **Every smallest Kochen-Specker system, without any search**: both versions. -/
theorem hasRings_of_smallest [Fintype V] (hx : IsSmallestKS x) : HasRings x :=
  hasRings_of_critical (OneCut.rayCritical_of_smallest hx) (OneCut.connected_of_smallest hx)

/-- **Ray-critical systems with at most 41 rays** (the text: 31), from "a forced 0 needs 20 rays, a forced 1 needs 23". -/
theorem hasRings_41 [Fintype V] (hx : OneCut.RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23)
    (hn : Fintype.card V ≤ 41) : HasRings x :=
  hasRings_of_critical hx (OneCut.connected_41 hx h20 h23 hn)

/-- Ray-critical systems with at most 38 rays, from the search at 15 active rays alone. -/
theorem hasRings_38 [Fintype V] (hx : OneCut.RayCritical x) (h : FifteenActive.Enumeration) (hn : Fintype.card V ≤ 38) :
    HasRings x :=
  hasRings_of_critical hx ((OneCut.from_one_search hx h).1 hn)

end FrameRings
