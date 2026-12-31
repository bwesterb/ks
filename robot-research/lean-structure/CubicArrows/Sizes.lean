import CubicArrows.Equal
import ClosedNeighbourhood.Sizes

/-! # Numbers of rays in the residual system

Here `F` is the list of all bases of a finite set of rays.  The lower bounds that rest on searches enter as hypotheses, with the names of the
earlier libraries: `ForcedOne.OneNeeds 23` (037b), `ClosedNeighbourhood.OneDegree 19` (037), `OneCut.ZeroZeroNeeds 20` (051c),
`ThreeLoose.ZeroNeeds 20` and `ClosedNeighbourhood.ZeroInBaseNeeds 21` (051e). -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets Classical
open ClosedNeighbourhood (basesIn degIn mem_basesIn)

namespace CubicArrows

variable {V : Type} {x : V → E} {F P D : Finset (Finset V)} {S c A : Set V} {a b u v w y z : V}

/-- A colouring of rays that contain the bases of the list `F'` is a colouring of the list. -/
theorem colours_of_col {F' : Finset (Finset V)} (hF : ∀ t ∈ F', IsBase x t) (hA : cover F' ⊆ A) (hc : BowTies.IsColouring x A c) :
    Colours (orthGraph x) F' c := by
  refine ⟨fun a ha b hb k => hc.not_orth a ha b hb k.1 k.2, fun t ht => ?_⟩
  obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := ClosedNeighbourhood.triple_of_isBase (hF t ht)
  have m : ∀ w ∈ ({a, b, d} : Finset V), w ∈ A := fun w hw => hA ⟨_, ht, hw⟩
  rcases ClosedNeighbourhood.col_hit hc (m a (by simp)) (m b (by simp)) (m d (by simp)) ab ad bd with k | k | k
  exacts [⟨a, by simp, k⟩, ⟨b, by simp, k⟩, ⟨d, by simp, k⟩]

variable [Fintype V]

/-- **`V` has exactly the residual bases**, since each deleted base loses a private ray.  (`A`: further rays, but not these private ones.) -/
theorem basesIn_rest (hP : ∀ B ∈ P, ∃ a ∈ B, a ∉ A ∧ ∀ t ∈ bases x, a ∈ t → t = B) :
    basesIn x (cover (bases x \ P) ∪ A) = bases x \ P := by
  ext t
  rw [mem_basesIn, Finset.mem_sdiff, Cutting.mem_bases]
  refine and_congr_right fun ht => ⟨fun h k => ?_, fun h a ha => Or.inl ⟨t, Finset.mem_sdiff.2 ⟨Cutting.mem_bases.2 ht, h⟩, ha⟩⟩
  obtain ⟨a, ha, h1, h2⟩ := hP t k
  rcases h a ha with ⟨s, hs, has⟩ | m
  · rw [Finset.mem_sdiff] at hs; exact hs.2 (h2 s hs.1 has ▸ k)
  · exact h1 m

theorem pred_basesIn : basesIn x (cover (bases x \ pred x (bases x) S)) = bases x \ pred x (bases x) S := by
  have := basesIn_rest (x := x) (P := pred x (bases x) S) (A := ∅) fun B hB => by
    obtain ⟨a, w, s, -⟩ := (mem_pred.1 hB).source; exact ⟨a, s.mem, by simp, s.only⟩
  rwa [Set.union_empty] at this

theorem tree_basesIn (hD : MutualTree x (bases x) D) (hu : u ∈ free x (bases x) D) :
    basesIn x (cover (bases x \ D) ∪ {u}) = bases x \ D := basesIn_rest fun B hB => by
  obtain ⟨a, ha, he⟩ := hD.has_endpoint hB
  obtain ⟨_, _, b, s, _⟩ := endpoint_source (hD.sub hB) ha he
  exact ⟨a, ha, fun e => hu.2 (Set.mem_singleton_iff.1 e ▸ he), s.only⟩

/-- **Section 1: at least 23 residual rays, and at least `19 + d'(z)` for every residual neighbour `z` of `y`.** -/
theorem pred_rays (h : Listed x (bases x)) (hy : y ∈ cover (bases x \ pred x (bases x) {y})) :
    (ForcedOne.OneNeeds 23 → 23 ≤ (cover (bases x \ pred x (bases x) {y})).ncard) ∧
    ∀ z ∈ cover (bases x \ pred x (bases x) {y}), (orthGraph x).Adj y z → ClosedNeighbourhood.OneDegree 19 →
      degIn x (cover (bases x \ pred x (bases x) {y})) z + 19 ≤ (cover (bases x \ pred x (bases x) {y})).ncard := by
  have hr : BowTies.IsRays x := ⟨h.rays.ne_zero, h.rays.not_parallel⟩
  have h1 : OneCut.AllOne x (cover (bases x \ pred x (bases x) {y})) y := fun c hc => pred_forces h (colours_of_col (base_rest h) subset_rfl hc)
  exact ⟨fun h23 => h1.card hr h23 hy, fun z hz k h19 => ClosedNeighbourhood.one_degree h19 hr h1 hy hz k.2⟩

/-- **Section 2: at least twenty rays**, the two targets counted. -/
theorem pair_rays (h : Listed x (bases x)) (hyz : y ≠ z) (h20 : OneCut.ZeroZeroNeeds 20) :
    20 ≤ (cover (bases x \ pred x (bases x) {y, z}) ∪ {y, z}).ncard := by
  have hr : BowTies.IsRays x := ⟨h.rays.ne_zero, h.rays.not_parallel⟩
  refine OneCut.No00.card (a := y) (b := z) (fun c hc => ?_) hr h20 (by simp) (by simp) hyz
  obtain ⟨s, rfl | rfl, hs⟩ := union_forbids h (colours_of_col (base_rest h) Set.subset_union_left hc)
  exacts [Or.inl hs, Or.inr hs]

/-- **Section 3: `|R ∪ {u}| ≥ 20`, and at least 21 if `u` lies in a residual base.** -/
theorem tree_rays (h : Listed x (bases x)) (hD : MutualTree x (bases x) D) (hu : u ∈ free x (bases x) D) :
    (ThreeLoose.ZeroNeeds 20 → 20 ≤ (cover (bases x \ D) ∪ {u}).ncard) ∧
    (ClosedNeighbourhood.ZeroInBaseNeeds 21 → 0 < mult (bases x \ D) u → 21 ≤ (cover (bases x \ D) ∪ {u}).ncard) := by
  have hr : BowTies.IsRays x := ⟨h.rays.ne_zero, h.rays.not_parallel⟩
  have h0 : OneCut.AllZero x (cover (bases x \ D) ∪ {u}) u := fun c hc =>
    free_never h hD hu (colours_of_col (base_rest h) Set.subset_union_left hc)
  refine ⟨fun h20 => h0.card hr h20 (by simp), fun h21 hpos => ?_⟩
  obtain ⟨t, ht, hut⟩ := mult_pos.1 hpos
  obtain ⟨a, b, h1, h2, h3, hm⟩ := triple_at (base_rest h t ht) hut
  have hI := (base_rest h t ht).isClique
  have ha := (hm a).2 (by simp)
  have hb := (hm b).2 (by simp)
  exact ClosedNeighbourhood.zero_in_base h21 hr h0 (by simp) (Or.inl ⟨t, ht, ha⟩) (Or.inl ⟨t, ht, hb⟩) (hI hut ha h1).2 (hI hut hb h2).2 (hI ha hb h3).2

end CubicArrows
