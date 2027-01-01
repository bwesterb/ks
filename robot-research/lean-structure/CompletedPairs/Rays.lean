import CompletedPairs.Match
import LooseFull.Family

/-! # Real rays -/

open scoped Classical InnerProductSpace
open Finset TriangleRules
open TwoThreefold (bases)

namespace CompletedPairs

/-- **Ray-critical systems of real rays** satisfy everything used: `orthGraph x` is the graph of all right angles, `bases` all its triangles. -/
theorem of_rays {V : Type} [Fintype V] {x : V → E} (h : OneCut.RayCritical x) : Sys (orthGraph x) (bases (orthGraph x)) ∧ Critical (orthGraph x) (bases (orthGraph x)) := by
  have tri : ∀ a b c, (orthGraph x).Adj a b → (orthGraph x).Adj b c → (orthGraph x).Adj a c → {a, b, c} ∈ bases (orthGraph x) := fun a b c h1 h2 h3 =>
    SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h3, h2⟩)
  have none : ¬∃ S, Colouring (orthGraph x) (bases (orthGraph x)) S := by
    rintro ⟨S, i, m⟩
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, hu, hv, hw⟩ := h.ks.uncolourable (fun z => z ∈ S) fun v hv w hw n o => i v hv w hw ⟨n, o⟩
    obtain ⟨z, zS, zt⟩ := m {u, v, w} (tri u v w ⟨uv, o1⟩ ⟨vw, o3⟩ ⟨uw, o2⟩)
    simp only [mem_insert, mem_singleton] at zt
    rcases zt with rfl | rfl | rfl
    exacts [hu zS, hv zS, hw zS]
  have crit : Critical (orthGraph x) (bases (orthGraph x)) := ⟨none, fun v => by
    obtain ⟨c, h0, h1, h2⟩ := h.needed v
    refine ⟨univ.filter fun a => a ≠ v ∧ c a, fun k => (mem_filter.1 k).2.1 rfl, fun a ha b hb => h1 a (mem_filter.1 ha).2.2 b (mem_filter.1 hb).2.2, fun t ht vt => ?_⟩
    obtain ⟨u, hu, uc⟩ := h2 t ht vt
    exact ⟨u, mem_filter.2 ⟨mem_univ _, fun e => vt (e ▸ hu), uc⟩, hu⟩⟩
  refine ⟨⟨fun t ht => ⟨LooseFull.base_card ht, fun _ hv _ hw n => LooseFull.base_adj ht hv hw n⟩, fun a b c h1 h2 h3 => ⟨{a, b, c}, tri a b c h1 h2 h3, by simp, by simp, by simp⟩,
    fun a b c d ac bd h1 h2 h3 h4 => bd (LooseFull.one_normal h.ks ac h1 h4.symm h2.symm h3), fun v => ?_⟩, crit⟩
  obtain ⟨t, ht⟩ := card_pos.1 (crit.covered v)
  exact ⟨t, mem_filter.1 ht⟩

end CompletedPairs
