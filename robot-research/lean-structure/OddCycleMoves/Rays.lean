import OddCycleMoves.Main
import LooseFull.Family

/-! # Real rays -/

open scoped Classical InnerProductSpace
open Finset TriangleRules
open TwoThreefold (bases)

namespace OddCycleMoves

/-- **The systems of 107g from rays**: different rays without a colouring, each in a base; `orthGraph x` is the graph of all right angles, `bases` all its triangles. -/
theorem sys_of_rays {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) : Sys (orthGraph x) (bases (orthGraph x)) where
  clique t ht := ⟨LooseFull.base_card ht, fun _ hv _ hw n => LooseFull.base_adj ht hv hw n⟩
  all a b c h1 h2 h3 := ⟨{a, b, c}, SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h3, h2⟩), by simp, by simp, by simp⟩
  sq a b c d ac bd h1 h2 h3 h4 := bd (LooseFull.one_normal h ac h1 h4.symm h2.symm h3)
  covered := cov
  none := by
    rintro ⟨S, i, m⟩
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, hu, hv, hw⟩ := h.uncolourable (fun z => z ∈ S) fun v hv w hw n o => i v hv w hw ⟨n, o⟩
    obtain ⟨z, zS, zt⟩ := m {u, v, w} (SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨uv, o1⟩, ⟨uw, o2⟩, ⟨vw, o3⟩⟩))
    simp only [mem_insert, mem_singleton] at zt
    rcases zt with rfl | rfl | rfl
    exacts [hu zS, hv zS, hw zS]

end OddCycleMoves
