import TwoOmitted.Basic
import TriangleRules.FrameGraph

/-!
# The hypothesis `Family` holds for rays in space
-/

namespace TwoOmitted

open Classical
open TriangleRules (IsEmbedding cross E)

/-- **Different rays in space**, all bases consisting of three rays pairwise at right angles: `Family` holds. -/
theorem family_of_rays {V : Type} {G : SimpleGraph V} {B : Finset (Finset V)} {x : V → E} (hx : IsEmbedding G x)
    (hB : ∀ t ∈ B, G.IsNClique 3 t) : Family G B := by
  refine ⟨hB, fun u v w w' uv uw vw uw' vw' => ?_⟩
  by_contra n
  have hn : cross (x u) (x v) ≠ 0 := fun h => by
    obtain ⟨r, hr⟩ := TriangleRules.parallel_of_cross (hx.ne_zero u) h
    exact hx.not_parallel u v uv.ne r hr
  obtain ⟨r, hr⟩ := TriangleRules.along_cross (hx.orth _ _ uw) (hx.orth _ _ vw) hn
  obtain ⟨s, hs⟩ := TriangleRules.along_cross (hx.orth _ _ uw') (hx.orth _ _ vw') hn
  have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero w (by simpa using hr)
  refine hx.not_parallel w w' n (s * r⁻¹) ?_
  rw [hr, hs, smul_smul]; congr 1; field_simp

end TwoOmitted
