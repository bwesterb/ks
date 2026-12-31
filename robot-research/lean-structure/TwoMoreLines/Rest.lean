import TwoMoreLines.Lines
import AngleTables.Main
import ManyMates.Main

/-!
# The two theorems, the second from the table of 040d

The lower bounds for `E`: 35 for two disjoint edges (042c, `AngleTables.extraPairs`), 33 for the path (040d, `ManyMates.extraPairs_rest`).
`HighRows.lean` proves the rows `PrivateRest` that the second one still assumes; `Main.lean` has the final statements.
-/

open Classical TriangleRules

namespace TwoMoreLines

open EndPrices
open ThreeLoose (numExtra)
open EndpointCaps (numWith)

variable {V : Type} [Fintype V] {x : V → E} {c : Fin 4 → V}

/-- **056i**: the hypothesis is the bound of 057f. -/
theorem twoEdges_false (hC : ContactBound 9 32) (S : Covered11 x) (L : Labelled x twoEdges c) : False := by
  have h1 := L.extra_le outer_twoEdges S hC
  have h2 := L.numWith_eq S
  simp only [degrees_twoEdges, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have T : TurnsHarmonic.Eleven x 2 := by
    refine ⟨S.ks, S.flat, S.eleven, fun v hv => ?_, by omega⟩
    obtain ⟨i, rfl⟩ := (L.shared v).1 hv
    rw [L.zz_eq, degrees_twoEdges]
  have := ((AngleTables.extraPairs x 2 T).1 (L.card_rays S)).2.2 rfl
  omega

/-- **056h** from the rows of the table of 040d.  The hypothesis is the bound of 057i. -/
theorem path4_false_of (hP : ManyMates.PrivateRest) (hC : ContactBound 9 30) (S : Covered11 x) (L : Labelled x path4 c) : False := by
  have h1 := L.extra_le outer_path4 S hC
  have h2 := L.numWith_eq S
  have h3 := L.no_three path4_no_triangle
  rw [degrees_path4] at h2
  have := ((ManyMates.extraPairs_rest hP x ⟨S.ks, S.flat, S.eleven⟩).1 (L.card_rays S)).2.2.1 h3 (by omega)
  omega

end TwoMoreLines
