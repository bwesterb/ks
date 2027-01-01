import SmallThreeColours.Order12
import ThreeColours.Examples

/-! # Controls: the checks fail when something is left out; the bound 16 and the coverage are needed -/

open CoveredGraphs

namespace SmallThreeColours.Examples

/-- The code of the only graph on twelve vertices in the list that is not three-colourable, 21 edges. -/
def twelve : ℕ := 0x2a815490a606861491884448a105203010c2
/-- Its refutation. -/
def proof : ℕ := 0x1020ca29905431760020e041d42197b91536ea22e4c4c3b981172ed4a12cc082b750b504149bd410752a4f4c81d9a3b00646d302244193544aa43952ec02441d04c08106972610dbdc98b7750209ecd13a190a640c0d1d80323013d4000204

theorem twelve_refuted : refuted 12 twelve proof = true := by decide +kernel
/-- **Control**: without the edge 0 1 the same refutation fails. -/
theorem edge_needed : refuted 12 0x2a815490a606861491884448a105203000c0 proof = false := by decide +kernel
/-- **Control**: with nothing in the certificate there is no refutation. -/
theorem empty_certificate : refuted 12 twelve 0 = false := by decide +kernel
/-- **Control**: the states of twelve vertices are not closed when the list to land in is empty. -/
theorem list_needed : Order12.B.all (ok 12 .leaf (List.range 12) (keys 12)) = false := by rw [← Fast.all_eq]; decide +kernel
/-- **Control**: the graphs made of triangles must be in the list of states. -/
theorem start_needed : Order12.A.all (okA 12 Order12.A .leaf) = false := by decide +kernel

/-- **Seventeen rays**: the search leaves something there, so 16 is the largest number. -/
theorem sixteen_sharp : ¬∀ (V : Type) [Fintype V] (x : V → TriangleRules.E), SevenAndThree.RealRays x → ThreeColours.Covered (TriangleRules.orthGraph x) → Fintype.card V ≤ 17 →
    (TriangleRules.orthGraph x).Colorable 3 := ThreeColours.sixteen_sharp

end SmallThreeColours.Examples
