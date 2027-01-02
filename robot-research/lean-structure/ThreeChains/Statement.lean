import FieldRecovered.Statement
import LooseFull.Family

/-!
# Counting the three chains eliminates the sign loss through 29 (math-model 107l): statements

`interiors x S F`, `RayCritical x`, `IsOneFailure`, `reached`, `cosField` (`K`), `partField` (`L`): as in `FieldRecovered.Statement` (107k).  `bases G`: all geometric bases.
-/

open TriangleRules OneFailure
open TwoThreefold (bases)

namespace ThreeChains

/-- **The theorem of 107l.** -/
def Theorem107l : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V), OneCut.RayCritical x → Fintype.card V ≤ 31 → IsOneFailure (orthGraph x) S F →
  SevenPairs.reached x S = Set.univ → (FieldRecovered.interiors x S F).Nonempty → CosineField.cosField x ≠ LinearRelations.partField x S →
  (bases (orthGraph x)).card + (FieldRecovered.interiors x S F).ncard + 15 ≤ Fintype.card V ∧ 23 + 2 * (FieldRecovered.interiors x S F).ncard ≤ Fintype.card V ∧
  2 ≤ (FieldRecovered.interiors x S F).ncard ∧ (FieldRecovered.interiors x S F).ncard ≤ 4

/-- **056x**: a family without a colouring has at least twelve bases through 30 rays. -/
def TwelveBases : Prop := ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → 12 ≤ (bases (orthGraph x)).card

end ThreeChains
