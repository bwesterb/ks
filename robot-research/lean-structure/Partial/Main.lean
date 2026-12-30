import Partial.Examples
import Partial.Controls

/-! The theorems of `Statement.lean`. -/

open TriangleRules Cutting

namespace Partial.Main

/-! ### 014 -/
theorem moment : Moment := Partial.moment
/-- **The three-ring cut.** -/
theorem three_rings : ThreeRings := threeRings
/-- 128 replaced by 5. -/
theorem three_rings_5 : ThreeRings5 := threeRings5
theorem moment_4 : Moment4 := moment4
theorem three_rings_family : ThreeRingsFamily := threeRingsFamily
theorem three_rings_all : ThreeRingsAll := threeRingsAll

/-! ### 012 -/
/-- Fewer than ten **listed** bases have a colouring: no hypothesis. -/
theorem colour_price : ColourPrice 10 := colourPrice10
theorem selection_exists : SelectionExists := selectionExists
theorem three_blocked : ThreeBlocked := threeBlocked
theorem three_hit : ThreeHit := threeHit
/-- **The list of 012**, with only the 20-ray result as a hypothesis. -/
theorem list_012 : List012 := list012 colourPrice10

/-! ### 018 -/
theorem splitting : SplittingTheorem := splittingTheorem
theorem row_test : RowTest := rowTest
theorem base_class : BaseClass := baseClass
theorem graph_test : GraphTest := graphTest
theorem field_propagation : FieldPropagation := fieldPropagation

end Partial.Main
