import Independent.Widths
import Independent.Value
import Independent.Ring

/-!
# Main theorems

Mathematics by the *math model*; the statements are in `Statement.lean`.

* `selection` (Choice), `twoUntouched`, `twoBases` (Two), `arcTest` (Arcs), `threeUntouched`, `fourUntouched`
  (Widths): math-model 007.
* `sharpNumbers` (Sharp), `sharpValue` (Value): math-model 002.
* `noRing`, `atMostOne` (Ring): math-model 001.
-/

namespace Independent

/-- All statements of `Statement.lean`. -/
theorem all : (Selection ∧ TwoUntouched ∧ TwoBases ∧ ArcTest ∧ ThreeUntouched ∧ FourUntouched) ∧
    (SharpNumbers ∧ SharpValue) ∧ NoRing ∧ AtMostOne :=
  ⟨⟨selection, twoUntouched, twoBases, arcTest, threeUntouched, fourUntouched⟩, ⟨sharpNumbers, sharpValue⟩, noRing,
    atMostOne⟩

end Independent
