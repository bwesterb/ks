import ThirtySixContacts.Turn
import ExceptionalTurn.Later

/-! # Main theorems.  The only hypothesis is `TurnLocal` (what `turn_local.cpp` checks), and only where it is written. -/

namespace ThirtySixContacts

/-- The gap formula: any finite set of rays in the plane orthogonal to `a`. -/
theorem gap_formula : GapFormula := gapFormula

/-- Restriction to quarters, formula (3): any number of marks, any factor `κ ≥ 0`, any prices. -/
theorem quarter_bound : QuarterBound := quarterBound

/-- Deletion of a mark: any number of marks at least 3. -/
theorem deletion_bound : Deletion := deletion

/-- The four rows of section 2, checked in the kernel. -/
theorem four_rows : FourRows := fourRows

/-- The triangle subtraction of 044, one end of a contact. -/
theorem triangle_loss : TriangleLoss := triangleLoss

/-- (4) of 057y, section 3. -/
theorem centre_formula : CentreFormula := centreFormula

/-- **The local estimates of 057v from the numbers.** -/
theorem local_scores : LocalFromNumbers := localFromNumbers

/-- **Inequality (1) of 057v**, from the numbers. -/
theorem inequality_one (N : TurnLocal) : ExceptionalTurn.InequalityOne := ExceptionalTurn.inequality_one (localFromNumbers N)

/-- **At least 36 contacts**, from the numbers. -/
theorem thirty_six (N : TurnLocal) : ExceptionalTurn.ThirtySix := ExceptionalTurn.thirty_six (localFromNumbers N)

end ThirtySixContacts
