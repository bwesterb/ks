import FrameCover.Sys

/-! # 062, section 5: the bases and rows of Conway and Kochen -/

open EqualProducts ExceptionalProducts

namespace FrameCover

namespace Rows

set_option maxRecDepth 1000000 in
theorem ck_bases : OneMistake.bases ck = lst cBases := bases_eq _ cTab (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- **Row 1**: a single gap, in three bases. -/
theorem row1 : Row ck (OneMistake.bases ck) (frm (quat 6 4 4 1) 69) {(0, 3)} ![1, 1, 1] := by
  rw [ck_bases]
  exact row ck_isKS.ne_zero (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Row 2**: a single gap, in four bases. -/
theorem row2 : Row ck (OneMistake.bases ck) (frm (quat 10 5 3 2) 138) {(15, 4)} ![1, 1, 2] := by
  rw [ck_bases]
  exact row ck_isKS.ne_zero (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Row 3**: two gaps, with three incidences. -/
theorem row3 : Row ck (OneMistake.bases ck) (frm (quat 3 2 2 2) 21) {(8, 1), (19, 2)} ![1, 1, 1] := by
  rw [ck_bases]
  exact row ck_isKS.ne_zero (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Rows

end FrameCover
