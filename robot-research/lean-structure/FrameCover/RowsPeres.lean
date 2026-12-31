import FrameCover.Sys

/-! # 062, section 5: the bases and the row of Peres -/

open EqualProducts ExceptionalProducts

namespace FrameCover

namespace Rows

set_option maxRecDepth 1000000 in
theorem pe_bases : OneMistake.bases pe = lst pBases := bases_eq _ pTab (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Row 4**, Peres. -/
theorem row4 : Row pe (OneMistake.bases pe) (frm (quat 7 4 2 2) 73) {(0, 4)} ![1, 1, 2] := by
  rw [pe_bases]
  exact row pe_isKS.ne_zero (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Rows

end FrameCover
