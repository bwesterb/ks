import AngleTables.Partial
import AngleTables.Run_c0_qnn
import AngleTables.Run_c0_nnnn

/-!
# All rows: `RestBounds`
-/

namespace AngleTables

open TurnsHarmonic (cnt)
open MarkedComparisons (Nbr cnum PrivateBound CentreBound capC capP cratio RestBounds)

theorem c0_qnn_row (s : Fin 3 → Bool) (h : cnt s = 1) : CentreBound 0 s (cratio (0 + 3 + 1)) (capC 0 3 1) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 0) (C := 581500) c0_qnn_good c0_qnn_ok (by decide +kernel)) (q := 1) (by decide +kernel) s h
  simpa [capC] using this

theorem c0_nnnn_row (s : Fin 4 → Bool) (h : cnt s = 0) : CentreBound 0 s (cratio (0 + 4 + 0)) (capC 0 4 0) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 0) (C := 640000) c0_nnnn_good c0_nnnn_ok (by decide +kernel)) (q := 0) (by decide +kernel) s h
  simpa [capC] using this

/-- **All rows of the tables of 042c with angles.** -/
theorem restBounds : RestBounds := restBounds_of c0_qnn_row c0_nnnn_row

end AngleTables
