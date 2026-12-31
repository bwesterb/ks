import AngleTables.Run_q_bnr_0
import AngleTables.Run_q_bnr_1

/-!
# Runs of the checker

Written by `num/gen2.cpp` and `num/write.py`; nothing about the streams is assumed.
-/

namespace AngleTables

set_option maxRecDepth 100000
set_option Elab.async false

theorem q_bnr_ok : q_bnr.OK 0 0 :=
  ok_zero q_bnr_good (P := q_bnr_P0 ++ q_bnr_P1) (fa_app q_bnr_all0 q_bnr_all1) (by decide +kernel)

end AngleTables
