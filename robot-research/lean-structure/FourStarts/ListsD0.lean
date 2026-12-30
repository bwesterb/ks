import FourStarts.ListsC

/-! # The kernel tests the lists: 14 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t14_0 : chk 13 25 N13 843 N14 0 Z14_0 = true := by decide +kernel
lemma t14_1 : chk 13 25 N13 843 N14 64 Z14_1 = true := by decide +kernel
lemma t14_2 : chk 13 25 N13 843 N14 128 Z14_2 = true := by decide +kernel
lemma t14_3 : chk 13 25 N13 843 N14 192 Z14_3 = true := by decide +kernel
lemma t14_4 : chk 13 25 N13 843 N14 256 Z14_4 = true := by decide +kernel
end FourStarts
