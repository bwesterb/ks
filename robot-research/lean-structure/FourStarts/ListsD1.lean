import FourStarts.ListsD0

/-! # The kernel tests the lists: 14 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t14_5 : chk 13 25 N13 843 N14 320 Z14_5 = true := by decide +kernel
lemma t14_6 : chk 13 25 N13 843 N14 384 Z14_6 = true := by decide +kernel
lemma t14_7 : chk 13 25 N13 843 N14 448 Z14_7 = true := by decide +kernel
lemma t14_8 : chk 13 25 N13 843 N14 512 Z14_8 = true := by decide +kernel
lemma t14_9 : chk 13 25 N13 843 N14 576 Z14_9 = true := by decide +kernel
end FourStarts
