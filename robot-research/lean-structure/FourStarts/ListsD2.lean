import FourStarts.ListsD1

/-! # The kernel tests the lists: 14 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t14_10 : chk 13 25 N13 843 N14 640 Z14_10 = true := by decide +kernel
lemma t14_11 : chk 13 25 N13 843 N14 704 Z14_11 = true := by decide +kernel
lemma t14_12 : chk 13 25 N13 843 N14 768 Z14_12 = true := by decide +kernel
lemma t14_13 : chk 13 25 N13 843 N14 832 Z14_13 = true := by decide +kernel
lemma t14_14 : chk 13 25 N13 843 N14 896 Z14_14 = true := by decide +kernel
end FourStarts
