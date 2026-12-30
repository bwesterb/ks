import FourStarts.ListsD

/-! # The kernel tests the lists: 15 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t15_0 : chk 14 28 N14 876 N15 0 Z15_0 = true := by decide +kernel
lemma t15_1 : chk 14 28 N14 876 N15 64 Z15_1 = true := by decide +kernel
lemma t15_2 : chk 14 28 N14 876 N15 128 Z15_2 = true := by decide +kernel
lemma t15_3 : chk 14 28 N14 876 N15 192 Z15_3 = true := by decide +kernel
lemma t15_4 : chk 14 28 N14 876 N15 256 Z15_4 = true := by decide +kernel
end FourStarts
