import FourStarts.ListsE0

/-! # The kernel tests the lists: 15 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t15_5 : chk 14 28 N14 876 N15 320 Z15_5 = true := by decide +kernel
lemma t15_6 : chk 14 28 N14 876 N15 384 Z15_6 = true := by decide +kernel
lemma t15_7 : chk 14 28 N14 876 N15 448 Z15_7 = true := by decide +kernel
lemma t15_8 : chk 14 28 N14 876 N15 512 Z15_8 = true := by decide +kernel
lemma t15_9 : chk 14 28 N14 876 N15 576 Z15_9 = true := by decide +kernel
end FourStarts
