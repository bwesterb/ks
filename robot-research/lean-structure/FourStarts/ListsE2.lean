import FourStarts.ListsE1

/-! # The kernel tests the lists: 15 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t15_10 : chk 14 28 N14 876 N15 640 Z15_10 = true := by decide +kernel
lemma t15_11 : chk 14 28 N14 876 N15 704 Z15_11 = true := by decide +kernel
lemma t15_12 : chk 14 28 N14 876 N15 768 Z15_12 = true := by decide +kernel
lemma t15_13 : chk 14 28 N14 876 N15 832 Z15_13 = true := by decide +kernel
lemma s15_0 : tots 15 N15 0 256 = true := by decide +kernel
end FourStarts
