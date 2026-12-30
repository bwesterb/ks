import FourStarts.ListsC1

/-! # The kernel tests the lists: 13 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t13_10 : chk 12 22 N12 957 N13 640 Z13_10 = true := by decide +kernel
lemma t13_11 : chk 12 22 N12 957 N13 704 Z13_11 = true := by decide +kernel
lemma t13_12 : chk 12 22 N12 957 N13 768 Z13_12 = true := by decide +kernel
lemma t13_13 : chk 12 22 N12 957 N13 832 Z13_13 = true := by decide +kernel
lemma t13_14 : chk 12 22 N12 957 N13 896 Z13_14 = true := by decide +kernel
end FourStarts
