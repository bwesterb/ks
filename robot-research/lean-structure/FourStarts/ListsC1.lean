import FourStarts.ListsC0

/-! # The kernel tests the lists: 13 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t13_5 : chk 12 22 N12 957 N13 320 Z13_5 = true := by decide +kernel
lemma t13_6 : chk 12 22 N12 957 N13 384 Z13_6 = true := by decide +kernel
lemma t13_7 : chk 12 22 N12 957 N13 448 Z13_7 = true := by decide +kernel
lemma t13_8 : chk 12 22 N12 957 N13 512 Z13_8 = true := by decide +kernel
lemma t13_9 : chk 12 22 N12 957 N13 576 Z13_9 = true := by decide +kernel
end FourStarts
