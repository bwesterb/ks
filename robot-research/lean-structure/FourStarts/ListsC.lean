import FourStarts.ListsC3

/-! # The kernel tests the lists: 13 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma s13_2 : tots 13 N13 512 256 = true := by decide +kernel
lemma s13_3 : tots 13 N13 768 189 = true := by decide +kernel

lemma s13 : ∀ i < 957, tot 13 (gr N13 i) = true := fun i hi =>
  tots_more (tots_more (tots_more (tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s13_0) s13_1) s13_2) s13_3 i hi

theorem valid_13 : Valid 13 22 957 N13 := by
  refine valid_12.step (by norm_num) (by intro M c; omega) ?_ s13
  exact chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t13_0 rfl) t13_1 rfl) t13_2 rfl) t13_3 rfl) t13_4 rfl) t13_5 rfl) t13_6 rfl) t13_7 rfl) t13_8 rfl) t13_9 rfl) t13_10 rfl) t13_11 rfl) t13_12 rfl) t13_13 rfl) t13_14 rfl) t13_15 rfl) t13_16 rfl) t13_17 rfl

end FourStarts
