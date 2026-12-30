import FourStarts.ListsE2

/-! # The kernel tests the lists: 15 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma s15_1 : tots 15 N15 256 256 = true := by decide +kernel
lemma s15_2 : tots 15 N15 512 256 = true := by decide +kernel
lemma s15_3 : tots 15 N15 768 108 = true := by decide +kernel

lemma s15 : ∀ i < 876, tot 15 (gr N15 i) = true := fun i hi =>
  tots_more (tots_more (tots_more (tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s15_0) s15_1) s15_2) s15_3 i hi

theorem valid_15 : Valid 15 28 876 N15 := by
  refine valid_14.step (by norm_num) (by intro M c; omega) ?_ s15
  exact chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t15_0 rfl) t15_1 rfl) t15_2 rfl) t15_3 rfl) t15_4 rfl) t15_5 rfl) t15_6 rfl) t15_7 rfl) t15_8 rfl) t15_9 rfl) t15_10 rfl) t15_11 rfl) t15_12 rfl) t15_13 rfl

end FourStarts
