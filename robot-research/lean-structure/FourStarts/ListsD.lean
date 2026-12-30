import FourStarts.ListsD2

/-! # The kernel tests the lists: 14 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma s14_0 : tots 14 N14 0 256 = true := by decide +kernel
lemma s14_1 : tots 14 N14 256 256 = true := by decide +kernel
lemma s14_2 : tots 14 N14 512 256 = true := by decide +kernel
lemma s14_3 : tots 14 N14 768 75 = true := by decide +kernel

lemma s14 : ∀ i < 843, tot 14 (gr N14 i) = true := fun i hi =>
  tots_more (tots_more (tots_more (tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s14_0) s14_1) s14_2) s14_3 i hi

theorem valid_14 : Valid 14 25 843 N14 := by
  refine valid_13.step (by norm_num) (by intro M c; omega) ?_ s14
  exact chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t14_0 rfl) t14_1 rfl) t14_2 rfl) t14_3 rfl) t14_4 rfl) t14_5 rfl) t14_6 rfl) t14_7 rfl) t14_8 rfl) t14_9 rfl) t14_10 rfl) t14_11 rfl) t14_12 rfl) t14_13 rfl) t14_14 rfl

end FourStarts
