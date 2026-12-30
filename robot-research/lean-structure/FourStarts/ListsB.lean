import FourStarts.ListsA

/-! # The kernel tests the lists: 12 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t12_0 : chk 11 19 N11 1098 N12 0 Z12_0 = true := by decide +kernel
lemma t12_1 : chk 11 19 N11 1098 N12 64 Z12_1 = true := by decide +kernel
lemma t12_2 : chk 11 19 N11 1098 N12 128 Z12_2 = true := by decide +kernel
lemma t12_3 : chk 11 19 N11 1098 N12 192 Z12_3 = true := by decide +kernel
lemma t12_4 : chk 11 19 N11 1098 N12 256 Z12_4 = true := by decide +kernel
lemma t12_5 : chk 11 19 N11 1098 N12 320 Z12_5 = true := by decide +kernel
lemma t12_6 : chk 11 19 N11 1098 N12 384 Z12_6 = true := by decide +kernel
lemma t12_7 : chk 11 19 N11 1098 N12 448 Z12_7 = true := by decide +kernel
lemma t12_8 : chk 11 19 N11 1098 N12 512 Z12_8 = true := by decide +kernel
lemma t12_9 : chk 11 19 N11 1098 N12 576 Z12_9 = true := by decide +kernel
lemma t12_10 : chk 11 19 N11 1098 N12 640 Z12_10 = true := by decide +kernel
lemma t12_11 : chk 11 19 N11 1098 N12 704 Z12_11 = true := by decide +kernel
lemma t12_12 : chk 11 19 N11 1098 N12 768 Z12_12 = true := by decide +kernel
lemma t12_13 : chk 11 19 N11 1098 N12 832 Z12_13 = true := by decide +kernel
lemma t12_14 : chk 11 19 N11 1098 N12 896 Z12_14 = true := by decide +kernel
lemma t12_15 : chk 11 19 N11 1098 N12 960 Z12_15 = true := by decide +kernel
lemma t12_16 : chk 11 19 N11 1098 N12 1024 Z12_16 = true := by decide +kernel
lemma t12_17 : chk 11 19 N11 1098 N12 1088 Z12_17 = true := by decide +kernel
lemma s12_0 : tots 12 N12 0 256 = true := by decide +kernel
lemma s12_1 : tots 12 N12 256 256 = true := by decide +kernel
lemma s12_2 : tots 12 N12 512 256 = true := by decide +kernel
lemma s12_3 : tots 12 N12 768 256 = true := by decide +kernel
lemma s12_4 : tots 12 N12 1024 74 = true := by decide +kernel

lemma s12 : ∀ i < 1098, tot 12 (gr N12 i) = true := fun i hi =>
  tots_more (tots_more (tots_more (tots_more (tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s12_0) s12_1) s12_2) s12_3) s12_4 i hi

theorem valid_12 : Valid 12 19 1098 N12 := by
  refine valid_11.step (by norm_num) (by intro M c; omega) ?_ s12
  exact chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t12_0 rfl) t12_1 rfl) t12_2 rfl) t12_3 rfl) t12_4 rfl) t12_5 rfl) t12_6 rfl) t12_7 rfl) t12_8 rfl) t12_9 rfl) t12_10 rfl) t12_11 rfl) t12_12 rfl) t12_13 rfl) t12_14 rfl) t12_15 rfl) t12_16 rfl) t12_17 rfl

end FourStarts
