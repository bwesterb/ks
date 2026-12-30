import FourStarts.Facts

/-! # The kernel tests the lists: up to 11 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t2_0 : chk 1 1 N1 1 N2 0 Z2_0 = true := by decide +kernel
lemma s2_0 : tots 2 N2 0 1 = true := by decide +kernel

lemma s2 : ∀ i < 1, tot 2 (gr N2 i) = true := fun i hi =>
  tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s2_0 i hi

theorem valid_2 : Valid 2 1 1 N2 := by
  refine valid_one.step (by norm_num) (by intro M c; omega) ?_ s2
  exact chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t2_0 rfl

lemma t3_0 : chk 2 2 N2 2 N3 0 Z3_0 = true := by decide +kernel
lemma s3_0 : tots 3 N3 0 2 = true := by decide +kernel

lemma s3 : ∀ i < 2, tot 3 (gr N3 i) = true := fun i hi =>
  tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s3_0 i hi

theorem valid_3 : Valid 3 2 2 N3 := by
  refine valid_2.step (by norm_num) (by intro M c; omega) ?_ s3
  exact chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t3_0 rfl

lemma t4_0 : chk 3 3 N3 4 N4 0 Z4_0 = true := by decide +kernel
lemma s4_0 : tots 4 N4 0 4 = true := by decide +kernel

lemma s4 : ∀ i < 4, tot 4 (gr N4 i) = true := fun i hi =>
  tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s4_0 i hi

theorem valid_4 : Valid 4 3 4 N4 := by
  refine valid_3.step (by norm_num) (by intro M c; omega) ?_ s4
  exact chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t4_0 rfl

lemma t5_0 : chk 4 4 N4 10 N5 0 Z5_0 = true := by decide +kernel
lemma s5_0 : tots 5 N5 0 10 = true := by decide +kernel

lemma s5 : ∀ i < 10, tot 5 (gr N5 i) = true := fun i hi =>
  tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s5_0 i hi

theorem valid_5 : Valid 5 4 10 N5 := by
  refine valid_4.step (by norm_num) (by intro M c; omega) ?_ s5
  exact chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t5_0 rfl

lemma t6_0 : chk 5 6 N5 15 N6 0 Z6_0 = true := by decide +kernel
lemma s6_0 : tots 6 N6 0 15 = true := by decide +kernel

lemma s6 : ∀ i < 15, tot 6 (gr N6 i) = true := fun i hi =>
  tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s6_0 i hi

theorem valid_6 : Valid 6 6 15 N6 := by
  refine valid_5.step (by norm_num) (by intro M c; omega) ?_ s6
  exact chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t6_0 rfl

lemma t7_0 : chk 6 8 N6 22 N7 0 Z7_0 = true := by decide +kernel
lemma s7_0 : tots 7 N7 0 22 = true := by decide +kernel

lemma s7 : ∀ i < 22, tot 7 (gr N7 i) = true := fun i hi =>
  tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s7_0 i hi

theorem valid_7 : Valid 7 8 22 N7 := by
  refine valid_6.step (by norm_num) (by intro M c; omega) ?_ s7
  exact chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t7_0 rfl

lemma t8_0 : chk 7 10 N7 36 N8 0 Z8_0 = true := by decide +kernel
lemma s8_0 : tots 8 N8 0 36 = true := by decide +kernel

lemma s8 : ∀ i < 36, tot 8 (gr N8 i) = true := fun i hi =>
  tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s8_0 i hi

theorem valid_8 : Valid 8 10 36 N8 := by
  refine valid_7.step (by norm_num) (by intro M c; omega) ?_ s8
  exact chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t8_0 rfl

lemma t9_0 : chk 8 12 N8 84 N9 0 Z9_0 = true := by decide +kernel
lemma s9_0 : tots 9 N9 0 84 = true := by decide +kernel

lemma s9 : ∀ i < 84, tot 9 (gr N9 i) = true := fun i hi =>
  tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s9_0 i hi

theorem valid_9 : Valid 9 12 84 N9 := by
  refine valid_8.step (by norm_num) (by intro M c; omega) ?_ s9
  exact chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t9_0 rfl

lemma t10_0 : chk 9 14 N9 258 N10 0 Z10_0 = true := by decide +kernel
lemma t10_1 : chk 9 14 N9 258 N10 64 Z10_1 = true := by decide +kernel
lemma s10_0 : tots 10 N10 0 256 = true := by decide +kernel
lemma s10_1 : tots 10 N10 256 2 = true := by decide +kernel

lemma s10 : ∀ i < 258, tot 10 (gr N10 i) = true := fun i hi =>
  tots_more (tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s10_0) s10_1 i hi

theorem valid_10 : Valid 10 14 258 N10 := by
  refine valid_9.step (by norm_num) (by intro M c; omega) ?_ s10
  exact chk_more (chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t10_0 rfl) t10_1 rfl

lemma t11_0 : chk 10 16 N10 1128 N11 0 Z11_0 = true := by decide +kernel
lemma t11_1 : chk 10 16 N10 1128 N11 64 Z11_1 = true := by decide +kernel
lemma t11_2 : chk 10 16 N10 1128 N11 128 Z11_2 = true := by decide +kernel
lemma t11_3 : chk 10 16 N10 1128 N11 192 Z11_3 = true := by decide +kernel
lemma t11_4 : chk 10 16 N10 1128 N11 256 Z11_4 = true := by decide +kernel
lemma s11_0 : tots 11 N11 0 256 = true := by decide +kernel
lemma s11_1 : tots 11 N11 256 256 = true := by decide +kernel
lemma s11_2 : tots 11 N11 512 256 = true := by decide +kernel
lemma s11_3 : tots 11 N11 768 256 = true := by decide +kernel
lemma s11_4 : tots 11 N11 1024 104 = true := by decide +kernel

lemma s11 : ∀ i < 1128, tot 11 (gr N11 i) = true := fun i hi =>
  tots_more (tots_more (tots_more (tots_more (tots_more (fun j hj => absurd hj (Nat.not_lt_zero j)) s11_0) s11_1) s11_2) s11_3) s11_4 i hi

theorem valid_11 : Valid 11 16 1128 N11 := by
  refine valid_10.step (by norm_num) (by intro M c; omega) ?_ s11
  exact chk_more (chk_more (chk_more (chk_more (chk_more (fun j hj => absurd hj (Nat.not_lt_zero j)) t11_0 rfl) t11_1 rfl) t11_2 rfl) t11_3 rfl) t11_4 rfl

end FourStarts
