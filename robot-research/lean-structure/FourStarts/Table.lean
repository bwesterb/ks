import FourStarts.ListsE

/-! # The table and the special blocks, on every graph with 12 to 15 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

open SixStarts

lemma f12_0 : allFacts 12 N12 0 256 = true := by decide +kernel
lemma f12_1 : allFacts 12 N12 256 256 = true := by decide +kernel
lemma f12_2 : allFacts 12 N12 512 256 = true := by decide +kernel
lemma f12_3 : allFacts 12 N12 768 256 = true := by decide +kernel
lemma f12_4 : allFacts 12 N12 1024 74 = true := by decide +kernel

lemma facts_12 : ∀ i < 1098, facts 12 (gr N12 i) = true := fun i hi =>
  facts_more (facts_more (facts_more (facts_more (facts_more (fun j hj => absurd hj (Nat.not_lt_zero j)) f12_0) f12_1) f12_2) f12_3) f12_4 i hi

lemma f13_0 : allFacts 13 N13 0 256 = true := by decide +kernel
lemma f13_1 : allFacts 13 N13 256 256 = true := by decide +kernel
lemma f13_2 : allFacts 13 N13 512 256 = true := by decide +kernel
lemma f13_3 : allFacts 13 N13 768 189 = true := by decide +kernel

lemma facts_13 : ∀ i < 957, facts 13 (gr N13 i) = true := fun i hi =>
  facts_more (facts_more (facts_more (facts_more (fun j hj => absurd hj (Nat.not_lt_zero j)) f13_0) f13_1) f13_2) f13_3 i hi

lemma f14_0 : allFacts 14 N14 0 256 = true := by decide +kernel
lemma f14_1 : allFacts 14 N14 256 256 = true := by decide +kernel
lemma f14_2 : allFacts 14 N14 512 256 = true := by decide +kernel
lemma f14_3 : allFacts 14 N14 768 75 = true := by decide +kernel

lemma facts_14 : ∀ i < 843, facts 14 (gr N14 i) = true := fun i hi =>
  facts_more (facts_more (facts_more (facts_more (fun j hj => absurd hj (Nat.not_lt_zero j)) f14_0) f14_1) f14_2) f14_3 i hi

lemma f15_0 : allFacts 15 N15 0 256 = true := by decide +kernel
lemma f15_1 : allFacts 15 N15 256 256 = true := by decide +kernel
lemma f15_2 : allFacts 15 N15 512 256 = true := by decide +kernel
lemma f15_3 : allFacts 15 N15 768 108 = true := by decide +kernel

lemma facts_15 : ∀ i < 876, facts 15 (gr N15 i) = true := fun i hi =>
  facts_more (facts_more (facts_more (facts_more (fun j hj => absurd hj (Nat.not_lt_zero j)) f15_0) f15_1) f15_2) f15_3 i hi

/-- **The four lists together.** -/
theorem all_facts : AllFacts := by
  intro V G hN W h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  exacts [valid_12.facts (by norm_num) facts_12 hN a (by omega), valid_13.facts (by norm_num) facts_13 hN a (by omega),
    valid_14.facts (by norm_num) facts_14 hN a (by omega), valid_15.facts (by norm_num) facts_15 hN a (by omega)]

theorem small_facts : SmallFacts := by
  intro V G hN W
  exact ⟨fun a b => (valid_4.small (by norm_num) (by decide +kernel) hN a (by omega)).1 rfl b,
    fun a b => (valid_5.small (by norm_num) (by decide +kernel) hN a (by omega)).2 rfl b⟩

end FourStarts
