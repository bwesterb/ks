import SevenPairs.Cert

/-! # The computations with fourteen vertices, in parts (written by `work/conv.py`) -/

namespace SevenPairs

theorem cubic_0 : closes 14 6 3 3 graphs [] (cubicList.getD 0 (0, 0, 0)) cubic0 = true := by decide +kernel
theorem cubic_1 : closes 14 6 3 3 graphs [] (cubicList.getD 1 (0, 0, 0)) cubic1 = true := by decide +kernel
theorem cubic_2 : closes 14 6 3 3 graphs [] (cubicList.getD 2 (0, 0, 0)) cubic2 = true := by decide +kernel
theorem cubic_3 : closes 14 6 3 3 graphs [] (cubicList.getD 3 (0, 0, 0)) cubic3 = true := by decide +kernel
theorem cubic_4 : closes 14 6 3 3 graphs [] (cubicList.getD 4 (0, 0, 0)) cubic4 = true := by decide +kernel
theorem cubic_5 : closes 14 6 3 3 graphs [] (cubicList.getD 5 (0, 0, 0)) cubic5 = true := by decide +kernel
theorem cubic_6 : closes 14 6 3 3 graphs [] (cubicList.getD 6 (0, 0, 0)) cubic6 = true := by decide +kernel
theorem cubic_7 : closes 14 6 3 3 graphs [] (cubicList.getD 7 (0, 0, 0)) cubic7 = true := by decide +kernel
theorem cubic_8 : closes 14 6 3 3 graphs [] (cubicList.getD 8 (0, 0, 0)) cubic8 = true := by decide +kernel
theorem cubic_9 : closes 14 6 3 3 graphs [] (cubicList.getD 9 (0, 0, 0)) cubic9 = true := by decide +kernel
theorem cubic_10 : closes 14 6 3 3 graphs [] (cubicList.getD 10 (0, 0, 0)) cubic10 = true := by decide +kernel
theorem cubic_11 : closes 14 6 3 3 graphs [] (cubicList.getD 11 (0, 0, 0)) cubic11 = true := by decide +kernel
theorem cubic_12 : closes 14 6 3 3 graphs [] (cubicList.getD 12 (0, 0, 0)) cubic12 = true := by decide +kernel
theorem cubic_13 : closes 14 6 3 3 graphs [] (cubicList.getD 13 (0, 0, 0)) cubic13 = true := by decide +kernel
theorem cubic_14 : closes 14 6 3 3 graphs [] (cubicList.getD 14 (0, 0, 0)) cubic14 = true := by decide +kernel
theorem cubic_15 : closes 14 6 3 3 graphs [] (cubicList.getD 15 (0, 0, 0)) cubic15 = true := by decide +kernel
theorem cubic_16 : closes 14 6 3 3 graphs [] (cubicList.getD 16 (0, 0, 0)) cubic16 = true := by decide +kernel
theorem cubic_17 : closes 14 6 3 3 graphs [] (cubicList.getD 17 (0, 0, 0)) cubic17 = true := by decide +kernel
theorem cubic_18 : closes 14 6 3 3 graphs [] (cubicList.getD 18 (0, 0, 0)) cubic18 = true := by decide +kernel
theorem cubic_run : closes 14 6 3 3 graphs cubicList (0, 0, 0) cubicMain = true := by decide +kernel

theorem cubic_parts : ∀ q ∈ cubicList, ∃ c, closes 14 6 3 3 graphs [] q c = true := by
  intro q hq
  simp only [cubicList, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, cubic_0⟩, ⟨_, cubic_1⟩, ⟨_, cubic_2⟩, ⟨_, cubic_3⟩, ⟨_, cubic_4⟩, ⟨_, cubic_5⟩, ⟨_, cubic_6⟩, ⟨_, cubic_7⟩, ⟨_, cubic_8⟩, ⟨_, cubic_9⟩, ⟨_, cubic_10⟩, ⟨_, cubic_11⟩, ⟨_, cubic_12⟩, ⟨_, cubic_13⟩, ⟨_, cubic_14⟩, ⟨_, cubic_15⟩, ⟨_, cubic_16⟩, ⟨_, cubic_17⟩, ⟨_, cubic_18⟩]

theorem star_0 : closes 14 6 3 99 graphs [] (starList.getD 0 (0, 0, 0)) star0 = true := by decide +kernel
theorem star_1 : closes 14 6 3 99 graphs [] (starList.getD 1 (0, 0, 0)) star1 = true := by decide +kernel
theorem star_2 : closes 14 6 3 99 graphs [] (starList.getD 2 (0, 0, 0)) star2 = true := by decide +kernel
theorem star_3 : closes 14 6 3 99 graphs [] (starList.getD 3 (0, 0, 0)) star3 = true := by decide +kernel
theorem star_4 : closes 14 6 3 99 graphs [] (starList.getD 4 (0, 0, 0)) star4 = true := by decide +kernel
theorem star_5 : closes 14 6 3 99 graphs [] (starList.getD 5 (0, 0, 0)) star5 = true := by decide +kernel
theorem star_6 : closes 14 6 3 99 graphs [] (starList.getD 6 (0, 0, 0)) star6 = true := by decide +kernel
theorem star_7 : closes 14 6 3 99 graphs [] (starList.getD 7 (0, 0, 0)) star7 = true := by decide +kernel
theorem star_8 : closes 14 6 3 99 graphs [] (starList.getD 8 (0, 0, 0)) star8 = true := by decide +kernel
theorem star_9 : closes 14 6 3 99 graphs [] (starList.getD 9 (0, 0, 0)) star9 = true := by decide +kernel
theorem star_10 : closes 14 6 3 99 graphs [] (starList.getD 10 (0, 0, 0)) star10 = true := by decide +kernel
theorem star_11 : closes 14 6 3 99 graphs [] (starList.getD 11 (0, 0, 0)) star11 = true := by decide +kernel
theorem star_12 : closes 14 6 3 99 graphs [] (starList.getD 12 (0, 0, 0)) star12 = true := by decide +kernel
theorem star_13 : closes 14 6 3 99 graphs [] (starList.getD 13 (0, 0, 0)) star13 = true := by decide +kernel
theorem star_14 : closes 14 6 3 99 graphs [] (starList.getD 14 (0, 0, 0)) star14 = true := by decide +kernel
theorem star_15 : closes 14 6 3 99 graphs [] (starList.getD 15 (0, 0, 0)) star15 = true := by decide +kernel
theorem star_16 : closes 14 6 3 99 graphs [] (starList.getD 16 (0, 0, 0)) star16 = true := by decide +kernel
theorem star_17 : closes 14 6 3 99 graphs [] (starList.getD 17 (0, 0, 0)) star17 = true := by decide +kernel
theorem star_18 : closes 14 6 3 99 graphs [] (starList.getD 18 (0, 0, 0)) star18 = true := by decide +kernel
theorem star_19 : closes 14 6 3 99 graphs [] (starList.getD 19 (0, 0, 0)) star19 = true := by decide +kernel
theorem star_20 : closes 14 6 3 99 graphs [] (starList.getD 20 (0, 0, 0)) star20 = true := by decide +kernel
theorem star_21 : closes 14 6 3 99 graphs [] (starList.getD 21 (0, 0, 0)) star21 = true := by decide +kernel
theorem star_22 : closes 14 6 3 99 graphs [] (starList.getD 22 (0, 0, 0)) star22 = true := by decide +kernel
theorem star_23 : closes 14 6 3 99 graphs [] (starList.getD 23 (0, 0, 0)) star23 = true := by decide +kernel
theorem star_24 : closes 14 6 3 99 graphs [] (starList.getD 24 (0, 0, 0)) star24 = true := by decide +kernel
theorem star_25 : closes 14 6 3 99 graphs [] (starList.getD 25 (0, 0, 0)) star25 = true := by decide +kernel
theorem star_26 : closes 14 6 3 99 graphs [] (starList.getD 26 (0, 0, 0)) star26 = true := by decide +kernel
theorem star_27 : closes 14 6 3 99 graphs [] (starList.getD 27 (0, 0, 0)) star27 = true := by decide +kernel
theorem star_28 : closes 14 6 3 99 graphs [] (starList.getD 28 (0, 0, 0)) star28 = true := by decide +kernel
theorem star_run : closes 14 6 3 99 graphs starList (5, star, 0) starMain = true := by decide +kernel

theorem star_parts : ∀ q ∈ starList, ∃ c, closes 14 6 3 99 graphs [] q c = true := by
  intro q hq
  simp only [starList, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, star_0⟩, ⟨_, star_1⟩, ⟨_, star_2⟩, ⟨_, star_3⟩, ⟨_, star_4⟩, ⟨_, star_5⟩, ⟨_, star_6⟩, ⟨_, star_7⟩, ⟨_, star_8⟩, ⟨_, star_9⟩, ⟨_, star_10⟩, ⟨_, star_11⟩, ⟨_, star_12⟩, ⟨_, star_13⟩, ⟨_, star_14⟩, ⟨_, star_15⟩, ⟨_, star_16⟩, ⟨_, star_17⟩, ⟨_, star_18⟩, ⟨_, star_19⟩, ⟨_, star_20⟩, ⟨_, star_21⟩, ⟨_, star_22⟩, ⟨_, star_23⟩, ⟨_, star_24⟩, ⟨_, star_25⟩, ⟨_, star_26⟩, ⟨_, star_27⟩, ⟨_, star_28⟩]

end SevenPairs
