import PromotedCentres.Check

/-! Cosines of the steps, by halving from 60 and 90 degrees -/

namespace PromotedCentres

open WeightedWinners

theorem cos_96 : ((99946458747636564442983644624285984 / 10 ^ 35 : ℝ) ≤ Real.cos (Real.pi / ((96 : ℕ) : ℝ)) ∧ Real.cos (Real.pi / ((96 : ℕ) : ℝ)) ≤ 99946458747636564442983644624286004 / 10 ^ 35) := by
  have h0 : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / ((3 : ℕ) : ℝ)) ∧ Real.cos (Real.pi / ((3 : ℕ) : ℝ)) ≤ 1 / 2 := by
    push_cast; rw [Real.cos_pi_div_three]; exact ⟨le_rfl, le_rfl⟩
  have h6 := cos_half (a := 86602540378443864676372317075293608 / 10 ^ 35) (b := 86602540378443864676372317075293628 / 10 ^ 35) (m := 3) (by norm_num) h0 (by norm_num) (by norm_num) (by norm_num)
  have h12 := cos_half (a := 96592582628906828674974319972889726 / 10 ^ 35) (b := 96592582628906828674974319972889746 / 10 ^ 35) (m := 6) (by norm_num) h6 (by norm_num) (by norm_num) (by norm_num)
  have h24 := cos_half (a := 99144486137381041114455752692856277 / 10 ^ 35) (b := 99144486137381041114455752692856297 / 10 ^ 35) (m := 12) (by norm_num) h12 (by norm_num) (by norm_num) (by norm_num)
  have h48 := cos_half (a := 99785892323860350673806979127277750 / 10 ^ 35) (b := 99785892323860350673806979127277770 / 10 ^ 35) (m := 24) (by norm_num) h24 (by norm_num) (by norm_num) (by norm_num)
  have h96 := cos_half (a := 99946458747636564442983644624285984 / 10 ^ 35) (b := 99946458747636564442983644624286004 / 10 ^ 35) (m := 48) (by norm_num) h48 (by norm_num) (by norm_num) (by norm_num)
  exact h96

theorem cos_768 : ((99999163344435064914755862056883460 / 10 ^ 35 : ℝ) ≤ Real.cos (Real.pi / ((768 : ℕ) : ℝ)) ∧ Real.cos (Real.pi / ((768 : ℕ) : ℝ)) ≤ 99999163344435064914755862056883480 / 10 ^ 35) := by
  have h0 : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / ((3 : ℕ) : ℝ)) ∧ Real.cos (Real.pi / ((3 : ℕ) : ℝ)) ≤ 1 / 2 := by
    push_cast; rw [Real.cos_pi_div_three]; exact ⟨le_rfl, le_rfl⟩
  have h6 := cos_half (a := 86602540378443864676372317075293608 / 10 ^ 35) (b := 86602540378443864676372317075293628 / 10 ^ 35) (m := 3) (by norm_num) h0 (by norm_num) (by norm_num) (by norm_num)
  have h12 := cos_half (a := 96592582628906828674974319972889726 / 10 ^ 35) (b := 96592582628906828674974319972889746 / 10 ^ 35) (m := 6) (by norm_num) h6 (by norm_num) (by norm_num) (by norm_num)
  have h24 := cos_half (a := 99144486137381041114455752692856277 / 10 ^ 35) (b := 99144486137381041114455752692856297 / 10 ^ 35) (m := 12) (by norm_num) h12 (by norm_num) (by norm_num) (by norm_num)
  have h48 := cos_half (a := 99785892323860350673806979127277750 / 10 ^ 35) (b := 99785892323860350673806979127277770 / 10 ^ 35) (m := 24) (by norm_num) h24 (by norm_num) (by norm_num) (by norm_num)
  have h96 := cos_half (a := 99946458747636564442983644624285984 / 10 ^ 35) (b := 99946458747636564442983644624286004 / 10 ^ 35) (m := 48) (by norm_num) h48 (by norm_num) (by norm_num) (by norm_num)
  have h192 := cos_half (a := 99986613790956178286274714906009992 / 10 ^ 35) (b := 99986613790956178286274714906010012 / 10 ^ 35) (m := 96) (by norm_num) h96 (by norm_num) (by norm_num) (by norm_num)
  have h384 := cos_half (a := 99996653391740110345760381057913901 / 10 ^ 35) (b := 99996653391740110345760381057913921 / 10 ^ 35) (m := 192) (by norm_num) h192 (by norm_num) (by norm_num) (by norm_num)
  have h768 := cos_half (a := 99999163344435064914755862056883460 / 10 ^ 35) (b := 99999163344435064914755862056883480 / 10 ^ 35) (m := 384) (by norm_num) h384 (by norm_num) (by norm_num) (by norm_num)
  exact h768

theorem cos_1536 : ((99999790835890018104166372432685037 / 10 ^ 35 : ℝ) ≤ Real.cos (Real.pi / ((1536 : ℕ) : ℝ)) ∧ Real.cos (Real.pi / ((1536 : ℕ) : ℝ)) ≤ 99999790835890018104166372432685057 / 10 ^ 35) := by
  have h0 : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / ((3 : ℕ) : ℝ)) ∧ Real.cos (Real.pi / ((3 : ℕ) : ℝ)) ≤ 1 / 2 := by
    push_cast; rw [Real.cos_pi_div_three]; exact ⟨le_rfl, le_rfl⟩
  have h6 := cos_half (a := 86602540378443864676372317075293608 / 10 ^ 35) (b := 86602540378443864676372317075293628 / 10 ^ 35) (m := 3) (by norm_num) h0 (by norm_num) (by norm_num) (by norm_num)
  have h12 := cos_half (a := 96592582628906828674974319972889726 / 10 ^ 35) (b := 96592582628906828674974319972889746 / 10 ^ 35) (m := 6) (by norm_num) h6 (by norm_num) (by norm_num) (by norm_num)
  have h24 := cos_half (a := 99144486137381041114455752692856277 / 10 ^ 35) (b := 99144486137381041114455752692856297 / 10 ^ 35) (m := 12) (by norm_num) h12 (by norm_num) (by norm_num) (by norm_num)
  have h48 := cos_half (a := 99785892323860350673806979127277750 / 10 ^ 35) (b := 99785892323860350673806979127277770 / 10 ^ 35) (m := 24) (by norm_num) h24 (by norm_num) (by norm_num) (by norm_num)
  have h96 := cos_half (a := 99946458747636564442983644624285984 / 10 ^ 35) (b := 99946458747636564442983644624286004 / 10 ^ 35) (m := 48) (by norm_num) h48 (by norm_num) (by norm_num) (by norm_num)
  have h192 := cos_half (a := 99986613790956178286274714906009992 / 10 ^ 35) (b := 99986613790956178286274714906010012 / 10 ^ 35) (m := 96) (by norm_num) h96 (by norm_num) (by norm_num) (by norm_num)
  have h384 := cos_half (a := 99996653391740110345760381057913901 / 10 ^ 35) (b := 99996653391740110345760381057913921 / 10 ^ 35) (m := 192) (by norm_num) h192 (by norm_num) (by norm_num) (by norm_num)
  have h768 := cos_half (a := 99999163344435064914755862056883460 / 10 ^ 35) (b := 99999163344435064914755862056883480 / 10 ^ 35) (m := 384) (by norm_num) h384 (by norm_num) (by norm_num) (by norm_num)
  have h1536 := cos_half (a := 99999790835890018104166372432685037 / 10 ^ 35) (b := 99999790835890018104166372432685057 / 10 ^ 35) (m := 768) (by norm_num) h768 (by norm_num) (by norm_num) (by norm_num)
  exact h1536

theorem cos_256 : ((99992470183914454092164649119638312 / 10 ^ 35 : ℝ) ≤ Real.cos (Real.pi / ((256 : ℕ) : ℝ)) ∧ Real.cos (Real.pi / ((256 : ℕ) : ℝ)) ≤ 99992470183914454092164649119638332 / 10 ^ 35) := by
  have h0 : (0 : ℝ) ≤ Real.cos (Real.pi / ((2 : ℕ) : ℝ)) ∧ Real.cos (Real.pi / ((2 : ℕ) : ℝ)) ≤ 0 := by
    push_cast; rw [Real.cos_pi_div_two]; exact ⟨le_rfl, le_rfl⟩
  have h4 := cos_half (a := 70710678118654752440084436210484893 / 10 ^ 35) (b := 70710678118654752440084436210484913 / 10 ^ 35) (m := 2) (by norm_num) h0 (by norm_num) (by norm_num) (by norm_num)
  have h8 := cos_half (a := 92387953251128675612818318939678818 / 10 ^ 35) (b := 92387953251128675612818318939678838 / 10 ^ 35) (m := 4) (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num)
  have h16 := cos_half (a := 98078528040323044912618223613423893 / 10 ^ 35) (b := 98078528040323044912618223613423913 / 10 ^ 35) (m := 8) (by norm_num) h8 (by norm_num) (by norm_num) (by norm_num)
  have h32 := cos_half (a := 99518472667219688624483695310947982 / 10 ^ 35) (b := 99518472667219688624483695310948002 / 10 ^ 35) (m := 16) (by norm_num) h16 (by norm_num) (by norm_num) (by norm_num)
  have h64 := cos_half (a := 99879545620517239271477160475910059 / 10 ^ 35) (b := 99879545620517239271477160475910079 / 10 ^ 35) (m := 32) (by norm_num) h32 (by norm_num) (by norm_num) (by norm_num)
  have h128 := cos_half (a := 99969881869620422011576564966617209 / 10 ^ 35) (b := 99969881869620422011576564966617229 / 10 ^ 35) (m := 64) (by norm_num) h64 (by norm_num) (by norm_num) (by norm_num)
  have h256 := cos_half (a := 99992470183914454092164649119638312 / 10 ^ 35) (b := 99992470183914454092164649119638332 / 10 ^ 35) (m := 128) (by norm_num) h128 (by norm_num) (by norm_num) (by norm_num)
  exact h256

end PromotedCentres
