import DenseFifteen.Cover

/-! The checks of the data and of the rows. -/

set_option maxRecDepth 100000

namespace DenseFifteen

open FourLoose

theorem ok0 : okB dt0 = true := by decide +kernel
theorem ok1 : okB dt1 = true := by decide +kernel
theorem ok2 : okB dt2 = true := by decide +kernel
theorem sokA : selA.all (selOk 18 dt0.P []) = true := by decide +kernel
theorem sok0 : selH0.all (selOk 21 dt0.P [18, 19, 20]) = true := by decide +kernel
theorem sok1 : selH1.all (selOk 21 dt1.P [18, 19, 20]) = true := by decide +kernel
theorem sok2 : selH2.all (selOk 21 dt2.P [18, 19, 20]) = true := by decide +kernel
theorem rowsA : rowsN 18 (sure exE) (refX dt0.P heads3) rdA hitA selA ttA ltA = true := by decide +kernel
theorem rows0 : rowsN 21 (sure (exH 10 11 2 17)) (refN dt0.P) rdH0 hitH0 selH0 ttH0 ltH0 = true := by decide +kernel
theorem rows1 : rowsN 21 (sure (exH 1 4 9 14)) (refN dt1.P) rdH1 hitH1 selH1 ttH1 ltH1 = true := by decide +kernel
theorem rows2 : rowsN 21 (sure (exH 0 3 12 13)) (refN dt2.P) rdH2 hitH2 selH2 ttH2 ltH2 = true := by decide +kernel

lemma sel_len : selA.length = 12 ∧ selH0.length = 8 ∧ selH1.length = 5 ∧ selH2.length = 6 := by decide


/-! ### Finite facts about the lists of bases -/

lemma mates_ten : ∀ i j : Fin 17, Mates i j → ∃ b ∈ tenBases, i ∈ [b.1, b.2.1, b.2.2] ∧ j ∈ [b.1, b.2.1, b.2.2] := by decide +kernel
lemma eleven_all : ∀ i : Fin 18, ∃ b ∈ elevenBases, i = b.1 ∨ i = b.2.1 ∨ i = b.2.2 := by decide +kernel
lemma elevens_eq : elevens = elevenBases.map fun b => (b.1.1, b.2.1.1, b.2.2.1) := by decide +kernel
lemma eleven_cases : ∀ b ∈ elevenBases, b = (15, 16, 17) ∨ ∃ b' ∈ tenBases, b = (b'.1.castSucc, b'.2.1.castSucc, b'.2.2.castSucc) := by decide +kernel
lemma eleven_of_ten : ∀ b' ∈ tenBases, (b'.1.castSucc, b'.2.1.castSucc, b'.2.2.castSucc) ∈ elevenBases := by decide +kernel
lemma mates_am : ∀ i < 17, ∀ j < 17, Nat.testBit (am i) j = true → Mates (Fin.ofNat 17 i) (Fin.ofNat 17 j) := by
  have h : ((List.range 17).all fun i => (List.range 17).all fun j => !Nat.testBit (am i) j || decide (Mates (Fin.ofNat 17 i) (Fin.ofNat 17 j))) = true := by
    decide +kernel
  intro i hi j hj t
  have k := List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  rw [t] at k; simpa using k
lemma am_lt : ∀ i < 17, am i < 2 ^ 17 := by decide +kernel
lemma home_ne : ∀ k : Fin 17, k.1 < 13 → (home k).1 ≠ (home k).2 := by decide

end DenseFifteen
