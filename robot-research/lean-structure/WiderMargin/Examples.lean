import WiderMargin.Main
import EightMargin.Examples

/-! # Controls (math-model 056bp36) -/

open EightMargin

namespace WiderMargin.Examples

/-- **The slip in section 1 of the text**: in pattern A the third slot of base 4 is in no contact, so "every slot of every basis" is false. -/
theorem one_free : ∀ j, (4 : Fin 8) ≠ j → ¬Missing 4 j → patternA 4 j ≠ 2 := by decide

/-- It is the only unused slot of pattern A; pattern B has none (`usedB`). -/
theorem only_one : ∀ (i : Fin 8) (a : Fin 3), (i, a) ≠ (4, 2) → ∃ j, i ≠ j ∧ ¬Missing i j ∧ patternA i j = a := by decide

/-- The two tables stand for 26 contacts. -/
theorem twenty_six_pairs : (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ ¬Missing p.1 p.2).card = 26 := by decide

/-- The strip check finds the exact minimum: one unit more is refused (rows `b = 2` and `b = 5`). -/
theorem two119_sharp : rowOK 48 table2 119 1 10386562050297 = false := by decide +kernel

theorem sixty463_sharp : rowOK 60 table60 463 1 41296017755410 = false := by decide +kernel

/-- Row `b = 4`: with the first and the last index the check fails, so the omission of section 2 is needed here. -/
theorem four464_ends : rowOK 64 table4 464 0 41097981042016 = false := by decide +kernel

/-- `table60` does not have a better score of a full base, or a cheaper contact. -/
theorem table60_sharp : knotsOK 60 table60 87928395499 89388191941 406011902 = false ∧ knotsOK 60 table60 87928395498 89388191942 406011902 = false ∧
    knotsOK 60 table60 87928395498 89388191941 406011901 = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A wrong certificate is refused. -/
theorem wrong_edge : edgesOK 60 table60 59 [.c 4294967296] = false := by decide +kernel

/-- The margin of eight bases is less than `1/4`. -/
theorem not_quarter : ¬SevenApart.Margin 8 (1 / 4) := EightMargin.not_quarter

end WiderMargin.Examples
