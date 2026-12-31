import TwentyFiveExtra.Statement
import BlockedCandidates.Check

/-! # The degree checks, by the kernel: which `(M, H)` are left -/

namespace TwentyFiveExtra

open BlockedCandidates
open ElevenThrough28 (deg dec gr lv6 lv7)

/-- The data without inequality (5). -/
def noFive : Prm := ⟨price, tab, 57000, false⟩

/-- The rows that are left without (5). -/
def sk (i M H : ℕ) : Bool :=
  if i == 0 then rows1.contains (M, H) else if i == 9 then (rows2 ++ [(7, 0)]).contains (M, H) else (i == 1 || i == 8 || i == 13) && (M == 7 && H == 0)

theorem line1 : chkS (fun M H => rows1.contains (M, H)) full 29 24 (dec 7 (gr lv7 0)) = true := by decide +kernel
theorem line2 : chkS (fun M H => rows2.contains (M, H)) full 29 24 (dec 7 (gr lv7 9)) = true := by decide +kernel

theorem codes1 : codesOf (dec 7 (gr lv7 0)) = [0, 0, 2, 2, 2, 1] := by decide +kernel
theorem codes2 : codesOf (dec 7 (gr lv7 9)) = [0, 0, 1, 2, 4, 0] := by decide +kernel
theorem codes3 : codesOf (dec 7 (gr lv7 1)) = [0, 0, 0, 5, 0, 2] ∧ codesOf (dec 7 (gr lv7 8)) = [0, 1, 3, 0, 3, 0] ∧ codesOf (dec 7 (gr lv7 13)) = [0, 0, 4, 1, 2, 0] := by decide +kernel

def okA (i : ℕ) : Bool := chkS (sk i) noFive 29 24 (dec 7 (gr lv7 i))

theorem okA0 : ((List.range 10).all fun i => okA (0 + i)) = true := by decide +kernel
theorem okA1 : ((List.range 10).all fun i => okA (10 + i)) = true := by decide +kernel
theorem okA2 : ((List.range 10).all fun i => okA (20 + i)) = true := by decide +kernel
theorem okA3 : ((List.range 10).all fun i => okA (30 + i)) = true := by decide +kernel
theorem okA4 : ((List.range 10).all fun i => okA (40 + i)) = true := by decide +kernel

theorem okA_all : ∀ i < 50, okA i = true := by
  intro i hi
  obtain ⟨k, j, hk, hj, rfl⟩ : ∃ k j, k < 5 ∧ j < 10 ∧ i = 10 * k + j := ⟨i / 10, i % 10, by omega, by omega, by omega⟩
  interval_cases k
  · exact List.all_eq_true.1 okA0 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 okA1 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 okA2 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 okA3 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 okA4 j (List.mem_range.2 hj)

end TwentyFiveExtra
