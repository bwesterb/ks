import FivePrices.Statement
import FivePrices.Local
import FivePrices.RunA
import FivePrices.RunB
import FivePrices.RunN
import FivePrices.RunQ
import FivePrices.RunS
import FivePrices.RunZ
import HigherCounts.Main

/-!
# The five prices, and the theorem of 066h without assumed prices
-/

namespace FivePrices

open AngleTables
open TurnsHarmonic (cnt)
open HigherCounts (Row Sharp41 Sharp52 SpecialZero SpecialTwenty CentrePrice)

theorem none_of_cnt {s : Fin 1 → Bool} (h : cnt s = 0) : s = fun _ => false := by revert s; decide
theorem all_of_cnt {s : Fin 1 → Bool} (h : cnt s = 1) : s = fun _ => true := by revert s; decide

/-- **Code 11, `m = 1`, `q = 0`.** -/
theorem price_eleven : Row 1 1 1 0 false 474500 := by
  intro s hs
  obtain rfl := none_of_cnt hs
  refine price_of_task (fun p => if p then rA else rB) (by norm_num) (by norm_num) (lab := fun _ => .p) (fun p => ?_) fun i => ?_
  · cases p
    · exact ⟨rB_good, rfl, rfl, by decide, by decide, fun _ => by norm_num [rB], fun h => by simp [rB] at h, rB_ok, by norm_num [rB]⟩
    · exact ⟨rA_good, rfl, rfl, by decide, by decide, fun _ => by norm_num [rA], fun h => by simp [rA] at h, rA_ok, by norm_num [rA]⟩
  · simp [Lab.ratio]

/-- **Code 20, `m = 1`, `q = 0`**, ordinary strengths and the additional correction. -/
theorem price_twenty : Row 2 0 1 0 true 465000 := by
  intro s hs
  obtain rfl := none_of_cnt hs
  refine price_of_task (fun _ => rN) (by norm_num) (by norm_num) (lab := fun _ => .n) (fun p => ?_) fun i => ?_
  · exact ⟨rN_good, rfl, rfl, by decide, by decide, fun _ => by norm_num [rN], fun _ => ⟨rfl, fun _ => rfl⟩, rN_ok, by norm_num [rN]⟩
  · simp [Lab.ratio]

/-- **Code 20, `m = q = 1`.** -/
theorem price_twenty_one : Row 2 0 1 1 true 470000 := by
  intro s hs
  obtain rfl := all_of_cnt hs
  refine price_of_task (fun _ => rQ) (by norm_num) (by norm_num) (lab := fun _ => .n) (fun p => ?_) fun i => ?_
  · exact ⟨rQ_good, rfl, rfl, by decide, by decide, fun _ => by norm_num [rQ], fun h => by simp [rQ] at h, rQ_ok, by norm_num [rQ]⟩
  · simp [Lab.ratio]

/-- **The special edge, the end with code 20.** -/
theorem price_special_twenty : SpecialTwenty := by
  refine price_of_task (fun _ => rS) (by norm_num) (by norm_num) (lab := fun _ => .b) (fun p => ?_) fun i => ?_
  · exact ⟨rS_good, rfl, rfl, by decide, by decide, fun _ => by norm_num [rS], fun h => by simp [rS] at h, rS_ok, by norm_num [rS]⟩
  · simp [Lab.ratio]

/-- **The special edge, the end with code 00.** -/
theorem price_special_zero : SpecialZero := by
  refine price_of_task (fun _ => rZ) (by norm_num) (by norm_num) (lab := ![.p, .n]) (fun p => ?_) fun i => ?_
  · exact ⟨rZ_good, rfl, rfl, by decide, by decide, fun _ => by norm_num [rZ], fun h => by simp [rZ] at h, rZ_ok, by norm_num [rZ]⟩
  · fin_cases i <;> simp [Lab.ratio]

/-- **All five prices.** -/
theorem five : Five := ⟨price_eleven, price_twenty, price_twenty_one, price_special_zero, price_special_twenty⟩

/-- The hypothesis of line 41 in `HigherCounts`. -/
theorem sharp41 : Sharp41 := price_eleven
/-- The hypotheses of line 52 in `HigherCounts`. -/
theorem sharp52 : Sharp52 := ⟨price_twenty, price_twenty_one, price_special_zero, price_special_twenty⟩

/-- **Line 41**: at least 28 extra pairs; no price is assumed. -/
theorem line41 (C : HigherCounts.Cited) : HigherCounts.AtLeast 41 28 := HigherCounts.line41 C sharp41
/-- **Line 52**: at least 29 extra pairs; no price is assumed. -/
theorem line52 (C : HigherCounts.Cited) : HigherCounts.AtLeast 52 29 := HigherCounts.line52 C sharp52

/-- **The theorem of 066h**, from the six cited results alone. -/
theorem sevenPatterns (C : HigherCounts.Cited) : HigherCounts.SevenPatterns := HigherCounts.sevenPatterns C sharp41 sharp52

end FivePrices
