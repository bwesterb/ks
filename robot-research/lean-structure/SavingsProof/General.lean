import SavingsProof.Main
import BlockedCandidates.General

/-!
# With other numbers in the remaining hypotheses

The generalisations of `BlockedCandidates.General`, without the table as a hypothesis.
-/

namespace SavingsProof

open BlockedCandidates

/-- (2) with the rebate `122963 - B/2` from any bound `B` in (3). -/
theorem second_any {B : ℝ} (hB : PairedMarks B) {r : ℕ} (hr : B + 2 * r ≤ 2 * 122963) : SecondInequality r := BlockedCandidates.second_any savings_table hB hr

theorem rays_29_any (hB : PairedMarks 131713) {J : ℕ → ℝ} (hJ : ThreeWinners J) (hj : ∀ k ≤ 3, J k ≤ 490000 + 60000 * k) : TwentyNine :=
  twenty_nine_any savings_table hB hJ hj

theorem rays_30_any (hB : PairedMarks 131713) (hM : MarkTurn) {J : ℕ → ℝ} (hJ : ThreeWinners J) (hj : ∀ k ≤ 3, J k ≤ 490000 + 60000 * k) : Thirty :=
  thirty_any savings_table hB hM hJ hj

end SavingsProof
