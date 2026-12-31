import BlockedCandidates.Main

/-!
# Generalisations

* `twenty_nine_any`, `thirty_any`: any bound `J k ≤ 490000 + 60000 k` for three winners.
* `second_any`: inequality (2) with the rebate `122963 - B/2` from any bound `B` in (3).
* `deleted_any`: inequality (5) with any constant.
* `second_turn` (in `Second.lean`): inequality (2) with the turns of the centres, for any number of bases; `delete_cover` (in `Delete.lean`): the cover of the sphere without one base.
-/

namespace BlockedCandidates

open Classical TriangleRules SinksCandidates
open FlatBudget

theorem second_any (hS : SavingsTable) {B : ℝ} (hB : PairedMarks B) {r : ℕ} (hr : B + 2 * r ≤ 2 * 122963) : SecondInequality r := second_of hS hB hr

theorem deleted_any {J : ℕ → ℝ} (hJ : ThreeWinners J) {c : ℕ} (hc : ∀ k ≤ 3, J k ≤ c + 60000 * k) : DeletedBase c := fun _ _ _ _ hx hT hF unc hB hl h1 h2 _ _ hab =>
  deleted hJ hc hx hT hF unc hB hl h1 h2 hab

theorem twenty_nine_any (hS : SavingsTable) (hB : PairedMarks 131713) {J : ℕ → ℝ} (hJ : ThreeWinners J) (hj : ∀ k ≤ 3, J k ≤ 490000 + 60000 * k) : TwentyNine :=
  twenty_nine_of hS hB hJ hj

theorem thirty_any (hS : SavingsTable) (hB : PairedMarks 131713) (hM : MarkTurn) {J : ℕ → ℝ} (hJ : ThreeWinners J) (hj : ∀ k ≤ 3, J k ≤ 490000 + 60000 * k) : Thirty :=
  thirty_of hS hB hM hJ hj

end BlockedCandidates
