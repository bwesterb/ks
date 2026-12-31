import AngleTables.Rows

/-!
# One window for one blocker
-/

namespace VirtualContact

open AngleTables WeightedWinners

/-- One blocker at `lo … hi` steps of `π/768` from a mate: the finished problem with the bound `cap`, and `2625 cos² 2β ≤ red` in the window; `cap` leaves room for
three times the corrections. -/
structure Win1 (lo hi red cap : ℕ) (t : Task) : Prop where
  row : PT cap t
  sl : t.sl = [.n]
  wa : ∃ l, t.wof .n = (lo, hi, l)
  J : ∀ k ∈ List.range (hi + 2 - lo), 4 * tab 384 tJ ((lo + k : ℕ) : ℤ) ≤ 15 * red
  room : (cap : ℝ) + 2 * (-3609 + 29484.375 * (red / 2625)) ≤ 155000

end VirtualContact
