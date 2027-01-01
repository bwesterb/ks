import ExternalFourteen.Main

/-!
# Controls
-/

open BowTies QuadrantSwitches ExternalFifteen
namespace ExternalFourteen

namespace Kind

/-- The number of labels, the occurrences `g`, the extras `e`. -/
def labels (K : Kind) : ℕ := if K.second = none then 1 else 2
def g (K : Kind) : ℕ := sw K.first + (K.second.elim 0 sw)
def e (K : Kind) : ℕ := K.first.2.1 + K.first.2.2.2 + K.second.elim 0 fun s => s.2.1 + s.2.2.2
/-- `d`: one occurrence in all, or one at each of two labels. -/
def d (K : Kind) : ℕ := if K.g = 1 then 1 else if K.second.elim 0 sw = 1 then 2 else 0

end Kind

/-- The column `c` is the formula of the text, `c = e + (2h - g - d)/2`, in all sixteen rows. -/
theorem cost_formula (K : Kind) : 2 * K.cost + K.g + K.d = 2 * K.e + 2 * K.labels := by cases K <;> decide

/-- The column `D`: labels minus options; it is negative only for U. -/
theorem excess_formula (K : Kind) : K.excess = K.labels - so K.first - K.second.elim 0 so ∧ (K.excess < 0 ↔ K = .u) := by
  cases K <;> decide

/-- No two rows agree: the table has no repetition. -/
theorem rows_differ (K L : Kind) (h : K.first = L.first) (h' : K.second = L.second) : K = L := by
  cases K <;> cases L <;> first | rfl | (exfalso; revert h h'; decide)

/-- The order equation in three cases: seven U and one P at `p = 1` give 26 (below the bound 27); six U and one SINGLE
give 28; four U at `p = 0` give 30. -/
theorem order_control : (34 : ℤ) - 1 + 7 * Kind.excess .u + Kind.excess .p = 26 ∧
    (34 : ℤ) - 1 + 6 * Kind.excess .u + Kind.excess .single = 28 ∧ (34 : ℤ) - 0 + 4 * Kind.excess .u = 30 := by decide

/-- Reversal on a base with quadrants `1, 2, 3` (it misses 0) and ranks `1, 2, 3`: then it misses 1. -/
theorem flip_control : let q : Fin 3 → ZMod 4 := ![1, 2, 3]; let r : Fin 3 → ℕ := ![1, 2, 3]
    (∀ v, q v ≠ 0) ∧ (∀ v, flip q r v ≠ 1) ∧ flip q r = ![0, 3, 2] ∧ rev 4 r = ![3, 2, 1] := by decide

/-- A ray of the first group is reflected at another axis: from 1 to 1, not to 0. -/
theorem flip_first : let q : Fin 1 → ZMod 4 := ![1]; flip q ![0] 0 = 1 ∧ flip q ![1] 0 = 0 := by decide

end ExternalFourteen
