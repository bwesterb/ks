import ExcludedRows.BoxSound

/-!
# The table for the leaves
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace ExcludedRows

set_option maxRecDepth 100000

open TriangleRules (E)
open TwoAverages Polygon Mates SharedWinner BlockedCandidates TwentyFiveExtra
open PatternRule (dir)

/-- `10¹⁵ G` at `k + 1` ticks, rounded down. -/
def gk (k : ℕ) : ℕ := (fun m => (3 * m ^ 2 * 10 ^ 30 + m ^ 4) / (3 * 10 ^ 45)) (CL.getD (k + 1) 0).toNat

def lftOk (j k : ℕ) : Bool := Nat.beq (LFT.getD j 0) 0 || Nat.ble (LFT.getD j 0) (2040000 * gk k / 10 ^ 15) || Nat.ble (LFT.getD j 0) (2040000 * gk k / 10 ^ 15 + goN k (k + 1) 0 Wd (Rows.getD j []) * 12028 / 10 ^ 12)

def lftAt (a : ℕ) : Bool := (List.range 3).all fun j => (List.range 240).all fun k => lftOk (a + j) k

theorem lft_0 : lftAt 0 = true := by decide +kernel
theorem lft_1 : lftAt 3 = true := by decide +kernel
theorem lft_2 : lftAt 6 = true := by decide +kernel
theorem lft_3 : lftAt 9 = true := by decide +kernel
theorem lft_4 : lftAt 12 = true := by decide +kernel
theorem lft_5 : lftAt 15 = true := by decide +kernel
theorem lft_6 : lftAt 18 = true := by decide +kernel
theorem lft_7 : lftAt 21 = true := by decide +kernel
theorem lft_8 : lftAt 24 = true := by decide +kernel
theorem lft_9 : lftAt 27 = true := by decide +kernel
theorem lft_10 : lftAt 30 = true := by decide +kernel
theorem lft_11 : lftAt 33 = true := by decide +kernel

end ExcludedRows
