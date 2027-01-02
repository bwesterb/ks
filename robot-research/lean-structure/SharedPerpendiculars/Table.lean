import NoSharedExtra.Table

/-! # The table of section 2 and the pairs of codes -/

namespace SharedPerpendiculars.Table
open PendantPairs.Table

/-- The number of odd components after deleting the full bases too: a path of `n` bases loses its `a` full ends. -/
def o (s : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : ℕ := (s.1.1 - s.1.2) % 2 + (s.2.1.1 - s.2.1.2) % 2 + (s.2.2.1.1 - s.2.2.1.2) % 2 + s.2.2.2 % 2

/-- **The table**, for the 78 codes of 094e: a row for each number `f` of full bases; the columns `f + o = 1, 3, 5`, that is `ν = 6, 5, 4`.  In all there are 18, 45 and 15. -/
theorem table : (List.range 4).map (fun f => [1, 3, 5].map fun k => codes.countP fun s => full s = f ∧ f + o s = k) = [[14, 15, 0], [4, 20, 3], [0, 10, 8], [0, 0, 4]] ∧
    [1, 3, 5].map (fun k => codes.countP fun s => full s + o s = k) = [18, 45, 15] ∧ codes.length = 78 := by decide +kernel

/-- **The fifteen pairs of codes**: the seven rows here, the seven of 094f, and 44. -/
theorem fifteen : ((List.range 5).flatMap fun k => (List.range 5).filterMap fun l => if k ≤ l then some (k, l) else none).Perm
    ([(1, 3), (1, 2), (1, 1), (0, 3), (0, 2), (0, 1), (0, 0)] ++ [(3, 4), (2, 4), (3, 3), (2, 3), (1, 4), (2, 2), (0, 4)] ++ [(4, 4)]) := by decide +kernel

end SharedPerpendiculars.Table
