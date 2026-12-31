import UsefulAngles.Lines
import FivePrices.Main

/-!
# Useful right angles on the lines of `flat12.txt` (086): the theorems

READ THIS.  Section 1 (`inequality`, `nearSets`), `fourInterior`, `twelveBases`, `sixPaths` assume nothing beyond what they say.  `types`, `table_says`: `SixUntouched.LoadBound` (057zh) and `OrdinaryPairs` (066i).
`tableTheorem`: also the seventeen lower bounds for `E`.  `line33`, `line41` and the other five lines of 066h: only the six cited results of `HigherCounts.Cited` (057zh is one of them) and 066i.
-/

namespace UsefulAngles

/-- **The table**, from its lower bounds for `E`. -/
theorem tableTheorem (L : SixUntouched.LoadBound) (O : OrdinaryPairs) (A : ∀ r ∈ table, HigherCounts.AtLeast r.i r.e) :
    ∀ p ∈ ([(31, 1), (32, 2), (33, 6), (39, 2), (40, 1), (41, 2), (43, 2), (44, 5), (45, 9), (46, 3), (47, 1), (48, 1), (49, 4), (50, 4), (51, 6), (52, 10), (53, 8)] : List (ℕ × ℕ)), UsefulPairs p.1 p.2 := by
  have k : ∀ p ∈ ([(31, 1), (32, 2), (33, 6), (39, 2), (40, 1), (41, 2), (43, 2), (44, 5), (45, 9), (46, 3), (47, 1), (48, 1), (49, 4), (50, 4), (51, 6), (52, 10), (53, 8)] : List (ℕ × ℕ)),
      ∃ r ∈ table, r.i = p.1 ∧ 2 * (p.2 : ℤ) ≤ r.B + 1 := by simp [table, Entry.B]
  intro p hp
  obtain ⟨r, hr, e, h⟩ := k p hp
  rw [← e]; exact useful_of L O (List.mem_append_left _ hr) (A r hr) h

/-- **The seven lines of 066h**, from its theorem. -/
theorem sevenLines (C : HigherCounts.Cited) (O : OrdinaryPairs) : UsefulPairs 33 6 ∧ UsefulPairs 41 2 ∧ UsefulPairs 44 5 ∧ UsefulPairs 51 6 ∧ UsefulPairs 45 9 ∧ UsefulPairs 52 10 ∧ UsefulPairs 53 8 := by
  obtain ⟨a, b⟩ := FivePrices.sevenPatterns C
  exact ⟨useful_of C.load O (r := ⟨33, 1, 0, 2, 28⟩) (by simp [table]) (a 33 (by simp)) (by norm_num [Entry.B]), useful_of C.load O (r := ⟨41, 2, 0, 6, 28⟩) (by simp [table]) (a 41 (by simp)) (by norm_num [Entry.B]),
    useful_of C.load O (r := ⟨44, 1, 0, 4, 28⟩) (by simp [table]) (a 44 (by simp)) (by norm_num [Entry.B]), useful_of C.load O (r := ⟨51, 1, 0, 2, 28⟩) (by simp [table]) (a 51 (by simp)) (by norm_num [Entry.B]),
    useful_of C.load O (r := ⟨45, 0, 0, 2, 29⟩) (by simp [table]) (b 45 (by simp)) (by norm_num [Entry.B]), useful_of C.load O (r := ⟨52, 0, 0, 0, 29⟩) (by simp [table]) (b 52 (by simp)) (by norm_num [Entry.B]),
    useful_of C.load O (r := ⟨53, 0, 0, 4, 29⟩) (by simp [table]) (b 53 (by simp)) (by norm_num [Entry.B])⟩

/-- **The head of the text**: at least six useful pairs on line 33, at least two on line 41. -/
theorem line33 (C : HigherCounts.Cited) (O : OrdinaryPairs) : UsefulPairs 33 6 := (sevenLines C O).1
theorem line41 (C : HigherCounts.Cited) (O : OrdinaryPairs) : UsefulPairs 41 2 := (sevenLines C O).2.1

end UsefulAngles
