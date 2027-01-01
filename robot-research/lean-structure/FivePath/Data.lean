import FivePath.Statement

/-!
# The numbers of line 33, by computation

READ THIS.  `numbers`: seven rays are in two of the twelve bases, 22 in one; `line_eq`: `list33` is line 33 of the file; `meets`: each of the nine bases without an axis meets at most one other of them.
-/

set_option maxRecDepth 100000

namespace FivePath

/-- The number of bases through the ray `i`. -/
def num (i : Fin 29) : ℕ := (list33.filter fun t => decide (i ∈ t)).length

theorem line_eq : OrdinaryInteriors.line 33 = list33 := by decide +kernel
theorem list_nodup : list33.Nodup := by decide +kernel
theorem list_length : list33.length = 12 := rfl
theorem num_range : ∀ i, 1 ≤ num i ∧ num i ≤ 2 := by decide +kernel
theorem num_two : ∀ i, num i = 2 ↔ i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 11 ∨ i = 16 ∨ i = 21 := by decide +kernel
theorem covered : ∀ i, ∃ t ∈ list33, i ∈ t := by decide +kernel

/-- **Nine bases contain none of `x`, `y`, `z`**: the last nine of the list. -/
theorem away : (list33.map fun t => (List.finRange 3).all fun j => !decide (axes j ∈ t)) = [false, false, false, true, true, true, true, true, true, true, true, true] := by decide +kernel

/-- How many bases of the list meet each base, itself included.  `A` and `B` meet only `U` and `V`.  So **each of the nine bases without an axis meets at most one other of the nine**: at the start a free normal has weight
at most one in its group, and `5 - sᵢ ≥ 2`: the group bound removes no starting form (section 3). -/
theorem meets : (list33.map fun t => (list33.filter fun u => decide (∃ v ∈ t, v ∈ u)).length) = [3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1] := by decide +kernel

theorem near : ∀ (i : Fin 3) (v : Fin 29), (list33.any fun t => decide (axes i ∈ t) && decide (v ∈ t)) = true → v ∈ old ∨ ∃ j, v = axes j := by decide +kernel

end FivePath
