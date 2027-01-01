import ExternalSeven.Tight

/-!
# Control for the parity argument: opposite pairs matter
-/

open Classical Finset
namespace ExternalSeven

/-- Two opposite pairs, one occurrence in each quadrant. -/
theorem cnt_four (j : ZMod 4) : cnt (fun _ : ZMod 4 => 1) (col id (fun _ => 0) 0) j = 1 := by
  have : (univ.filter fun u : ZMod 4 => col id (fun _ => 0) 0 u = j) = {j} := by
    ext u; simp [col]
  unfold cnt; rw [this, sum_singleton]

/-- **"If `d = 0`, all counts are even" (101zi §2) is false for opposite pairs**: two opposite pairs at a
right angle, no single or adjacent occurrence, and all four counts are odd.  So in `parity` the
condition on the crossings of opposite pairs cannot be left out: all its other conditions hold here with
`D` empty. -/
theorem opposite_pairs_odd : let τ : ZMod 4 → ZMod 4 := fun u => u + 2
    (∀ u, τ (τ u) = u ∧ τ u ≠ u ∧ id (τ u) = id u + 2) ∧
    ((∑ _u : ZMod 4, 1 : ℕ) : ZMod 2) = 0 ∧
    ∀ j, ((cnt (fun _ : ZMod 4 => 1) (col id (fun _ => 0) 0) j : ℕ) : ZMod 2) = 1 := by
  refine ⟨by decide, by decide, fun j => ?_⟩
  rw [cnt_four]; rfl

end ExternalSeven
