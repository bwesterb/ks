import DenseStarts.Main

/-!
# Controls
-/

open Classical Finset TriangleRules
open TwoThreefold (bases)
namespace DenseStarts

/-- **A base alone never gives a further ray**, so "two more rays" cannot be "no more rays". -/
theorem base_alone {V : Type} [Fintype V] {x : V → E} (h : IsKS x) {B : Finset V} (hB : B ∈ bases (orthGraph x))
    (h4 : 4 ≤ Fintype.card V) : ¬Fills x B := by
  intro hf
  have hT : LooseFull.Thin (orthGraph x) := fun _ _ _ _ huv a b c d => LooseFull.one_normal h huv a b c d
  have c : SevenStarts.Closed (orthGraph x) B := fun a ha b hb v hab va vb =>
    LooseFull.mem_of_two hT hB ha hb hab va.symm vb.symm
  have : Fintype.card V ≤ B.card := by
    rw [← card_univ]; exact card_le_card fun v _ => c.built (hf v)
  rw [LooseFull.base_card hB] at this; omega

/-- With the bounds by hand the arithmetic fails at 69 right angles on 29 rays and at 71 on 30, and with the values
of 104f at 68 and 71, for the same `s0` and `h`. -/
theorem thresholds : ¬RowOK Uhand 29 69 7 15 ∧ ¬RowOK Uhand 30 71 8 16 ∧ ¬RowOK Udense 29 68 7 14 ∧
    ¬RowOK Udense 30 71 7 14 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · first
      | exact absurd (h.low 9 (by norm_num) (by norm_num)) (by decide)
      | exact absurd h.closed (by decide +kernel)
      | exact absurd h.six (by decide +kernel)
  · first
      | exact absurd (h.low 9 (by norm_num) (by norm_num)) (by decide)
      | exact absurd h.closed (by decide +kernel)
      | exact absurd h.six (by decide +kernel)
  · first
      | exact absurd (h.low 9 (by norm_num) (by norm_num)) (by decide)
      | exact absurd h.closed (by decide +kernel)
      | exact absurd h.six (by decide +kernel)
  · first
      | exact absurd (h.low 9 (by norm_num) (by norm_num)) (by decide)
      | exact absurd h.closed (by decide +kernel)
      | exact absurd h.six (by decide +kernel)

end DenseStarts
