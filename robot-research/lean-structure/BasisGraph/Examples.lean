import BasisGraph.Count
import BasisGraph.Reduce

/-! # A ring of five bases -/

open Finset
namespace BasisGraph

/-- Five bases in a ring: shared rays 0..4, private rays 5..9. -/
def ring5 (b : Fin 5) : Finset (Fin 10) := {b.castAdd 5, (b + 1).castAdd 5, b.natAdd 5}

instance (b : Fin 5) (r : Fin 10) : Decidable (r ∈ ring5 b) := inferInstanceAs (Decidable (r ∈ (_ : Finset _)))

theorem ring5_str : Str ring5 := by
  have a : ∀ p q : Fin 10, (G ring5).Adj p q ↔ p ≠ q ∧ ∃ b, p ∈ ring5 b ∧ q ∈ ring5 b := fun _ _ => Iff.rfl
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  simp only [a]; decide +kernel

/-- Eleven colourings of the bases alone: one for each matching of the ring. -/
theorem ring5_count : #{S : Finset (Fin 10) | ∀ b, #(S ∩ ring5 b) = 1} = 11 := by decide +kernel

/-- No base of the ring can be deleted. -/
theorem ring5_tight : ∀ b, ¬Loose ring5 univ b := by unfold Loose cov; decide +kernel

end BasisGraph
