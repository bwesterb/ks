import FiveMoreRays.Facts

/-!
# The numbers of the text about colourings, on the lists of colourings used by the search

`col S.NC i` is the set of the listed colourings (as a bit mask) with the ray `i` at 0.  That each listed set is a colouring is `syOKX`
(fields `ind`, `met`); that no colouring is missing is not needed and not claimed here.
-/

namespace FiveMoreRays.Machine

/-- The pairs of rays that are never both 0 in the listed colourings. -/
def neverBoth (S : Sy) : List (ℕ × ℕ) :=
  (List.range S.n).flatMap fun i => ((List.range i).filter fun j => Nat.beq (Nat.land (col S.NC i) (col S.NC j)) 0).map fun j => (j, i)

/-- 051h, fact 1, and 051i: no pair in the first system, only 17, 18 in the second, none in the two systems of 051i. -/
theorem fact1 : neverBoth syA = [] ∧ neverBoth syB = [(17, 18)] ∧ neverBoth syC = [] ∧ neverBoth syD = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The number of members of a set of colourings. -/
def size (m : ℕ) : ℕ := (bits 32 m).length

/-- 051h, fact 2: eight colourings with 17 at 0, eight with 18 at 0. -/
theorem fact2_eight : size (col syB.NC 17) = 8 ∧ size (col syB.NC 18) = 8 := by constructor <;> decide +kernel

/-- 051h, fact 2: at most seven of the eight have both ends of one of two pairs outside `{17, 18}` at 1. -/
theorem fact2_seven : ∀ i ∈ [17, 18], ∀ a < 17, ∀ a' < a, ∀ b < 17, ∀ b' < b,
    Nat.beq (clr (col syB.NC i) (Nat.lor (Nat.land (col syB.C a) (col syB.C a')) (Nat.land (col syB.C b) (col syB.C b')))) 0 = false := by
  decide +kernel

/-- The numbers of listed colourings: 21, 20, 20, 32. -/
theorem listed : syA.nc = 21 ∧ syB.nc = 20 ∧ syC.nc = 20 ∧ syD.nc = 32 := by decide +kernel

/-- The second row of the tables, "constructed groups": the length of the first list of the search (first constructed rays):
79, 65, 66, 95. -/
theorem second_row : firstPairsA.length = 79 ∧ firstPairsB.length = 65 ∧ firstPairsC.length = 66 ∧ firstPairsD.length = 95 := by decide +kernel

end FiveMoreRays.Machine
