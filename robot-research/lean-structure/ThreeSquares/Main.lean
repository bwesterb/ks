import ThreeSquares.Space
import ThreeSquares.Eleven
import ThreeSquares.Whole00
import ThreeSquares.Whole01
import ThreeSquares.Whole02
import ThreeSquares.Whole03
import ThreeSquares.Whole04
import ThreeSquares.Whole05
import ThreeSquares.Whole06
import ThreeSquares.Whole07
import ThreeSquares.Whole08
import ThreeSquares.Whole09
import ThreeSquares.Whole10
import ThreeSquares.Whole11
import ThreeSquares.Whole12
import ThreeSquares.Whole13
import ThreeSquares.Whole14
import ThreeSquares.Whole15
import ThreeSquares.Whole16

/-!
# Main theorems

Parts 1 and 2 are the theorems `threeSquares`, `baseSum`, `pathRule`, `baseFits`,
`baseFitsAngles`, `baseFitsAlways` of `Space.lean`; `sound` is in `Checker.lean`.
Here: part 3 for the two lists of graphs, and the axioms of everything.
-/

namespace ThreeSquares

/-- None of the 15 graphs is embeddable; not even with several vertices on one line. -/
theorem eleven : elevenGraphs.length = 15 ∧ ∀ s ∈ elevenGraphs, NoRays s ∧ NotEmbeddable s :=
  ⟨rfl, fun s h => ⟨(elevenGraphs_certified s h).noRays, (elevenGraphs_certified s h).noRays.notEmbeddable⟩⟩

/-- Every graph of the list has a valid certificate. -/
theorem whole_certified : ∀ s ∈ wholeGraphs, Certified s := by
  intro s h
  simp only [wholeGraphs, List.mem_append] at h
  rcases h with ((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact whole00_certified s h
  · exact whole01_certified s h
  · exact whole02_certified s h
  · exact whole03_certified s h
  · exact whole04_certified s h
  · exact whole05_certified s h
  · exact whole06_certified s h
  · exact whole07_certified s h
  · exact whole08_certified s h
  · exact whole09_certified s h
  · exact whole10_certified s h
  · exact whole11_certified s h
  · exact whole12_certified s h
  · exact whole13_certified s h
  · exact whole14_certified s h
  · exact whole15_certified s h
  · exact whole16_certified s h

/-- None of the 1622 graphs is embeddable; not even with several vertices on one line. -/
theorem whole : wholeGraphs.length = 1622 ∧ ∀ s ∈ wholeGraphs, NoRays s ∧ NotEmbeddable s := by
  refine ⟨by decide +kernel, fun s h => ?_⟩
  have := (whole_certified s h).noRays
  exact ⟨this, this.notEmbeddable⟩

end ThreeSquares

open ThreeSquares
#print axioms threeSquares
#print axioms baseSum
#print axioms pathRule
#print axioms baseFits
#print axioms baseFitsAngles
#print axioms baseFitsAlways
#print axioms sound
#print axioms eleven
#print axioms whole
