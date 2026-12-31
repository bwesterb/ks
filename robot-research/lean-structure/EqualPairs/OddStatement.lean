import ThreeColours.Statement18
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# An odd number of colourings in which every ray is 1 an odd number of times: definitions and statements (math-model 057zzbg)

Definitions and statements (as `Prop`s) only.  From `ThreeColours`: `Covered G` (every vertex is in a triangle), `IsColouring G c` (`c` is the set of ones of a KS colouring), `Search16`, `Search17`, `Search18`
(the searches of 073 and 073c, only ever hypotheses), `shape a` (the seventeen rays of the choice `a` in 073).
-/

open TriangleRules
open SevenAndThree (RealRays)
open ThreeColours (Covered IsColouring Search16 Search17 Search18 shape)

namespace EqualPairs

section
variable {V : Type} [DecidableEq V]

/-- How often `v` is 1 in the colourings of the list `L`. -/
def times (L : List (Finset V)) (v : V) : ℕ := L.countP fun c => decide (v ∈ c)

/-- **An odd cover by `n` colourings** (repetitions allowed): every vertex is 1 an odd number of times. -/
def OddCover (G : SimpleGraph V) (n : ℕ) : Prop := ∃ L : List (Finset V), L.length = n ∧ (∀ c ∈ L, IsColouring G c) ∧ ∀ v, Odd (times L v)

/-- The vector over two elements with ones at `c`. -/
def indicator (c : Finset V) : V → ZMod 2 := fun v => if v ∈ c then 1 else 0
end

/-- **From 051e** (a hypothesis): among at most 19 real rays every ray is 1 in some colouring. -/
def EveryRayOne : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RealRays x → Fintype.card V ≤ 19 → ∀ v, ∃ c, IsColouring (orthGraph x) c ∧ v ∈ c

/-- **057zzbg, covered rays**: five colourings suffice through 18 rays. -/
def FiveSuffice : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), RealRays x → Covered (orthGraph x) → Fintype.card V ≤ 18 → OddCover (orthGraph x) 5

/-- **057zzbg, the theorem**: through 18 rays, coverage optional, an odd number of colourings is an odd cover. -/
def OddThrough18 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), RealRays x → Fintype.card V ≤ 18 → ∃ n, Odd n ∧ OddCover (orthGraph x) n

/-- **Five is sharp**: the 81 families of 073 are covered, have an odd cover by five colourings, and none by one or three. -/
def FiveSharp : Prop := ∀ a, RealRays (shape a) ∧ Covered (orthGraph (shape a)) ∧ OddCover (orthGraph (shape a)) 5 ∧ ∀ n < 5, Odd n → ¬OddCover (orthGraph (shape a)) n

/-- **An odd cover by three colourings** of a covered graph is a proper three-colouring. -/
def ThreeIsProper : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Covered G → (OddCover G 3 ↔ G.Colorable 3)

/-- **Five colourings**: in every base the counts are 3, 1, 1, and the vertices with count 3 are the ones of a KS colouring. -/
def ThreeOneOne : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L : List (Finset V)), L.length = 5 → (∀ c ∈ L, IsColouring G c) → (∀ v, Odd (times L v)) →
  (∀ t, G.IsNClique 3 t → ∃ v ∈ t, times L v = 3 ∧ ∀ w ∈ t, w ≠ v → times L w = 1) ∧ IsColouring G (Finset.univ.filter fun v => times L v = 3)

/-- **The reduction**: an odd cover of the covered part (the rays in some base), and for every other ray a colouring in which it is 1, give an odd cover. -/
def Reduction : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V), (∀ t, G.IsNClique 3 t → t ⊆ S) → (∃ n, Odd n ∧ ∃ L : List (Finset V), L.length = n ∧ (∀ c ∈ L, IsColouring G c ∧ c ⊆ S) ∧
  ∀ v ∈ S, Odd (times L v)) → (∀ v ∉ S, ∃ c, IsColouring G c ∧ v ∈ c) → ∃ n, Odd n ∧ OddCover G n

/-- **Equivalently**: the all-ones vector is in the affine hull of the colourings over two elements. -/
def AffineHull : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), (∃ n, Odd n ∧ OddCover G n) ↔ (fun _ => 1 : V → ZMod 2) ∈ affineSpan (ZMod 2) {u | ∃ c, IsColouring G c ∧ u = indicator c}

/-- **The consequence**: for all weights modulo two some colouring has the total weight of all rays; and an identity that holds for all colourings holds for the all-ones vector. -/
def Parity : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), (∃ n, Odd n ∧ OddCover G n) →
  (∀ w : V → ZMod 2, ∃ c, IsColouring G c ∧ ∑ v ∈ c, w v = ∑ v, w v) ∧ (∀ H : Finset V, ∃ c, IsColouring G c ∧ (H ∩ c).card % 2 = H.card % 2) ∧
  ∀ (w : V → ZMod 2) (β : ZMod 2), (∀ c, IsColouring G c → ∑ v ∈ c, w v = β) → ∑ v, w v = β

/-- **Fewer conditions**: an odd cover of a graph is one of every graph with fewer edges. -/
def FewerConditions : Prop := ∀ (V : Type) [DecidableEq V] (G H : SimpleGraph V) (n : ℕ), H ≤ G → OddCover G n → OddCover H n

end EqualPairs
