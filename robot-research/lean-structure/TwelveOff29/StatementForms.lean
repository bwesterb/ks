import TwelveOff29.Statement
import TwelveOff29.Lines

/-!
# The searches one start form at a time: definitions

Here each of the sixteen searched lines has two hypotheses, in the form of `RootedFrames` (M517): a list `S` of labellings of the concrete line (`triples i`, 29 numbered rays, twelve numbered bases, the frame `frame i`) is
**complete**, and the search **excludes each form** in `S`.  `Complete`, `FormExcluded`, `Side`, `basesOf`: see `RootedFrames.Statement`.  The price is one more finite hypothesis, `OrdinaryInteriors.ListComplete`:
`flat12.txt` is complete.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open RootedFrames (basesOf Side Complete FormExcluded)
open OrdinaryInteriors (line count)

namespace TwelveOff29

open Place

/-- The sides at the plane `j`. -/
noncomputable def sideBases (i : ℕ) (lab : Fin 29 → Place) (j : Fin 3) : Finset (Finset (Fin 29)) := (basesOf (triples i)).filter fun t => Side lab j t

/-- **The further conditions on the labels** (`K` in `RootedFrames`): from one to three sides at each plane, and at the two ordinary axes every free normal (a plane ray in no base with the axis) is private
(087, section 1; 087e, section 1). -/
structure Labels (i : ℕ) (lab : Fin 29 → Place) : Prop where
  sides : ∀ j, 1 ≤ (sideBases i lab j).card ∧ (sideBases i lab j).card ≤ 3
  normals : ∀ j h s, j ≠ 2 → lab h = plane j s → (∀ t ∈ basesOf (triples i), frame i j ∈ t → h ∉ t) → count (line i) h = 1

/-- The permutation takes every base of the list to a base of the list. -/
def Preserves (i : ℕ) (σ : Equiv.Perm (Fin 29)) : Prop := ∀ t ∈ basesOf (triples i), t.map σ.toEmbedding ∈ basesOf (triples i)

/-- **The rules of the search of line `i`** (`R` in `RootedFrames`): those of `Rules`; on the lines 40, 44, 49, 53 fifteen interior rays and no extra pair of ordinary rays; on the lines 25, 26, 31, 32 no such pair, test 2 of
087e, and its test 1: the sum of `k` on the frame is largest among its images under the symmetries of the list (on the lines 26 and 32 the two middle bases of the path of six; on 25 and 31 it says nothing). -/
structure Further (i : ℕ) (G : SimpleGraph (Fin 29)) (lab : Fin 29 → Place) (l : Fin 3 → Fin 29 → ℝ) : Prop where
  rules : Rules G lab (frame i) l
  tight : i ∈ tightLines → NoPair G ∧ Fifteen lab
  matching : i ∈ matchingLines → NoPair G ∧ Rows G ∧ ∀ σ, Preserves i σ → ∑ j, load G (σ (frame i j)) ≤ ∑ j, load G (frame i j)

/-- **The two finite hypotheses of a line**: the list of forms is complete, and no form in it is without a colouring. -/
structure LineForms (i : ℕ) (S : Set (Fin 29 → Place)) : Prop where
  complete : Complete (frame i) (triples i) (Labels i) S
  excluded : ∀ lab ∈ S, FormExcluded (frame i) (triples i) (Further i) lab

end TwelveOff29
