import PentagonCut.StatementPair

/-!
# Two forced ones on ten bases (057d): statements

Definitions and statements (as `Prop`s) only.  Source: math-model 057d (`type-costs/057d-virtual-contact.md`), by another model.
Main theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E`: Euclidean 3-space; `Cutting.IsRays x`: nonzero vectors on different lines; `Cutting.IsBase x t`: `t` consists of three rays
at right angles; `Cutting.bases x`: ALL bases among the rays; `TwoTerminals.absCos v w = |v · w| / (‖v‖ ‖w‖)`;
`PentagonCut.ForcedAt x F v`: `v` is in every set of rays that has no two at a right angle and meets every member of `F`.  Such a set has exactly one
ray in each member of `F`: these are the 0-1 assignments of the text.  All right angles between the rays count, also those outside the list.
-/

open TriangleRules Exchange Cutting

namespace VirtualContact

/-- The rays that occur in the bases of the list `F`. -/
def used {V : Type} (F : Finset (Finset V)) : Set V := {v | ∃ t ∈ F, v ∈ t}

/-- **057d, first assertion**: ANY ten bases; two rays that are 1 in every colouring of these ten have `|cos| > 1/3`, or at least 27 rays occur in the ten
bases.  There may be further bases (then a colouring need not have a 1 in them) and further rays. -/
def AnyTen : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (F : Finset (Finset V)) (a b : V), IsRays x → (∀ t ∈ F, IsBase x t) → F.card = 10 →
  PentagonCut.ForcedAt x F a → PentagonCut.ForcedAt x F b → a ≠ b → TwoTerminals.absCos (x a) (x b) ≤ 1 / 3 → 27 ≤ (used F).ncard

/-- **057d, second assertion**: if the ten bases are all bases among the rays, at least 28 rays occur in them. -/
def AllTen : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (a b : V), IsRays x → (Cutting.bases x).card = 10 →
  PentagonCut.ForcedAt x (Cutting.bases x) a → PentagonCut.ForcedAt x (Cutting.bases x) b → a ≠ b →
  TwoTerminals.absCos (x a) (x b) ≤ 1 / 3 → 28 ≤ (used (Cutting.bases x)).ncard

end VirtualContact
