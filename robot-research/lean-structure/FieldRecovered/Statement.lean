import EveryDeletion.Main

/-!
# When an interior removes the last square root (math-model 107k): statements

From other libraries: `RayCritical x`: nonzero vectors on different lines in Euclidean 3-space without a colouring, and without any single ray there is a colouring; `orthGraph x`: the graph of
ALL right angles; `Base G a b c`: three pairwise joined rays; `IsOneFailure G S F`: `F 0, F 1, F 2` is a base, `S` is independent, contains no `F i`, and meets every other base;
`reached x S`: the rays found from `S` by common perpendiculars; `cosField x`: the field `K` of the squared cosines of all rays; `partField x S`: the field `L` of those of the rays of `S`.
-/

open scoped InnerProductSpace
open TriangleRules OneFailure

namespace FieldRecovered

variable {V : Type} {x : V → E} {S : Set V} {F : Fin 3 → V}

/-- The interiors: the members of `S` with three nonzero coordinates in `F`. -/
def interiors (x : V → E) (S : Set V) (F : Fin 3 → V) : Set V := {t | t ∈ S ∧ ∀ i, ⟪x (F i), x t⟫_ℝ ≠ 0}

/-- `v` is on the line of the vector with coordinates `q` in the frame `f`. -/
def On (x : V → E) (f : Fin 3 → E) (v : V) (q : Fin 3 → ℝ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ ∀ i, ⟪f i, x v⟫_ℝ = r * q i

/-- The ray (2) of the text: `(1, αβ, -β) - αβγ (1, α'β', -β')`. -/
def ray2 (α α' β β' γ : ℝ) : Fin 3 → ℝ := ![1 - α * β * γ, α * β - α * β * γ * (α' * β'), -β + α * β * γ * β']

/-- **The exceptional form of the theorem**, in an orthonormal frame `f` along the axes `F` in a cyclic order: `S` has just two blockers `(0,1,α)`, `(0,1,α')` of the axis 0 with slopes of one
sign, just two blockers `(β,0,1)`, `(β',0,1)` of the axis 1 and `(1,γ,0)`, `(1,γ',0)` of the axis 2 with slopes of opposite signs; relations (1); every other member is one of four interiors;
and two to four of these are present. -/
structure Special (x : V → E) (S : Set V) (F : Fin 3 → V) (f : Fin 3 → E) (α α' β β' γ γ' : ℝ) : Prop where
  frame : Orthonormal ℝ f
  axes : ∃ c : Fin 3, ∀ i, ∃ r : ℝ, x (F (i + c)) = r • f i
  pos : 0 < α ∧ α < α'
  neg : β * β' < 0 ∧ γ * γ' < 0
  prod : α * α' * (β * β') * (γ * γ') = 1
  rel : 1 + β * β' + α * α' * (β * β') = 0
  blockers : ∃ s s' q q' p p' : V, S = {s, s', q, q', p, p'} ∪ interiors x S F ∧ s ≠ s' ∧ q ≠ q' ∧ p ≠ p' ∧ On x f s ![0, 1, α] ∧ On x f s' ![0, 1, α'] ∧
    On x f q ![β, 0, 1] ∧ On x f q' ![β', 0, 1] ∧ On x f p ![1, γ, 0] ∧ On x f p' ![1, γ', 0]
  four : ∀ t ∈ interiors x S F, ∃ b b' c, ((b = β ∧ b' = β') ∨ (b = β' ∧ b' = β)) ∧ (c = γ ∨ c = γ') ∧ On x f t (ray2 α α' b b' c)
  number : 2 ≤ (interiors x S F).ncard ∧ (interiors x S F).ncard ≤ 4

/-- **The theorem of 107k.** -/
def Theorem107k : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V), OneCut.RayCritical x → Fintype.card V ≤ 31 → IsOneFailure (orthGraph x) S F →
  SevenPairs.reached x S = Set.univ → (interiors x S F).Nonempty → CosineField.cosField x = LinearRelations.partField x S ∨ ∃ f α α' β β' γ γ', Special x S F f α α' β β' γ γ'

end FieldRecovered
