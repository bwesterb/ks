import ProjectChoice.Main
import FourInteriors.Main

/-!
# Two ordinary choices at thirty rays (math-model 107zd section 4, and the consequence in 107zn): statements

`mul G v`: the number of bases through `v` (ordinary: two, private: one); `Compatible G u v`: different ordinary rays, not at a right angle; `marks G u v`: the marks they make in the bases they miss; `zeta G u v`: the number of
other ordinary rays at a right angle to one of them (common neighbours once). -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open FewMarksPair (Compatible marks)

namespace PairsAtThirty

/-- **A covered flat uncolourable family on thirty rays with thirteen bases.**  Extra right angles between ordinary rays, full bases and isolated bases are all allowed. -/
structure Flat30 {V : Type} [Fintype V] (x : V → E) : Prop where
  ks : IsKS x
  order : Fintype.card V = 30
  thirteen : #(bases (orthGraph x)) = 13
  once_or_twice : ∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2

/-- There are nine ordinary rays. -/
def NineOrdinary : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat30 x → #{v | mul (orthGraph x) v = 2} = 9

/-- **The criterion**: EVERY compatible pair of ordinary rays with at most five marks and `ζ ≤ 3` is part of an independent set that meets twelve of the thirteen bases. -/
def Criterion : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat30 x → ∀ u v, Compatible (orthGraph x) u v → marks (orthGraph x) u v ≤ 5 → FewMarksFlat.zeta (orthGraph x) u v ≤ 3 →
  ∃ I : Set V, u ∈ I ∧ v ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ 12 ≤ #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ I}

end PairsAtThirty
