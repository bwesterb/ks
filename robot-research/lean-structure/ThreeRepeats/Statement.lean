import FiveRepeats.Main
import SharedPerpendiculars.Main

/-!
# Three repeated rays and two isolated pairs (math-model 107z): statements

`Nine G B`, `nm`, `sz`, `av`, `rep`, `times`: M632 (107w); `Repair`: M630; `Input`: the input of the runs of 090g (M633); `FiveRepeats.Centre B M t`: all three rays of `t` are repeated available rays. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open FewMarksPair (Compatible marks)
open FewMarksThirty (times Repair)
open FourMarksNine NineInPaths FiveRepeats

namespace ThreeRepeats

section
variable {V : Type} [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V)

/-- **The three conditions**: a list with one ray has no repeated ray; if all three rays of a list are repeated, two of its three neighbours have three rays; there are two lists with two rays each, none repeated, and no right
angle between them. -/
structure Conditions : Prop where
  single : ∀ t ∈ B, sz M t = 1 → ∀ v ∈ t, v ∉ rep B M
  centre : ∀ t, Centre B M t → ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ (∃ s ∈ B, s ≠ t ∧ a ∈ s ∧ sz M s = 3) ∧ ∃ s ∈ B, s ≠ t ∧ b ∈ s ∧ sz M s = 3
  pairs : ∃ s ∈ B, ∃ t ∈ B, s ≠ t ∧ sz M s = 2 ∧ sz M t = 2 ∧ (∀ v ∈ s, v ∉ rep B M) ∧ (∀ v ∈ t, v ∉ rep B M) ∧ ∀ a ∈ s, ∀ b ∈ t, a ∉ M → b ∉ M → ¬(orthGraph x).Adj a b

end

/-- **The runs of the table**, in two parts: no list of three repeated rays (the three kinds of paths), and one such list (the star).  (That these shapes are all is part of the hypothesis.) -/
def Run (star : Prop → Prop) : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V), Input x B M → #(av B M) = 19 → #(rep B M) = 3 → Conditions x B M → star (∃ t, Centre B M t) → False

/-- The two parts. -/
structure Runs : Prop where
  paths : Run Not
  star : Run id

/-- **The theorem of 107z.** -/
def Theorem107z : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, Nine (orthGraph x) B → nm B M = 5 → (∀ v, v ∉ M → times B v ≤ 2) → #(rep B M) = 3 → Conditions x B M → Repair (orthGraph x) B M

/-- **Section 1**: in a flat uncolourable family every compatible pair of ordinary rays with at most five marks and `ζ = 5` is part of an independent set that meets twelve bases. -/
def ZetaFive : Prop := ∀ (V : Type) [Fintype V] (x : V → E), LooseFull.Flat x → ∀ u v, Compatible (orthGraph x) u v → marks (orthGraph x) u v ≤ 5 → FewMarksFlat.zeta (orthGraph x) u v = 5 →
  ∃ I : Set V, u ∈ I ∧ v ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ 12 ≤ #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ I}

/-- **107v, section 1**: with at most five marks `ζ ≤ 5`. -/
def ZetaLe : Prop := ∀ (V : Type) [Fintype V] (x : V → E), LooseFull.Flat x → ∀ u v, Compatible (orthGraph x) u v → marks (orthGraph x) u v ≤ 5 → FewMarksFlat.zeta (orthGraph x) u v ≤ 5

end ThreeRepeats
