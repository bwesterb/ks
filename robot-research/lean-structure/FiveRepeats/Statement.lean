import NineInPaths.Main

/-!
# Five repeated rays always suffice on nine bases (math-model 107x): statements

`Nine G B`, `nm`, `av`, `rep`, `times`: M632 (107w); `Repair`: M630; `Input`: the input of the runs of 090g (M633), used here too. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open FewMarksPair (Compatible marks)
open FewMarksThirty (times Repair)
open FourMarksNine NineInPaths

namespace FiveRepeats

/-- `t` is a *centre*: all three of its rays are repeated available rays. -/
def Centre {V : Type} [Fintype V] (B : Finset (Finset V)) (M : Set V) (t : Finset V) : Prop := t ∈ B ∧ ∀ v ∈ t, v ∈ rep B M

/-- **The first five rows of the table** (arms 1,1,1 / 1,1,1 / 1,1,2 / 1,1,3 / 1,2,2): seventeen available rays, five repeated, exactly one centre.  (That these five shapes are all is part of the hypothesis.) -/
def OneCentre : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V), Input x B M → #(av B M) = 17 → #(rep B M) = 5 → ∀ t, Centre B M t → (∀ s, Centre B M s → s = t) → False

/-- **The last row**: two centres with a common ray, which together hold the five repeated rays. -/
def TwoCentres : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V), Input x B M → #(av B M) = 17 → #(rep B M) = 5 → ∀ s t, Centre B M s → Centre B M t → s ≠ t → #(s ∩ t) = 1 →
  s ∪ t = rep B M → False

/-- **The theorem of 107x.** -/
def Theorem107x : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, Nine (orthGraph x) B → nm B M ≤ 5 → (∀ v, v ∉ M → times B v ≤ 2) → #(rep B M) = 5 → Repair (orthGraph x) B M

/-- **The corollary**: multiplicities at most two and at most four marks: a failure has at least nineteen available rays. -/
def Nineteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, Nine (orthGraph x) B → nm B M ≤ 4 → (∀ v, v ∉ M → times B v ≤ 2) → ¬Repair (orthGraph x) B M → 19 ≤ #(av B M)

/-- **Section 2**: in a flat uncolourable family EVERY compatible pair of ordinary rays with at most five marks and `ζ ≤ 3` is part of an independent set that meets twelve bases. -/
def SpecifiedPair : Prop := ∀ (V : Type) [Fintype V] (x : V → E), LooseFull.Flat x → ∀ u v, Compatible (orthGraph x) u v → marks (orthGraph x) u v ≤ 5 → FewMarksFlat.zeta (orthGraph x) u v ≤ 3 →
  ∃ I : Set V, u ∈ I ∧ v ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ 12 ≤ #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ I}

end FiveRepeats
