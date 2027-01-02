import NineInPaths.Main

/-!
# Four arbitrary marks leave a repair through nine bases (math-model 107zg, and 107zf section 4): statements

`Nine G B`, `nm` (number of marks), `sz`, `av`, `cnt`, `times`, `once`: M632 (107w); `Repair` (an independent choice of unmarked rays meets eight of the nine bases): M630; `EightBases` (090d), `q`: M633. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open FewMarksThirty (times Repair)
open FourMarksNine NineInPaths

namespace FourMarksRepair

/-- **From 107zf**: a failure with five marks and seventeen or eighteen available rays has eighteen, its lists have the sizes 1, 2, 2, 2, 3, 3, 3, 3, 3, and every list of size two has an available ray that occurs once.  (The last clause is read off
from the two weighted supports of 107zf on eighteen rays.) -/
def Eighteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, Nine (orthGraph x) B → nm B M = 5 → 17 ≤ #(av B M) → #(av B M) ≤ 18 → ¬Repair (orthGraph x) B M →
  #(av B M) = 18 ∧ (cnt B M 0 = 0 ∧ cnt B M 1 = 1 ∧ cnt B M 2 = 3 ∧ cnt B M 3 = 5) ∧ ∀ t ∈ B, sz M t = 2 → ∃ v ∈ t, v ∉ M ∧ times B v = 1

/-- **The runs of 107zg, section 2**: no failure with four marks in four different bases, 20 to 23 available rays, and `q(v) ≥ 2 w(v) + 2` for every available ray. -/
def Runs : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, Nine (orthGraph x) B → nm B M = 4 → (∀ t ∈ B, 2 ≤ sz M t) → 20 ≤ #(av B M) → #(av B M) ≤ 23 → (∀ v ∈ av B M, 2 * times B v + 2 ≤ q x B M v) → Repair (orthGraph x) B M

/-- **107zf, section 4**: at most four marks and at most nineteen available rays: repair. -/
def Nineteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, Nine (orthGraph x) B → nm B M ≤ 4 → #(av B M) ≤ 19 → Repair (orthGraph x) B M

/-- **The theorem of 107zg**: at most four marks: repair.  No condition on the number of rays or on multiplicities. -/
def FourMarks : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, Nine (orthGraph x) B → nm B M ≤ 4 → Repair (orthGraph x) B M

/-- The bases that a selection misses. -/
noncomputable def unhit {V : Type} [Fintype V] (x : V → E) (S : Set V) : Finset (Finset V) := {t ∈ bases (orthGraph x) | ∀ v ∈ t, v ∉ S}

/-- **The consequence**: an independent selection that misses nine bases and marks at most four slots there extends to one that misses at most one base. -/
def Extends : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ S : Set V, (∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) → #(unhit x S) = 9 → nm (unhit x S) {w | ∃ s ∈ S, (orthGraph x).Adj s w} ≤ 4 →
  ∃ I : Set V, S ⊆ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ #(unhit x I) ≤ 1

end FourMarksRepair
