import FourMarksRepair.Main
import GeneratingMinimum.Main

/-!
# Projecting a choice repairs nine bases at any order (math-model 107zd, and the corollary of 107zf): statements

`Nine G B`, `nm` (number of marks), `av`, `rep`, `times`: M632; `Repair`: M630; `missed G u v` (the bases that contain neither choice): M632; `FourMarks` (107zg): M644. -/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open FewMarksThirty (times Repair)
open FourMarksNine NineInPaths

namespace ProjectChoice

/-- The product `(y × u) · (y × v)` of two cross products, by Lagrange's identity. -/
noncomputable def cr (y u v : E) : ℝ := ‖y‖ ^ 2 * ⟪u, v⟫_ℝ - ⟪y, u⟫_ℝ * ⟪y, v⟫_ℝ

/-- **The projection test at `y`.** -/
def Projects {V : Type} (x : V → E) (S : Finset V) (y : V) : Prop := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → cr (x y) (x u) (x v) ≠ 0

/-- **Section 2**: an independent selection `S` without `y` meets every base that does not contain `y`, and passes the projection test at `y`.  Then the system is colourable: some independent set that contains `S` meets every base. -/
def OnePlane : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ (S : Finset V) (y : V), y ∉ S → (∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) → (∀ t ∈ bases (orthGraph x), y ∉ t → ∃ v ∈ t, v ∈ S) → Projects x S y →
  ∃ I : Set V, (∀ v ∈ S, v ∈ I) ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ ∀ t ∈ bases (orthGraph x), ∃ v ∈ t, v ∈ I

/-- **The classification with its placements** (107zd section 3, 107zf sections 1 to 3): nine bases that contain neither of two compatible rays `u`, `v`, which cause the marks, at most five marks and at most eighteen available rays.  If there is no
repair, then some independent selection contains `u` but not `v`, meets all nine bases and passes the projection test at `v`. -/
def Placements : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ (B : Finset (Finset V)) (u v : V), Nine (orthGraph x) B → u ≠ v → ¬(orthGraph x).Adj u v → (∀ t ∈ B, u ∉ t ∧ v ∉ t) →
  nm B {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 5 → #(av B {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}) ≤ 18 → ¬Repair (orthGraph x) B {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} →
  ∃ S : Finset V, u ∈ S ∧ v ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) ∧ (∀ t ∈ B, ∃ w ∈ t, w ∈ S) ∧ Projects x S v

section
variable {V : Type} [Fintype V] (x : V → E)

/-- The two choices are part of an independent set that misses at most one base. -/
def Good (u v : V) : Prop := ∃ I : Set V, u ∈ I ∧ v ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ #(bases (orthGraph x)) ≤ #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ I} + 1

end

/-- **The corollary of 107zf**: an uncolourable family of any order, two compatible choices that miss nine bases, at most five marks and at most eighteen available rays. -/
def EighteenAvailable : Prop := ∀ (V : Type) [Fintype V] (x : V → E), TriangleRules.IsKS x → ∀ u v, u ≠ v → ¬(orthGraph x).Adj u v → #(missed (orthGraph x) u v) = 9 →
  nm (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 5 → #(av (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}) ≤ 18 → Good x u v

/-- **The theorem of 107zd**: in place of the bound on the available rays: each occurs once or twice, at least four occur twice. -/
def FourTwice : Prop := ∀ (V : Type) [Fintype V] (x : V → E), TriangleRules.IsKS x → ∀ u v, u ≠ v → ¬(orthGraph x).Adj u v → #(missed (orthGraph x) u v) = 9 →
  nm (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 5 → (∀ w, w ∉ {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} → times (missed (orthGraph x) u v) w ≤ 2) →
  4 ≤ #(rep (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}) → Good x u v

end ProjectChoice
