import TwoExtraEnds.Statement

/-!
# At least three extra ends on shared rays: definitions and statements

Hand proofs: math-model 041f (`matching/041f-two-exceptional-edges.md`) and 041g (`matching/041g-one-shared-ray-two-extra.md`).
Definitions and statements only; main theorems: `Main.lean`; controls: `Examples.lean`.

Reused from `TwoExtraEnds/Statement.lean` (math-model 041e): `IsEnd x T v w` (an *extra end*: `v` lies in two bases of the list `T`, and
`w` is a ray of the list orthogonal to `v` and in neither of the two), `Flat T` (every ray lies in at most two bases), `extra x T` (the
number M of the text).  `Exchange.IsBase x t`, `Cutting.IsRays x`, `SevenCaps.Uncolourable x T`, `Partial.raysOf T`: see there.
-/

open TriangleRules Exchange
open scoped InnerProductSpace

namespace ThreeExtraEnds
open TwoExtraEnds

/-- `v` lies in two bases of the list. -/
def Shared {V : Type} (T : Finset (Finset V)) (v : V) : Prop := ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ v ∈ A ∧ v ∈ B

/-- **Math-model 041g**: an uncolourable list of bases on at most 30 rays; `h` any ray, `p`, `q` any two rays.  Some extra end is
neither `(h, p)` nor `(h, q)`: one shared ray with at most two extra neighbours is not enough. -/
def OneRay : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) →
    (Partial.raysOf T).card ≤ 30 → SevenCaps.Uncolourable x T → ∀ h p q : V,
    ∃ v w, IsEnd x T v w ∧ (v, w) ≠ (h, p) ∧ (v, w) ≠ (h, q)

/-- **Math-model 041f**: two different rays `h`, `g` and two rays `p`, `q` (perhaps the same) in at most one base each: some extra end
is neither `(h, p)` nor `(g, q)`. -/
def TwoRays : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) →
    (Partial.raysOf T).card ≤ 30 → SevenCaps.Uncolourable x T → ∀ h g p q : V, h ≠ g → ¬Shared T p → ¬Shared T q →
    ∃ v w, IsEnd x T v w ∧ (v, w) ≠ (h, p) ∧ (v, w) ≠ (g, q)

/-- **Both together**: an uncolourable list on at most 30 rays has three different extra ends, or its extra ends are exactly `(v, w)` and
`(w, v)` for two orthogonal shared rays `v`, `w`. -/
def ThreeEnds : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) →
    (Partial.raysOf T).card ≤ 30 → SevenCaps.Uncolourable x T →
    (∃ e₁ e₂ e₃ : V × V, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ IsEnd x T e₁.1 e₁.2 ∧ IsEnd x T e₂.1 e₂.2 ∧ IsEnd x T e₃.1 e₃.2) ∨
      ∃ v w, v ≠ w ∧ Shared T v ∧ Shared T w ∧ ∀ a b, IsEnd x T a b ↔ (a = v ∧ b = w) ∨ (a = w ∧ b = v)

/-- **In the words of the text**: at most 30 rays, an uncolourable list in which every ray occurs at most twice: `M ≥ 3`, or the only
extra pair at shared rays joins two shared rays. -/
def TextForm : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) →
    Fintype.card V ≤ 30 → Flat T → SevenCaps.Uncolourable x T → 3 ≤ extra x T ∨
      ∃ v w, v ≠ w ∧ Shared T v ∧ Shared T w ∧ ∀ a b, IsEnd x T a b ↔ (a = v ∧ b = w) ∨ (a = w ∧ b = v)

end ThreeExtraEnds
