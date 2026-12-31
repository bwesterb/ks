import ThreeExtraEnds.Statement
import TwoExtraEnds.Strict

/-!
# One extra pair between two shared rays: definitions and statements

Hand proof with a computer search: math-model 041h (`matching/041h-shared-pair.md`), by another model.
Definitions and statements only; main theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `TwoExtraEnds.IsEnd x T v w` (an *extra end*: `v` lies in two bases of the list `T`, and `w` is a ray of the list
orthogonal to `v` and in neither of the two); `ThreeExtraEnds.Shared T v` (`v` lies in two bases of the list); `TwoExtraEnds.extra x T` (the
number `M` of the text); `TwoExtraEnds.Flat T` (every ray lies in at most two bases); `Exchange.IsBase x t`, `Cutting.IsRays x`,
`SevenCaps.Uncolourable x T`, `Partial.raysOf T`; `SharedDegree.baseGraph V` (two different bases are joined if they share a ray);
`TwoExtraEnds.Strict H T S P C` (the decomposition of the text: `S` = A, `P` = the parts of D, `C`).
-/

open TriangleRules Exchange
open scoped InnerProductSpace

namespace SharedPair
open TwoExtraEnds ThreeExtraEnds

/-- The extra ends are exactly `(h, g)` and `(g, h)`, for two shared rays `h`, `g`: the only right angle outside the bases that
involves a shared ray is the one between `h` and `g`. -/
def OnlyPair {V : Type} (x : V → E) (T : Finset (Finset V)) (h g : V) : Prop :=
  h ≠ g ∧ Shared T h ∧ Shared T g ∧ ∀ a b, IsEnd x T a b ↔ (a = h ∧ b = g) ∨ (a = g ∧ b = h)

/-- **Math-model 041h**: a list of bases on at most 30 rays whose only extra pair joins two shared rays has a colouring. -/
def NoSharedPair : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) →
    (Partial.raysOf T).card ≤ 30 → SevenCaps.Uncolourable x T → ∀ h g, ¬OnlyPair x T h g

/-- **At least three extra ends, without exception**: every uncolourable list of bases on at most 30 rays. -/
def ThreeAlways : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) →
    (Partial.raysOf T).card ≤ 30 → SevenCaps.Uncolourable x T →
    ∃ e₁ e₂ e₃ : V × V, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ IsEnd x T e₁.1 e₁.2 ∧ IsEnd x T e₂.1 e₂.2 ∧ IsEnd x T e₃.1 e₃.2

/-- **`M ≥ 3`**, in the words of the text: at most 30 rays, an uncolourable list in which every ray occurs at most twice. -/
def ThreeExtra : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) →
    Fintype.card V ≤ 30 → Flat T → SevenCaps.Uncolourable x T → 3 ≤ extra x T

/-! ### The search of section 4 -/

/-- `h` lies in two bases of `C`. -/
def In {V : Type} (h : V) (C : Finset (Finset V)) : Prop := ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ h ∈ A ∧ h ∈ B

/-- `C` does not fall into two nonempty sets of bases without a common ray. -/
def Connected {V : Type} (C : Finset (Finset V)) : Prop :=
  ∀ C₁ ⊆ C, C₁.Nonempty → C₁ ≠ C → ∃ A ∈ C₁, ∃ B ∈ C, B ∉ C₁ ∧ ∃ v, v ∈ A ∧ v ∈ B

/-- `C` splits into pairs of different bases with a common ray other than `h`. -/
def PairedWithout {V : Type} (h : V) (C : Finset (Finset V)) : Prop :=
  ∃ m : Finset V → Finset V, ∀ A ∈ C, m A ∈ C ∧ A ≠ m A ∧ (∃ v, v ≠ h ∧ v ∈ A ∧ v ∈ m A) ∧ m (m A) = A

open Classical in
/-- **The situation of the search** (sections 3 and 4 of the text): a list of bases on at most 30 rays without a colouring, every shorter
list has one; the extra ends are `(h, g)` and `(g, h)`; the list falls into the odd parts `P` and the set `C` with a perfect matching
(nothing in `A`), without a common ray; `C` is connected and contains both bases of `h` and of `g`; both are needed in every perfect
matching of `C`; a base of `C` that meets only one other base of `C` does so in `h` or `g`. -/
structure Core {V : Type} (x : V → E) (T : Finset (Finset V)) (h g : V) (P : Finset (Finset (Finset V))) (C : Finset (Finset V)) : Prop where
  rays : Cutting.IsRays x
  bases : ∀ t ∈ T, IsBase x t
  card : (Partial.raysOf T).card ≤ 30
  bad : SevenCaps.Uncolourable x T
  least : ∀ T₀ ⊂ T, ¬SevenCaps.Uncolourable x T₀
  pair : OnlyPair x T h g
  parts : Strict (SharedDegree.baseGraph V) T ∅ P C
  in_h : In h C
  in_g : In g C
  connected : Connected C
  need_h : ¬PairedWithout h C
  need_g : ¬PairedWithout g C
  leaf : ∀ D ∈ C, ∀ Z ∈ C, D ≠ Z → (∀ B ∈ C, B ≠ D → (∃ v, v ∈ D ∧ v ∈ B) → B = Z) → ∀ u, u ∈ D → u ∈ Z → u = h ∨ u = g

/-- **What the search shows** (a hypothesis of the main theorems, not proved in Lean): there is no such list. -/
def ConnectedSearch : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h g : V) (P : Finset (Finset (Finset V))) (C : Finset (Finset V)), ¬Core x T h g P C

end SharedPair
