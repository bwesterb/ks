import IntegralTurns.Main
import SixUntouched.Main

/-!
# At least four trees for twelve bases on 29 or 30 rays: definitions

Definitions only.  Main theorems: `Main.lean`; any field in place of the real numbers: `Three.lean`; controls: `Examples.lean`.
Text: `math-model/turn-fields/080c-leaves-of-three-trees.md`, by another model.

From `IntegralTurns` (080): `Integral x O v F G` (the turn at `v` from the frame `F` to the frame `G` is integral at the valuation ring `O`),
`Selection` (one incidence kept for each class at each ray), `keptGraph K` (rays and frames, the kept incidences), `trees K` (**t**, the number of its
components), `delta`, `del` (**δ**), `total` (**D**), `numBases` (**T**), `numExtra` (**E**), `integralTurns`, `NoCycles`, `Covered` (every ray in a base),
`Chain` (turns that are not integral, with a change of pivot at every frame), `Rigid` and `Agrees` (what 080 needs from the algebra).
-/

open scoped InnerProductSpace
open SimpleGraph TriangleRules FrameRings IntegralTurns

namespace FourTrees

section
variable {V Φ : Type} (mem : V → Φ → Prop) (S : Φ → Φ → Prop) (K : V → Φ → Prop)

/-- Two different frames of one class (`S`: the transition matrix is integral) with a common ray. -/
def linkGraph : SimpleGraph Φ where
  Adj F G := F ≠ G ∧ S F G ∧ S G F ∧ ∃ v, mem v F ∧ mem v G
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.imp fun _ k => k.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The **group** of a frame: the frames that can be reached inside its class, each with a ray in common with the one before. -/
abbrev Group := (linkGraph mem S).ConnectedComponent

/-- The group of the frame `F`. -/
abbrev groupOf (F : Φ) : Group mem S := (linkGraph mem S).connectedComponentMk F

open Classical in
/-- The number of frames in a group. -/
noncomputable def size [Fintype Φ] (c : Group mem S) : ℕ := ({F | groupOf mem S F = c} : Finset Φ).card

/-- `F` is in a **full** group, one of three frames. -/
def Full [Fintype Φ] (F : Φ) : Prop := size mem S (groupOf mem S F) = 3

/-- **The trimmed trees**, as a set of kept incidences: those on a path between two different frames of full groups. -/
def Trimmed [Fintype Φ] (v : V) (F : Φ) : Prop :=
  ∃ G H, Full mem S G ∧ Full mem S H ∧ G ≠ H ∧ ∃ p : (keptGraph K).Walk (.inr G) (.inr H), p.IsPath ∧ s(.inl v, .inr F) ∈ p.edges

/-- **The matrix step of section 2**, as a property of the turns.  `P` and `P'` are in one class and share the ray `x`.  From `P` nonintegral chains
lead to `Q₁` and to `Q₂`, both with the first pivot `y ≠ x`; from `P'` such chains lead to frames in the classes of `Q₁` and `Q₂`, with first pivots
`y₁, y₂ ≠ x`.  Then `y₁ = y₂`. -/
def Steers : Prop := ∀ (P P' Q₁ Q₁' Q₂ Q₂' : Φ) (x y y₁ y₂ a b c d : V), mem x P → mem x P' → S P P' → S Q₁ Q₁' → S Q₂ Q₂' → y ≠ x → y₁ ≠ x → y₂ ≠ x →
  Chain mem S y a P Q₁ → Chain mem S y b P Q₂ → Chain mem S y₁ c P' Q₁' → Chain mem S y₂ d P' Q₂' → y₁ = y₂

end

section
open Classical
variable {V Φ : Type} [Fintype V] [Fintype Φ]

/-- The incidences left out. -/
noncomputable def left (mem K : V → Φ → Prop) : Finset (V × Φ) := {q | mem q.1 q.2 ∧ ¬K q.1 q.2}

/-- **What section 1 finds if `t = 3`**: three trees however the incidences are kept; `δ` has the sum 2 over every frame with three rays, and a ray
with `δ > 0` is in only one such frame; a frame has at most three rays; no ring of three frames; and the matrix step. -/
structure Tight (mem : V → Φ → Prop) (S : Φ → Φ → Prop) (I : V → Φ → Φ → Prop) : Prop where
  rigid : Rigid mem S
  agrees : Agrees mem S I
  steers : Steers mem S
  tri : ∀ F G H a b c, F ≠ G → G ≠ H → F ≠ H → mem a F → mem a G → mem b G → mem b H → mem c H → mem c F → mem a H
  three : ∀ K, Selection mem I K → trees K = 3
  le_three : ∀ F, ({v | mem v F} : Finset V).card ≤ 3
  two : ∀ F, ({v | mem v F} : Finset V).card = 3 → ∑ v with mem v F, delta mem I v = 2
  single : ∀ v F G, 0 < delta mem I v → mem v F → mem v G → ({v | mem v F} : Finset V).card = 3 → ({v | mem v G} : Finset V).card = 3 → F = G

end

/-- `k_v`: the number of frames at the ray `v`. -/
noncomputable def numFrames {V : Type} [Fintype V] (x : V → E) (v : V) : ℕ := (framesAt (fun v (F : Frame (orthGraph x)) => v ∈ F) v).card

end FourTrees
